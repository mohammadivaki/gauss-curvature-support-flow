/-
The gnomonic weight calculation adapts UnifiedFlow/WeakRegularityChart.lean
and UnifiedFlow/WeakRegularitySmooth.lean by M. N. Ivaki.
-/
module

public import GaussFlow.HolderC11
public import GaussFlow.HolderInteriorRegularity
public import UnifiedFlow.WeakRegularityChart

/-! The equation for the support function in the gnomonic charts of Fact 8.1. -/

public section
noncomputable section

open scoped RealInnerProductSpace NNReal ContDiff Gradient ENNReal
open Set Metric MeasureTheory TauCeti InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d k : ℕ} {α : ℝ≥0} {p : ℝ}
  {L : ConvexBody (E (d + 2))} {f_L : PosContSphere (d + 2)} {w : Sphere (d + 2) → ℝ}

local notation "Qd" => (E (d + 2) ≃ₗᵢ[ℝ] E (d + 2))


/-- Pull the spherical curvature equation back to a graph over the tangent space. -/
private theorem weight
    (hL : HasOriginInInterior L)
    (hsol : ∀ v, f_L v * supportOnSphere L v ^ (1 - p) = w v)
    (Q : Qd) (y : E (d + 1)) :
    (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 2 : ℝ) / 2)) *
        f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) =
      w (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) *
        (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2)) *
        gnomonicSupportFn L Q y ^ (p - 1) := by
  let v : Sphere (d + 2) := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)
  have hv := supportOnSphere_pos_of_hasOriginInInterior hL v
  have heq : f_L v = w v * supportOnSphere L v ^ (p - 1) := by
    rw [← hsol, mul_assoc, ← Real.rpow_add hv, show 1 - p + (p - 1) = 0 by ring,
      Real.rpow_zero, mul_one]
  rw [heq, gnomonicSupportFn_eq_mul_supportOnSphere L Q y,
    Real.mul_rpow (Real.sqrt_nonneg _) hv.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)]
  have hexp : (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 2 : ℝ) / 2)) =
      (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2)) *
      (1 + ‖y‖ ^ 2) ^ ((1 / 2 : ℝ) * (p - 1)) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)]
    congr 1
    ring
  rw [hexp]
  dsimp only [v]
  ring


/-- The density of the Monge–Ampère measure is Hölder continuous before we
differentiate the equation. The Schauder induction then gives two more derivatives. -/
theorem regularity_chart
    (hL : HasOriginInInterior L)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ d + 2)).HasCurvatureFn L f_L)
    (ha : 0 < α) (ha1 : α < 1)
    (hw : ∀ v, 0 < w v)
    (hkw : ∀ Q : Qd, IsLocHolderContDiff α k
      (fun y => w (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))) univ)
    (hsol : ∀ v, f_L v * supportOnSphere L v ^ (1 - p) = w v)
    (Q : Qd) :
    let u := gnomonicSupportFn L Q
    IsLocHolderContDiff α (k + 2) u univ ∧
    (∀ y : E (d + 1), ∀ v : E (d + 1), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫) ∧
    (∀ y : E (d + 1), (fderiv ℝ (∇ u) y).det =
      (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 2 : ℝ) / 2)) *
        f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))) := by
  intro u
  have hm := Nat.succ_pos d
  let A (P : Qd) (y : E (d + 1)) :=
    w (sphereHomeomorphOfLinearIsometryEquiv P (gnomonicSphere y)) *
      (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2))
  have hA : ∀ P : Qd, IsLocHolderContDiff α k (A P) univ := by
    intro P
    have hc : ContDiff ℝ ∞ (fun y : E (d + 1) =>
        (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2))) :=
      ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_norm_sq ℝ))
        fun y => (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne'
    exact isLocHolderContDiff_mul ha1.le isOpen_univ (hkw P)
      (isLocHolderContDiff_of_contDiffOn_infty ha1.le k isOpen_univ hc.contDiffOn)
  have hA_pos : ∀ y ∈ univ, 0 < A Q y := fun y _ =>
    mul_pos (hw _) (Real.rpow_pos_of_pos (by positivity) _)
  have hg : ∀ P : Qd, ∃ K : ℝ≥0, HolderOnWith K α
      (fun y : E (d + 1) => (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 2 : ℝ) / 2)) *
        f_L (sphereHomeomorphOfLinearIsometryEquiv P (gnomonicSphere y))) (closedBall 0 2) := by
    intro P
    have hu := contDiff_one_gnomonicSupportFn hm hL hfL P
    have hG : IsLocHolderContDiff α 0
        (fun y => A P y * gnomonicSupportFn L P y ^ (p - 1)) univ :=
      isLocHolderContDiff_mul ha1.le isOpen_univ
        (isLocHolderContDiff_of_le ha1.le (Nat.zero_le k) isOpen_univ (hA P))
        (isLocHolderContDiff_rpow_pos ha1.le isOpen_univ
          (fun y _ => gnomonicSupportFn_pos_of_hasOriginInInterior hL P y) 0 (p - 1)
          (isLocHolderContDiff_of_contDiffOn_succ ha1.le isOpen_univ hu.contDiffOn))
    obtain ⟨K, hK⟩ := isLocHolderContDiff_holderOnWith_of_isCompact isOpen_univ hG
      (isCompact_closedBall 0 2) (subset_univ _)
    refine ⟨K, holderOnWith_congr (holderOnWith_iteratedFDeriv_zero_iff.mp hK) ?_⟩
    exact fun y _ => (weight hL hsol P y).symm
  obtain ⟨L_g, hLg, hgu⟩ := «global» hm hL hfL ha ha1 hg Q
  have hMA : TauCeti.mongeAmpereMeasure volume (fun y => (u y : EReal)) =
      volume.withDensity fun y => ENNReal.ofReal (A Q y * u y ^ (p - 1)) := by
    rw [mongeAmpereMeasure_gnomonicSupportFn_eq hm hL hfL Q]
    exact withDensity_congr_ae (Filter.Eventually.of_forall fun y =>
      congrArg ENNReal.ofReal (weight hL hsol Q y))
  obtain ⟨hcd, hpd, hpde⟩ := regularity ha ha1 isOpen_univ hLg
    (convexOn_gnomonicSupportFn L Q) (contDiff_one_gnomonicSupportFn hm hL hfL Q) hgu
    (fun y _ => gnomonicSupportFn_pos_of_hasOriginInInterior hL Q y) hA_pos (hA Q) hMA
  exact ⟨hcd, fun y => hpd y (mem_univ _),
    fun y => (hpde y (mem_univ _)).trans (weight hL hsol Q y).symm⟩

end GaussFlow.Holder
