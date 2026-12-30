import GaussFlow.TransformFlow
import ChristoffelMinkowski.SphereChange
import ChristoffelMinkowski.RadialProjection
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-! # The angular measure of the polar body

The transpose takes the polar of T K to the polar of K. In polar
coordinates the induced density on the unit sphere is proportional
to the negative ambient power of the support function.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar GaussFlow.Transform Continuation

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} (T : Ambient n ≃ₗ[ℝ] Ambient n) (B : Body n)
    {f : Profile n} {g : Ambient n → ℝ} {M : ℝ}

private theorem ray (u : Directions n) (h : ∀ r : ℝ, 0 < r → g (r • u.val) = f u) :
    (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (Ambient n) - 1) •
      (B.dual.K : Set (Ambient n)).indicator g (r • u.val)) =
    (B.h u ^ (n+1))⁻¹ * f u / ((n:ℝ)+1) := by
  let a := (B.h u)⁻¹
  have hp := B.h_pos u
  have ha : 0 < a := inv_pos.mpr hp
  have he (r : ℝ) (hr : 0 < r) : r • u.val ∈ B.dual.K ↔ r ≤ a := by
    change r • u.val ∈ B.K.polarBody B.inside ↔ r ≤ (B.h u)⁻¹
    rw [mem_polarBody,← innerSupportFun_le_iff,innerSupportFun_smul_of_nonneg _ _ hr.le,
      ← one_div,le_div_iff₀ hp]
    rfl
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iic a).indicator (fun r => r^n * f u) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      by_cases hl : r ≤ a
      · simp only [indicator_of_mem ((he r hr).mpr hl),indicator_of_mem (show r ∈ Iic a from hl),
          show Module.finrank ℝ (Ambient n) - 1 = n by simp [Ambient],h r hr,smul_eq_mul]
      · simp only [indicator_of_notMem (mt (he r hr).mp hl),
          indicator_of_notMem (show r ∉ Iic a from hl),smul_zero]
    _ = (∫ r in (0:ℝ)..a, r^n) * f u := by
      rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,integral_mul_const,
        intervalIntegral.integral_of_le ha.le]
    _ = _ := by
      rw [integral_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]
      simp only [a,inv_pow]
      ring

theorem angular (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ M)
    (h : ∀ u : Directions n, ∀ r : ℝ, 0 < r → g (r • u.val) = f u) :
    (∫ x in (B.dual.K : Set (Ambient n)), g x) =
      (∫ u, (B.h u ^ (n+1))⁻¹ * f u ∂dω n) / ((n:ℝ)+1) := by
  have hm := B.dual.K.isCompact.measurableSet
  have hi : IntegrableOn g (B.dual.K : Set (Ambient n)) volume :=
    (integrableOn_const (C:=M) B.dual.K.isCompact.measure_lt_top.ne).mono'
      hg.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← integral_indicator hm,TauCeti.integral_eq_integral_toSphere_integral_Ioi _
    (integrable_indicator_iff hm |>.mpr hi),← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun u => ray B u (h u))

theorem transpose_preserves (hT : LinearMap.det T.toLinearMap = 1) :
    MeasurePreserving (Transform.transpose T) volume volume := by
  refine ⟨(Transform.transpose T).continuous.measurable,?_⟩
  have hd : LinearMap.det (LinearMap.adjoint T.toLinearMap) = 1 := by
    rw [LinearMap.det_adjoint,hT,star_one]
  change Measure.map (LinearMap.adjoint T.toLinearMap) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (hd.symm ▸ one_ne_zero : LinearMap.det
    (LinearMap.adjoint T.toLinearMap) ≠ 0),hd]
  simp

theorem polar_preimage :
    (Transform.transpose T) ⁻¹' (B.dual.K : Set (Ambient n)) =
      ((Transform.body T B).dual.K : Set (Ambient n)) := by
  ext x
  have hi : (0 : Ambient n) ∈ interior (Transform.image T B : Set (Ambient n)) :=
    (Transform.body T B).inside
  change Transform.transpose T x ∈ B.K.polarBody B.inside ↔
    x ∈ (Transform.image T B).polarBody hi
  rw [mem_polarBody,mem_polarBody,← innerSupportFun_le_iff,← innerSupportFun_le_iff,
    Transform.support,Function.comp_apply]

/-- Covariance of angular integration for the polar body. -/
theorem angular_frame (hT : LinearMap.det T.toLinearMap = 1) (hf : Continuous f) :
    (∫ u, ((Transform.body T B).h u ^ (n+1))⁻¹ * f (Transform.direction T u) ∂dω n) =
    (∫ u, (B.h u ^ (n+1))⁻¹ * f u ∂dω n) := by
  let G (x : Ambient n) := f (directionOf x)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hm : Measurable G := hf.measurable.comp Radial.measurable_direction
  have hb (x) : ‖G x‖ ≤ M := hM _ (mem_univ _)
  have he : MeasurableEmbedding (Transform.transpose T) :=
    (Transform.transpose T).continuous.measurable.measurableEmbedding (Affine.adjoint_injective T)
  have h := (transpose_preserves T hT).setIntegral_preimage_emb he G
    (B.dual.K : Set (Ambient n))
  have hr (u : Directions n) (r : ℝ) (hr : 0 < r) : G (r • u.val) = f u := by
    unfold G
    rw [directionOf_pos_smul hr]
  have hs (u : Directions n) (r : ℝ) (hr' : 0 < r) :
      G (Transform.transpose T (r • u.val)) = f (Transform.direction T u) := by
    rw [map_smul,Transform.radial T u,smul_smul,hr (u:=Transform.direction T u)
      (r * ‖Transform.transpose T u.val‖) (mul_pos hr' (Transform.length_pos T u))]
  rw [polar_preimage,angular B hm hb hr] at h
  have hx := angular (Transform.body T B) (f:=fun u => f (Transform.direction T u))
    (g:=fun x => G (Transform.transpose T x)) (hm.comp (Transform.transpose T).continuous.measurable)
    (fun x => hb _) hs
  rw [hx] at h
  exact (div_left_inj₀ (by positivity : (n:ℝ)+1 ≠ 0)).mp h

end GaussFlow.Dissipation
