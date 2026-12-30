module
public import GaussFlow.MonotoneRatio

/-!
# The printed logarithmic quantities

The difference in logarithmic derivatives between the two
normalizations is the same for A and B. Hölder's inequality and
(3.3) still give monotonicity of the printed quantities whenever
the mass of 1/φ is at most the area of the sphere.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}

namespace Trajectory

def defect (φ : Profile n) := ((n:ℝ)+1) / mass (dω n) φ - 1 / omega n

def correction (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (s : ℝ) :=
  Real.exp (defect φ * logMoment (dω n) φ (shifted 0 φ (K s)))

private theorem normalize_log (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (s : ℝ) :
    A 0 φ (K s) = invariantA 0 φ (K s) * correction φ K s := by
  rw [A,ite_eq_left rfl,invariantA,ite_eq_left rfl,correction,defect,mul_assoc,← Real.exp_add]
  congr 2
  ring

private theorem normalize_logB (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (s : ℝ) :
    B 0 φ (K s) = invariantB 0 φ (K s) * correction φ K s := by
  rw [B,normalize_log,invariantB]
  ring

variable (F : Trajectory 0 φ D K S)
include F

theorem correction_deriv (ha : Admissible 0 φ (K 0)) (hc : point 0 φ (K 0) = 0)
    (ht : t ∈ interior D) : HasDerivAt (correction φ K)
      (correction φ K t * (defect φ * (((n:ℝ)+1) * vol (K t)))) t := by
  have hd := F.flow.diff_logMoment (μ := dω n) ht
  rw [zero_mul,sub_zero] at hd
  refine HasDerivAt.congr_of_eventuallyEq (((hd.const_mul (defect φ)).exp).congr_deriv ?_) ?_
  · rw [correction,F.shifted_eq ha hc (interior_subset ht)]
    change Real.exp _ * (defect φ * mixed (dω n) (profile (K t)) (S t)) = _
    rw [F.mixed_eq (interior_subset ht)]
    rfl
  · filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    rw [correction,F.shifted_eq ha hc hs]
    rfl

theorem printed_A_deriv (ha : Admissible 0 φ (K 0)) (hc : point 0 φ (K 0) = 0)
    (ht : t ∈ interior D) : HasDerivAt (fun s => A 0 φ (K s))
      (A 0 φ (K t) * (rateA 0 φ K S t + defect φ * (((n:ℝ)+1) * vol (K t)))) t := by
  simp_rw [normalize_log]
  apply ((F.invariantA_deriv ha hc ht).fun_mul (F.correction_deriv ha hc ht)).congr_deriv
  ring

theorem printed_B_deriv (ha : Admissible 0 φ (K 0)) (hc : point 0 φ (K 0) = 0)
    (ht : t ∈ interior D) : HasDerivAt (fun s => B 0 φ (K s))
      (B 0 φ (K t) * (rateB 0 φ K t + defect φ * (((n:ℝ)+1) * vol (K t)))) t := by
  simp_rw [normalize_logB]
  apply ((F.eq_5_1 ha hc ht).fun_mul (F.correction_deriv ha hc ht)).congr_deriv
  ring

/-- Lemma 5.3 with the denominator printed in Definition 3.8. -/
theorem lemma_5_3_log_of_mass_le (ha : Admissible 0 φ (K 0)) (hc : point 0 φ (K 0) = 0)
    (hw : mass (dω n) φ ≤ ((n:ℝ)+1)*omega n) :
    MonotoneOn (fun s => A 0 φ (K s)) D ∧ MonotoneOn (fun s => B 0 φ (K s)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => A 0 φ (K s)) t ∧
        0 ≤ deriv (fun s => Real.log (B 0 φ (K s)) / (1-0)) t := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hd : 0 ≤ defect φ := by
    rw [defect,sub_nonneg,div_le_div_iff₀ (omega_pos n) (mass_pos (dω n) F.weight F.pos),one_mul]
    exact hw
  have h (s) (hs : s ∈ D) := mul_nonneg hd (mul_pos (by positivity : 0 < (n:ℝ)+1) (F.volume_pos hs)).le
  have hb (s) (hs : s ∈ D) : 0 < B 0 φ (K s) := by
    rw [normalize_logB]
    exact mul_pos (F.invariantB_pos ha hs) (Real.exp_pos _)
  have he (s) (hs : s ∈ interior D) : 0 ≤ deriv (fun t => A 0 φ (K t)) s := by
    have hu := interior_subset hs
    rw [(F.printed_A_deriv ha hc hs).deriv]
    exact mul_nonneg (A_pos F.dim (F.full hu) F.weight F.pos (F.admissible ha hu)).le
      (add_nonneg (F.rateA_nonneg hu) (h s hu))
  have hf (s) (hs : s ∈ interior D) : 0 ≤ deriv (fun t => B 0 φ (K t)) s := by
    have hu := interior_subset hs
    rw [(F.printed_B_deriv ha hc hs).deriv]
    exact mul_nonneg (hb _ hu).le (add_nonneg (F.rateB_nonneg ha hu) (h s hu))
  refine ⟨monotoneOn_of_deriv_nonneg F.interval
    ((A_continuous 0 F.dim F.weight F.pos).comp F.continuous (F.maps ha))
    (fun _ hs => (F.printed_A_deriv ha hc hs).differentiableAt.differentiableWithinAt) he,
    monotoneOn_of_deriv_nonneg F.interval
    ((B_continuous 0 F.dim F.weight F.pos).comp F.continuous (F.maps ha))
    (fun _ hs => (F.printed_B_deriv ha hc hs).differentiableAt.differentiableWithinAt) hf,
    fun s hs => ⟨he s hs,?_⟩⟩
  have hh := F.printed_B_deriv ha hc hs
  have hpos := hb s (interior_subset hs)
  rw [sub_zero,show (fun t => Real.log (B 0 φ (K t)) / 1) =
    (fun t => Real.log (B 0 φ (K t))) from funext fun _ => div_one _,(hh.log hpos.ne').deriv]
  exact div_nonneg ((hf _ hs).trans_eq hh.deriv) hpos.le

end Trajectory
end GaussFlow.Entropy
