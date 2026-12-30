module

public import GaussFlow.InterpolationDifference

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace GaussFlow.Interpolation

set_option maxHeartbeats 650000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem opNorm_bound {t ε M δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hε : 8 * ε ≤ δ / 2 * t ^ 2) (hM : M * (2*t) ≤ δ / 2)
    (A : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v w : E, ‖v‖ = t → ‖w‖ = t → ‖A v w‖ ≤ 8 * ε + M * (2*t) * t * t) :
    ‖A‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le
  intro w hw
  have ht' : ‖t‖ = t := Real.norm_of_nonneg ht.le
  have hh := h (t • v) (t • w) (by rw [norm_smul, hv, ht', mul_one])
    (by rw [norm_smul, hw, ht', mul_one])
  rw [map_smul, map_smul] at hh
  change ‖t • t • A v w‖ ≤ _ at hh
  rw [norm_smul, norm_smul, ht'] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  calc
    t ^ 2 * ‖A v w‖ = t * (t * ‖A v w‖) := by ring
    _ ≤ _ := hh
    _ ≤ δ / 2 * t ^ 2 + δ / 2 * t * t := add_le_add hε
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM ht.le) ht.le)
    _ = t ^ 2 * δ := by ring

/-- A common modulus for the Hessian on the unit sphere. -/
theorem estimate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ f : E → ℝ,
      (∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x) →
      (∀ y ≠ 0, ContDiffAt ℝ ∞ f y) →
      (∀ x, ‖x‖ = 1 → ‖f x‖ ≤ ε) →
      (∀ x, ‖x‖ = 1 → ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) →
      ∀ x, ‖x‖ = 1 → ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ δ := by
  let t := min (1/4) (δ / (16 * (M+1)))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/4 := min_le_left _ _
  have hb : 4 * M * (2*t) ≤ δ / 2 := by
    have hu : t ≤ δ / (16 * (M+1)) := min_le_right _ _
    nlinarith only [ht, (le_div_iff₀ (by positivity)).mp hu]
  let ε := min δ (δ * t ^ 2 / 16)
  have he : 8 * ε ≤ δ / 2 * t ^ 2 := by
    have : ε ≤ δ * t ^ 2 / 16 := min_le_right _ _
    linarith
  refine ⟨ε, by unfold ε; positivity, min_le_left _ _, ?_⟩
  intro f hf hd h₀ h₃ x hx
  have ha (y : E) (hy : y ∈ closedBall x (2*t)) : 1/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 := by
    rw [mem_closedBall, dist_eq_norm] at hy
    have h := (abs_le.mp ((abs_norm_sub_norm_le y x).trans hy))
    constructor <;> linarith
  have hd' (y) (hy : y ∈ closedBall x (2*t)) : ContDiffAt ℝ ∞ f y :=
    hd y (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (ha _ hy).1))
  have hs (y) (hy : y ∈ closedBall x (2*t)) :=
    annulus_bounds hf h₀ h₃ (ha _ hy).1 (ha _ hy).2
  exact opNorm_bound ht hδ he hb _ (fun _ _ hv hw ↦ mixed_difference ht (by positivity)
    hd' (fun y hy ↦ (hs _ hy).1) (fun y hy ↦ (hs _ hy).2) hv hw)

end GaussFlow.Interpolation
