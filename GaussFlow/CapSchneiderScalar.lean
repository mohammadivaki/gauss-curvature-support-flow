module

public import GaussFlow.CapEstimate

@[expose] public section
noncomputable section

open Real

namespace GaussFlow

/-- Completing the square in the planar relative Bonnesen inequality with
area π, mixed area m and circumradius ρ. Here m/π is the half mean width. -/
theorem schneider_square {m ρ : ℝ} (hr : 1 ≤ ρ)
    (hb : π / ρ + ρ * π ≤ 2 * m) :
    (1 - 1 / ρ)^2 ≤ (m / π - 1 / ρ)^2 ∧
    (m / π - 1 / ρ)^2 ≤ (m / π)^2 - 1 := by
  have hp := pi_pos
  have hρ : 0 < ρ := by linarith
  have hw : 1 / ρ + ρ ≤ 2 * (m / π) := by
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul,one_div_mul_eq_div,mul_assoc,div_mul_cancel₀ _ hp.ne']
    exact hb
  have h1 : 1 ≤ m / π := by
    have h : 2 ≤ 1 / ρ + ρ := by
      field_simp
      nlinarith [sq_nonneg (ρ - 1)]
    linarith only [h,hw]
  refine ⟨pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hρ).mpr hr))
    (sub_le_sub_right h1 _) 2,?_⟩
  have h := mul_le_mul_of_nonneg_right hw (show 0 ≤ 1 / ρ by positivity)
  rw [add_mul, mul_one_div_cancel hρ.ne'] at h
  linarith only [h]

theorem schneider_radius {m ρ ε : ℝ} (hr : 1 ≤ ρ) (he : 0 ≤ ε) (he' : ε ≤ 1 / 16)
    (hw : m^2 ≤ π * π * (1 + ε))
    (hs : (1 - 1 / ρ)^2 ≤ (m / π)^2 - 1) :
    ρ ≤ 1 / (1 - √ε) := by
  have hρ : 0 < ρ := by linarith
  have hw' : (m / π)^2 ≤ 1 + ε := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos pi_pos)]
    linarith only [hw]
  have hs' : 1 - 1 / ρ ≤ √ε := by
    nlinarith only [hw', hs, sqrt_nonneg ε, sq_sqrt he]
  have hm : 1 - √ε ≤ 1 / ρ := by linarith
  have h : 0 < 1 - √ε := by nlinarith [sq_sqrt he]
  rw [le_div_iff₀ h, mul_comm]
  exact (le_div_iff₀ hρ).mp hm

end GaussFlow
