module

public import GaussFlow.CapIntegral

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

namespace GaussFlow

variable {R a ε : ℝ} {u : EuclideanSpace ℝ (Fin 2)}

theorem diskCap_half (hu : ‖u‖ = 1) (hR : 0 < R) :
    volume.real (diskCap R 0 u) = π * R ^ 2 / 2 := by
  rw [diskCap_area hu hR (by linarith) hR.le, zero_div, arccos_zero, integral_sin_sq,
      sin_zero, cos_pi_div_two]
  ring

/-- The angular integral in the formula on p. 2163 has leading term θ³/3.
The error has absolute value at most θ⁵/15. -/
theorem cap_integral_expansion {θ : ℝ} (hθ : 0 ≤ θ) :
    θ^3 / 3 - θ^5 / 15 ≤ (∫ t in 0..θ, sin t ^ 2) ∧
      (∫ t in 0..θ, sin t ^ 2) ≤ θ^3 / 3 := by
  have hs {x : ℝ} (hx : 0 ≤ x) : x - x^3 / 6 ≤ sin x := by
    calc
      x - x^3 / 6 = ∫ y in 0..x, 1 - (1/2:ℝ) * y^2 := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun t : ℝ => (1/2:ℝ) * t^2)).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
        norm_num
        ring
      _ ≤ ∫ y in 0..x, cos y := by
        refine intervalIntegral.integral_mono_on hx
          ((by fun_prop : Continuous (fun t : ℝ => 1 - (1/2:ℝ) * t^2)).intervalIntegrable _ _)
          (continuous_cos.intervalIntegrable _ _) ?_
        intro t _
        linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]
      _ = _ := by rw [integral_cos, sin_zero, sub_zero]
  have hi := (continuous_sin.pow 2).intervalIntegrable (μ := volume) 0 θ
  have hj := (by fun_prop : Continuous (fun t : ℝ => t^2)).intervalIntegrable (μ := volume) 0 θ
  constructor
  · calc
      θ^3 / 3 - θ^5 / 15 = ∫ t in 0..θ, t^2 - (1/3:ℝ) * t^4 := by
        rw [intervalIntegral.integral_sub hj
          ((by fun_prop : Continuous (fun t : ℝ => (1/3:ℝ) * t^4)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, integral_pow, integral_pow]
        norm_num
        ring
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hθ
          ((by fun_prop : Continuous (fun t : ℝ => t^2 - (1/3:ℝ) * t^4)).intervalIntegrable _ _)
          hi ?_
        intro t ht
        linarith only [sq_nonneg (sin t - t),mul_le_mul_of_nonneg_left (hs ht.1) ht.1]
  · calc
      _ ≤ ∫ t in 0..θ, t^2 := intervalIntegral.integral_mono_on hθ hi hj
        (fun _ _ => Real.sin_sq_le_sq)
      _ = _ := by rw [integral_pow]; norm_num

theorem cap_integral_lower {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ ≤ π / 2) :
    θ^3 / 12 ≤ ∫ t in 0..θ, sin t ^ 2 := by
  refine le_trans ?_ (cap_integral_expansion hθ).1
  have h : θ ≤ 17/10 := by linarith only [hu,pi_lt_d2]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ h 2) (pow_nonneg hθ 3),
    pow_nonneg hθ 3]

theorem cap_radius (he : 0 ≤ ε) (he' : ε ≤ 1 / 16) (hR : R = 1 / (1 - √ε)) :
    0 < R ∧ R ≤ 4/3 ∧ R * (1 - √ε) = 1 := by
  have hh : √ε ≤ 1 / 4 := by nlinarith [sq_sqrt he]
  have hx : 0 < 1 - √ε := by linarith
  rw [hR]
  exact ⟨by positivity, (div_le_iff₀ hx).mpr (by linarith), div_mul_cancel₀ _ hx.ne'⟩

/-- In the normalized disk of radius 1/(1-√ε), a missing cap has height at
most a universal constant times the cube root of ε. -/
theorem cap_height (hu : ‖u‖ = 1) (he : 0 ≤ ε) (he' : ε ≤ 1 / 16)
    (hR : R = 1 / (1 - √ε)) (ha : 0 ≤ a) (ha' : a ≤ R)
    (hcap : π + volume.real (diskCap R a u) ≤ π * R^2) :
    R - a ≤ 32 * ε ^ (1 / 3 : ℝ) := by
  obtain ⟨hr, hr', hrx⟩ := cap_radius he he' hR
  let θ := arccos (a/R)
  have hθ : 0 ≤ θ := arccos_nonneg _
  have hθ' : θ ≤ π / 2 := arccos_le_pi_div_two.mpr (div_nonneg ha hr.le)
  have hd : R - a ≤ θ ^ 2 := by
    have hc : cos θ = a / R :=
      cos_arccos (by linarith [div_nonneg ha hr.le]) ((div_le_one hr).mpr ha')
    have hl := Real.one_sub_sq_div_two_le_cos (x := θ)
    rw [hc, le_div_iff₀ hr] at hl
    nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg θ)]
  rw [diskCap_area hu hr (by linarith) ha'] at hcap
  have hev : π * (1 - √ε)^2 + 2 * (∫ t in 0..θ, sin t ^ 2) ≤ π := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    have h1 : π * (1 - √ε)^2 * R^2 = π := by
      rw [mul_assoc, ← mul_pow, mul_comm (1 - √ε), hrx]
      ring
    linarith only [hcap,h1]
  have ht : θ^3 ≤ 48 * √ε := by
    linarith only [hev, cap_integral_lower hθ hθ',
      mul_nonneg (sub_nonneg.mpr pi_lt_four.le) (sqrt_nonneg ε),
      mul_nonneg pi_pos.le (sq_nonneg (√ε))]
  have hcube : (ε ^ (1 / 3 : ℝ)) ^ 3 = ε := by
    rw [← Real.rpow_mul_natCast he]
    norm_num
  apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow, hcube]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr ha') hd 3).trans ?_
  have h := pow_le_pow_left₀ (pow_nonneg hθ 3) ht 2
  rw [mul_pow, sq_sqrt he] at h
  linarith only [h,he]

end GaussFlow
