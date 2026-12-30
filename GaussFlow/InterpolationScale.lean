module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace GaussFlow.Interpolation

set_option maxHeartbeats 650000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem homogeneous_next {f : E → F} {r c : ℝ} (hr : 0 < r)
    (hf : ∀ x, f (r • x) = c • f x) (x : E) :
    fderiv ℝ f (r • x) = (c / r) • fderiv ℝ f x := by
  have he : (fun y ↦ f (r • y)) = c • f := funext hf
  have ha := congrArg (fun g : E → F ↦ fderiv ℝ g x) he
  change fderiv ℝ (fun y ↦ f (r • y)) x = fderiv ℝ (c • f) x at ha
  rw [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at ha
  rw [div_eq_inv_mul, mul_smul, ← ha, inv_smul_smul₀ hr.ne']

private theorem homogeneous_norm {f : E → F} {r c : ℝ} (hr : 0 < r)
    (hf : ∀ x, f (r • x) = c • f x) (x : E) :
    ‖iteratedFDeriv ℝ 1 f (r • x)‖ = |c / r| * ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one, homogeneous_next hr hf, norm_smul, Real.norm_eq_abs,
    norm_iteratedFDeriv_one]

theorem third_scale {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, f (r • x) = r * f x) (x : E) :
    ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ f)) (r • x)‖ =
      (r ^ 2)⁻¹ * ‖iteratedFDeriv ℝ 3 f x‖ := by
  have h := homogeneous_next hr (c := r) hf
  have hh' := homogeneous_next (f := fderiv ℝ f) hr (c := r/r) h
  have hh := homogeneous_norm (f := fderiv ℝ (fderiv ℝ f)) hr (c := r/r/r) hh' x
  rw [hh, div_self hr.ne', one_div, div_eq_mul_inv, ← sq,
      inv_pow, abs_of_pos (by positivity),
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

theorem annulus_bounds {f : E → ℝ} {M ε : ℝ}
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (h₀ : ∀ x, ‖x‖ = 1 → ‖f x‖ ≤ ε)
    (h₃ : ∀ x, ‖x‖ = 1 → ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    {z : E} (hz : 1/2 ≤ ‖z‖) (hz' : ‖z‖ ≤ 2) :
    ‖f z‖ ≤ 2 * ε ∧ ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ f)) z‖ ≤ 4 * M := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  let u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ hp.ne']
  have he : ‖z‖ • u = z := smul_inv_smul₀ hp.ne' z
  have hi : (‖z‖ ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  constructor
  · rw [← he, hf _ hp, norm_mul, Real.norm_eq_abs, abs_norm]
    exact mul_le_mul hz' (h₀ _ hu) (norm_nonneg _) (by norm_num)
  · rw [← he, third_scale hp (hf _ hp)]
    exact mul_le_mul hi (h₃ _ hu) (norm_nonneg _) (by norm_num)

end GaussFlow.Interpolation
