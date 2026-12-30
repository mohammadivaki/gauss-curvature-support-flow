module

public import RadiiFlow.EvolutionTensorDensity

/-!
For the mixed term in (4.4) we use Young's inequality in its square form.
Writing out the second logarithmic derivative keeps the discarded square
visible. The radial extension of the velocity has degree one.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow.EvolutionTensor

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (v : E) {f g : E → ℝ}

def L (f : E → ℝ) (x v : E) :=
  dd f x v v / f x - (d f x v / f x)^2

theorem L_congr (he : f =ᶠ[𝓝 x] g) : L f x v = L g x v := by
  rw [L,L,dd_congr v v he,he.eq_of_nhds,d,d,he.fderiv_eq]

theorem L_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hf₀ : f x ≠ 0) (hg₀ : g x ≠ 0) :
    L (fun y => f y * g y) x v = L f x v + L g x v := by
  rw [L,L,L,dd_mul v v hf hg,d_mul v (hf.differentiableAt (by simp))
    (hg.differentiableAt (by simp))]
  field_simp
  ring

theorem L_pow (hf : ContDiffAt ℝ ∞ f x) (hf₀ : f x ≠ 0) (k : ℕ) :
    L (fun y => (f y)^k) x v = k * L f x v := by
  induction k with
  | zero => simp [L,d_const,dd_const]
  | succ k ih =>
    simp only [pow_succ]
    rw [L_mul v (hf.pow k) hf (pow_ne_zero _ hf₀) hf₀,ih,Nat.cast_succ]
    ring

theorem L_neg (hf : ContDiffAt ℝ ∞ f x) (hf₀ : f x ≠ 0) :
    L (fun y => -(f y)) x v = L f x v := by
  simp only [← neg_one_mul (f _)]
  rw [L_mul v contDiffAt_const hf (by norm_num) hf₀]
  simp [L,d_const,dd_const]

theorem square_bound (hf : f x < 0) : dd f x v v ≤ (-f x) * (-L f x v) := by
  rw [neg_mul_neg,L,mul_sub,mul_div_cancel₀ _ hf.ne]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hf.le (sq_nonneg (d f x v / f x))]

end GaussFlow.Trace
