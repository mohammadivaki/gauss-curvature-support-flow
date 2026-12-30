module

public import GaussFlow.InterpolationScale

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace GaussFlow.Interpolation

set_option maxHeartbeats 650000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem mean_value {f : E → F} {t M : ℝ} {x : E}
    (hd : ∀ y ∈ closedBall x t, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ closedBall x t, ‖iteratedFDeriv ℝ 1 f y‖ ≤ M)
    (hM : 0 ≤ M) (y) (hy : y ∈ closedBall x t) : ‖f y - f x‖ ≤ M * t := by
  simp only [norm_iteratedFDeriv_one] at hb
  have hx : x ∈ closedBall x t := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hy))
  exact ((convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le hd hb hx hy).trans
    (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hM)

omit [NormedSpace ℝ E] in
private theorem add_mem {x y v : E} {t : ℝ} (hy : y ∈ closedBall x t) (hv : ‖v‖ = t) :
    y + v ∈ closedBall x (2*t) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
  exact (norm_add_le _ _).trans (by
    rw [mem_closedBall, dist_eq_norm] at hy
    linarith)

omit [NormedSpace ℝ E] in
private theorem mem_large {x y : E} {t : ℝ} (hy : y ∈ closedBall x t) :
    y ∈ closedBall x (2*t) := by
  have hp := dist_nonneg.trans (mem_closedBall.mp hy)
  exact closedBall_subset_closedBall (by linarith) hy

/-- Apply the mean value theorem twice, to the derivative and to the first
difference of the support. -/
theorem mixed_difference {f : E → ℝ} {M ε t : ℝ} {x : E}
    (ht : 0 < t) (hM : 0 ≤ M)
    (hd : ∀ y ∈ closedBall x (2*t), ContDiffAt ℝ ∞ f y)
    (h₀ : ∀ y ∈ closedBall x (2*t), ‖f y‖ ≤ 2 * ε)
    (h₃ : ∀ y ∈ closedBall x (2*t), ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ f)) y‖ ≤ M)
    {v w : E} (hv : ‖v‖ = t) (hw : ‖w‖ = t) :
    ‖fderiv ℝ (fderiv ℝ f) x v w‖ ≤ 8 * ε + M * (2*t) * t * t := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  have hw' : x + w ∈ closedBall x t := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw]
  have h₁ (y) (hy : y ∈ closedBall x (2*t)) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
    (hd _ hy).fderiv_right (by simp)
  have h₂ (y) (hy : y ∈ closedBall x (2*t)) :
      DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) y :=
    ((h₁ _ hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hl (y) (hy : y ∈ closedBall x (2*t)) :
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ M * (2*t) := by
    exact mean_value h₂ h₃ hM y hy
  let g (z : E) := f (z + v) - f z
  let g' (z : E) := fderiv ℝ f (z + v) - fderiv ℝ f z
  have hg (z) (hz : z ∈ closedBall x t) : HasFDerivWithinAt g (g' z) (closedBall x t) z := by
    have d := (hd _ (add_mem hz hv)).differentiableAt (by simp)
    exact ((d.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const v)).sub
        ((hd _ (mem_large hz)).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hg' (z) (hz : z ∈ closedBall x t) :
      ‖g' z - fderiv ℝ (fderiv ℝ f) x v‖ ≤ M * (2*t) * t := by
    have hh := (convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy ↦ (h₁ y hy).differentiableAt (by simp)) hl (mem_large hz) (add_mem hz hv)
    rwa [add_sub_cancel_left, hv] at hh
  have he := (convex_closedBall x t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hg hg' hx hw'
  rw [add_sub_cancel_left, hw] at he
  have hb (z) (hz : z ∈ closedBall x t) : ‖g z‖ ≤ 4 * ε :=
    (norm_sub_le _ _).trans ((add_le_add (h₀ _ (add_mem hz hv)) (h₀ _ (mem_large hz))).trans
      (by linarith))
  have hg₀ := (norm_sub_le (g (x+w)) (g x)).trans (add_le_add (hb _ hw') (hb _ hx))
  simpa only [sub_sub_cancel, show 4 * ε + 4 * ε = 8 * ε by ring] using
    (norm_sub_le (g (x+w)-g x) (g (x+w)-g x-fderiv ℝ (fderiv ℝ f) x v w)).trans
      (add_le_add hg₀ he)

end GaussFlow.Interpolation
