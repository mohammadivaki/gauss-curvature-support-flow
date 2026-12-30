module

public import GaussFlow.ActionParts

/-! # The norm of the differential of the action -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
open PaperLib.ContinuousMap (nemytskii analyticAt_nemytskii hasFDerivAt_nemytskii)

namespace GaussFlow.Shooting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

theorem terminal_bound (y : X) : ‖H y right‖ ≤ (1 + period) * ‖y‖ := by
  rw [H_apply,add_mul,one_mul]
  have h : ‖J y.2 right‖ ≤ period * ‖y‖ := (total_bound y.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le y) pos.le)
  exact (norm_add_le _ _).trans (add_le_add (norm_fst_le y) h)

theorem variation_bound (e : Y) (y : X) :
    ‖e right * H y right - total (e * y.2)‖ ≤ (1 + 2 * period) * ‖e‖ * ‖y‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h₁ := mul_le_mul (e.norm_coe_le_norm right) (terminal_bound y)
    (norm_nonneg _) (norm_nonneg _)
  have h₂ := (total_bound (e * y.2)).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le e y.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg e))) pos.le)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The integrated error controls the norm on the full product space.
Only the base point of the variation is assumed periodic. -/
theorem derivative_U (g : Y) (p : ℝ) {x : X} (hx : ∀ t, 0 < H x t)
    (hp : H x right = x.1) (hv : x.2 left = x.2 right) :
    ‖fderiv ℝ (U g p) x‖ ≤ (1 + 2 * period) *
      ‖x.2 - J (g * nemytskii (fun s : ℝ => s^(p-1)) (H x) - H x) - K (x.2 left)‖ := by
  have h := pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [variation_error g p hx hp hv y]
  exact variation_bound _ y

end GaussFlow.Shooting
