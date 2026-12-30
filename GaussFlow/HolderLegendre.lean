module

public import GaussFlow.HolderInverse

/-! # The regularity of the graph in tangent coordinates -/

public section
noncomputable section

open scoped NNReal ContDiff Gradient RealInnerProductSpace
open Set TauCeti InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d k : ℕ} {α : ℝ≥0}
local notation "Ed" => E (d + 1)

/-- Recover one derivative from the gradient. -/
theorem holder_of_gradient (ha : α ≤ 1) {U : Set Ed} (hU : IsOpen U)
    {u : Ed → ℝ} (hc : ContDiffOn ℝ 1 u U) (hg : IsLocHolderContDiff α k (∇ u) U) :
    IsLocHolderContDiff α (k + 1) u U := by
  refine isLocHolderContDiff_succ_of_forall_single ha hU hc fun i => ?_
  refine isLocHolderContDiff_congr hU (fun x _ => ?_)
    (isLocHolderContDiff_comp_clm (EuclideanSpace.proj i) hU hg)
  change ∇ u x i = fderiv ℝ u x (EuclideanSpace.single i 1)
  rw [← inner_gradient_left, real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The height of the boundary is the negative Legendre transform of the support
function in gnomonic coordinates. Its gradient is the negative inverse of the
gradient of the support function. -/
theorem height_regular (ha : α ≤ 1) {u : Ed → ℝ} (hu : IsLocHolderContDiff α (k + 2) u univ)
    {U : Set Ed} (hU : IsOpen U) {g : Ed → Ed} (hg : IsLocHolderContDiff α (k + 1) g U)
    (hi : ∀ x ∈ U, ∇ u (g x) = x) :
    IsLocHolderContDiff α (k + 2) (fun x => u (g x) - ⟪x, g x⟫) U ∧
      ∀ x ∈ U, ∇ (fun z => u (g z) - ⟪z, g z⟫) x = -g x := by
  have hu1 : ContDiff ℝ 1 u :=
    contDiffOn_univ.mp (hu.1.of_le (by exact_mod_cast Nat.succ_pos (k + 1)))
  have hg1 : ContDiffOn ℝ 1 g U := hg.1.of_le (by exact_mod_cast Nat.succ_pos k)
  have heq : ∀ x ∈ U, ∇ (fun z => u (g z) - ⟪z, g z⟫) x = -g x := by
    intro x hx
    have hu' := hu1.differentiable one_ne_zero (g x)
    have hg' := (hg1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hid : DifferentiableAt ℝ id x := differentiableAt_id
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left]
    change fderiv ℝ (fun z => (u ∘ g) z - ⟪id z, g z⟫) x v = _
    rw [fderiv_fun_sub (hu'.comp x hg') (hid.inner ℝ hg'),
      sub_apply, fderiv_comp x hu' hg', ContinuousLinearMap.comp_apply,
      ← inner_gradient_left, hi x hx, fderiv_inner_apply ℝ hid hg', fderiv_id,
      ContinuousLinearMap.id_apply, id_eq, inner_neg_left, real_inner_comm (g x) v]
    ring
  exact ⟨holder_of_gradient ha hU
    ((hu1.comp_contDiffOn hg1).sub (contDiffOn_id.inner ℝ hg1))
    (isLocHolderContDiff_congr hU (fun x hx => (heq x hx).symm)
      (isLocHolderContDiff_neg hg)), heq⟩

end GaussFlow.Holder
