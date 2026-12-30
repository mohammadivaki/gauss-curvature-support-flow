module

public import GaussFlow.HolderPatch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! The gradient coordinates of Fact 8.1. -/

public section
noncomputable section

open scoped NNReal ContDiff Topology RealInnerProductSpace Gradient
open Set Filter TauCeti CurvatureImageIterations

namespace GaussFlow.Holder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ}

local notation "Ed" => E (d + 1)

/-- If the Hessian is positive definite, the gradient is injective and has a
continuously differentiable inverse on its open image. -/
theorem gradient_inverse {u : Ed → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ y v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫) :
    ∃ (U : Set Ed) (g : Ed → Ed), IsOpen U ∧ ContDiffOn ℝ 1 g U ∧
      (∀ y, ∇ u y ∈ U) ∧ (∀ y, g (∇ u y) = y) ∧ ∀ x ∈ U, ∇ u (g x) = x := by
  have hc : ContDiff ℝ 1 (∇ u) := hu.gradient_right (by norm_num)
  have hinj : Function.Injective (∇ u) := by
    intro x y heq
    by_contra hne
    let v := y - x
    have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hmono : StrictMono (fun t : ℝ => ⟪∇ u (x + t • v), v⟫) := by
      refine strictMono_of_hasDerivAt_pos (f' := fun t => ⟪fderiv ℝ (∇ u) (x + t • v) v, v⟫)
        (fun t => ?_) (fun t => hp _ v hv)
      have hd : HasDerivAt (fun z : ℝ => x + z • v) v t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
      have hh := ((hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd)
      simpa only [Function.comp_apply, inner_zero_right, zero_add] using
        hh.inner ℝ (hasDerivAt_const t v)
    have hlt := hmono (zero_lt_one : (0 : ℝ) < 1)
    simp [v, heq] at hlt
  have hinv : ∀ y, (fderiv ℝ (∇ u) y).IsInvertible := by
    intro y
    refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr ?_
    intro x z hxz
    by_contra hne
    have hpos := hp y (x - z) (sub_ne_zero.mpr hne)
    rw [map_sub, hxz, sub_self, inner_zero_left] at hpos
    exact (lt_irrefl _) hpos
  let g := Function.invFun (∇ u)
  have hi : ∀ y, g (∇ u y) = y := Function.leftInverse_invFun hinj
  have hloc : ∀ y, range (∇ u) ∈ 𝓝 (∇ u y) ∧ ContDiffAt ℝ 1 g (∇ u y) := by
    intro y
    obtain ⟨e, he⟩ := hinv y
    have hd : HasFDerivAt (∇ u) (e : Ed →L[ℝ] Ed) y := by
      rw [he]
      exact (hc.differentiable one_ne_zero y).hasFDerivAt
    have hc' : ContDiffAt ℝ 1 (∇ u) y := hc.contDiffAt
    let Θ := hc'.toOpenPartialHomeomorph (∇ u) hd one_ne_zero
    have hy' : ∇ u y ∈ Θ.target :=
      hc'.image_mem_toOpenPartialHomeomorph_target hd one_ne_zero
    have hneigh := Θ.open_target.mem_nhds hy'
    have hright : ∀ z ∈ Θ.target, ∇ u (Θ.symm z) = z := by
      intro z hz
      exact Θ.right_inv hz
    refine ⟨mem_of_superset hneigh (fun z hz => ⟨Θ.symm z, hright z hz⟩),
      (hc'.to_localInverse hd one_ne_zero).congr_of_eventuallyEq ?_⟩
    filter_upwards [hneigh] with z hz
    exact (congrArg g (hright z hz)).symm.trans (hi _)
  refine ⟨range (∇ u), g, isOpen_iff_mem_nhds.mpr ?_, ?_, mem_range_self, hi, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (hloc y).1
  · rintro _ ⟨y, rfl⟩
    exact (hloc y).2.contDiffWithinAt
  · rintro _ ⟨y, rfl⟩
    rw [hi]

/-- Convexity and a differentiable left inverse of the gradient imply
positive definiteness of the Hessian. -/
theorem gradient_positive {u : Ed → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : ConvexOn ℝ univ u) {U : Set Ed} (ho : IsOpen U) {g : Ed → Ed}
    (hg : ContDiffOn ℝ 1 g U) (hm : ∀ y, ∇ u y ∈ U) (hi : ∀ y, g (∇ u y) = y)
    (y v : Ed) (hv : v ≠ 0) : 0 < ⟪fderiv ℝ (∇ u) y v, v⟫ := by
  have hc1 : ContDiff ℝ 1 (∇ u) := hu.gradient_right (by norm_num)
  have hu' := (hc1.differentiable one_ne_zero y).hasFDerivAt
  have hpos := hc.isPositive_of_hasFDerivAt_gradient univ_mem
    (Eventually.of_forall (hu.differentiable (by norm_num))) hu'
  refine lt_of_le_of_ne (hpos.inner_nonneg_left v) (fun h => ?_)
  have hz : fderiv ℝ (∇ u) y v = 0 := hpos.apply_eq_zero_of_inner_map_self_eq_zero h.symm
  have hg' := ((hg.differentiableOn one_ne_zero).differentiableAt
    (ho.mem_nhds (hm y))).hasFDerivAt
  have hcomp := hg'.comp y hu'
  rw [show g ∘ (∇ u) = id from funext hi] at hcomp
  have hv' := DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id y)) v
  rw [ContinuousLinearMap.comp_apply, hz, map_zero, ContinuousLinearMap.id_apply] at hv'
  exact hv hv'.symm

end GaussFlow.Holder
