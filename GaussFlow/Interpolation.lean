import GaussFlow.InterpolationEstimate
import LpStability.Near
import RadiiFlow.Basic

/-!
# Interpolation at the unit ball in §8.2

The upper bound on the third derivative of the homogeneous support is the
one given by the interior estimates. The modulus of continuity of the
principal radii is uniform in the body.
-/

noncomputable section

open Set Metric Filter Topology ConvexBody CurvatureImageIterations
open scoped RealInnerProductSpace ContDiff Pointwise

namespace GaussFlow.Interpolation

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ}

private theorem inner_eq {h : E n → ℝ} {x : E n} (hd : ContDiffAt ℝ 2 h x)
    (v w : (ℝ ∙ x)ᗮ) :
    ⟪tangentialHessian h x v, w⟫ = fderiv ℝ (fderiv ℝ h) x (v : E n) (w : E n) := by
  let e := (InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv
  have he : fderiv ℝ (gradient h) x =
      e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ h) x) :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hd.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [inner_tangentialHessian_eq, he, ContinuousLinearMap.comp_apply]
  exact congrArg (fun f : StrongDual ℝ (E n) ↦ f w) (e.apply_symm_apply _)

private theorem inner_sub {h : E n → ℝ} {x : E n} (hd : ContDiffAt ℝ 2 h x)
    (hx : ‖x‖ = 1) (v w : (ℝ ∙ x)ᗮ) :
    ⟪tangentialHessian h x v - v, w⟫ =
    fderiv ℝ (fderiv ℝ (h - fun z ↦ ‖z‖)) x (v : E n) (w : E n) := by
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hg : ContDiffAt ℝ 2 (fun z : E n ↦ ‖z‖) x := contDiffAt_id.norm ℝ hx'
  have hg' := inner_eq hg v w
  rw [tangentialHessian_norm_eq_id hx, LinearMap.id_apply] at hg'
  rw [inner_sub_left, inner_eq hd, hg']
  have hh := congrArg (fun A : (E n) [×2]→L[ℝ] ℝ ↦ A ![(v : E n), (w : E n)])
    (iteratedFDeriv_sub_apply (i := 2) hd hg)
  simpa only [sub_apply, iteratedFDeriv_two_apply] using! hh.symm

private theorem radii_bound {h : E n → ℝ} {x : E n} {δ : ℝ} (hd : ContDiffAt ℝ 2 h x)
    (hx : ‖x‖ = 1) (hδ : 0 < δ)
    (hb : ‖fderiv ℝ (fderiv ℝ (h - fun z ↦ ‖z‖)) x‖ ≤ δ)
    (v : (ℝ ∙ x)ᗮ) :
    ‖tangentialHessian h x v - v‖ ≤ δ * ‖v‖ := by
  let w := tangentialHessian h x v - v
  let A := fderiv ℝ (fderiv ℝ (h - fun z ↦ ‖z‖)) x
  have hww : ‖w‖ ^ 2 = A (v : E n) (w : E n) :=
    (real_inner_self_eq_norm_sq w).symm.trans (inner_sub hd hx v w)
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  calc
    ‖w‖ * ‖w‖ = A (v : E n) (w : E n) := by rw [← sq, hww]
    _ ≤ ‖A (v : E n) (w : E n)‖ := le_abs_self _
    _ ≤ ‖A (v : E n)‖ * ‖w‖ := (A _).le_opNorm _
    _ ≤ δ * ‖v‖ * ‖w‖ := mul_le_mul_of_nonneg_right
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)

private theorem third_norm (n : ℕ) :
    ∃ C : ℝ, ∀ x : E n, ‖x‖ = 1 → ‖iteratedFDeriv ℝ 3 (fun z ↦ ‖z‖) x‖ ≤ C := by
  have hc : ContinuousOn (fun x : E n ↦ ‖iteratedFDeriv ℝ 3 (fun z ↦ ‖z‖) x‖) (sphere 0 1) := by
    intro x hx
    have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
    have hd : ContDiffAt ℝ ∞ (fun z : E n ↦ ‖z‖) x := contDiffAt_id.norm ℝ hx'
    exact (hd.continuousAt_iteratedFDeriv (k := 3) (by simp)).norm.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere _ _).bddAbove_image hc
  exact ⟨C, fun x hx ↦ hC ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩⟩

/-- Uniform proximity to the unit ball in the support and principal radii,
with the ambient dimension as index. -/
theorem near_ambient {δ : ℝ} (n : ℕ) (hδ : 0 < δ) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ConvexBody (E n), K.IsSmoothStrictlyConvex →
      (∀ u : Sphere n, ‖iteratedFDeriv ℝ 3 K.innerSupportFun u.val‖ ≤ M) →
      (∀ u : Sphere n, |K.innerSupportFun u.val - 1| ≤ ε) →
      LpStability.Near K δ := by
  obtain ⟨C,hC⟩ := third_norm n
  obtain ⟨ε,hε,he,ha⟩ := estimate (E n) (M := |M| + |C|) hδ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro K hK h₃ h₀
  let f := K.innerSupportFun - (fun z ↦ ‖z‖)
  have hf (r : ℝ) (hr : 0 < r) (x : E n) : f (r • x) = r * f x := by
    simp only [f, Pi.sub_apply, K.innerSupportFun_smul_of_nonneg x hr.le,
      norm_smul, Real.norm_of_nonneg hr.le, mul_sub]
  have hk (x : E n) (hx : x ≠ 0) : ContDiffAt ℝ ∞ K.innerSupportFun x :=
    hK.1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  have hn (x : E n) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z ↦ ‖z‖) x :=
    contDiffAt_id.norm ℝ hx
  have hd (x : E n) (hx : x ≠ 0) : ContDiffAt ℝ ∞ f x := (hk _ hx).sub (hn _ hx)
  have hp (x : E n) (hx : ‖x‖ = 1) : ‖f x‖ ≤ ε := by
    simpa only [f, Pi.sub_apply, hx, Real.norm_eq_abs] using h₀ ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have ht (x : E n) (hx : ‖x‖ = 1) : ‖iteratedFDeriv ℝ 3 f x‖ ≤ |M| + |C| := by
    have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    unfold f
    rw [iteratedFDeriv_sub_apply ((hk x hx').of_le (by simp)) ((hn x hx').of_le (by simp))]
    exact (norm_sub_le _ _).trans (add_le_add
      ((h₃ ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩).trans (le_abs_self _))
      ((hC x hx).trans (le_abs_self _)))
  intro u
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hu' : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  exact ⟨(h₀ u).trans he, radii_bound ((hk _ hu').of_le (by simp)) hu hδ (ha f hf hd hp ht _ hu)⟩

open ChristoffelMinkowski ChristoffelMinkowski.Spherical

/-- Interpolation with the dimension of the sphere as index, as in the
estimates for the expanding flow. -/
theorem near {δ : ℝ} (n : ℕ) (hδ : 0 < δ) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ConvexBody (Ambient n), K.IsSmoothStrictlyConvex →
      (∀ u : RadiiFlow.Sphere n, ‖iteratedFDeriv ℝ 3 K.innerSupportFun u.val‖ ≤ M) →
      (∀ u : RadiiFlow.Sphere n, |K.innerSupportFun u.val - 1| ≤ ε) →
      LpStability.Near K δ :=
  near_ambient (n+1) hδ M

end GaussFlow.Interpolation
