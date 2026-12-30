import GaussFlow.Lemma45
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar

namespace GaussFlow.Radial
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} (A : Body n) (u : Directions n) 

/-! # Equation (2.1) evaluated on a principal tangent vector

Differentiating the radial parametrization identifies the curvature
in a principal direction with the corresponding quadratic form of the
polar radius tensor multiplied by the ratio of support to radius.
-/

theorem differential (w : Tangent u) {r : ℝ} (hw : ‖w‖ = 1)
    (he : tangentialHessian A.K.innerSupportFun u.val w = r • w) :
    r * ⟪fderiv ℝ (gradient A.dual.K.innerSupportFun) (A.dir u).val w.val,w.val⟫ =
      ‖A.X u‖ / A.h u := by
  obtain ⟨c,hc,_,hd⟩ := SmoothMaximum.curve u w.val
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop)
  let X := fun t => A.X (c t)
  let f := A.K.innerSupportFun
  let g := A.dual.K.innerSupportFun
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc' : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) u.val) (c 0).val := by
    rw [hc]
    exact ((Paper.gradient_c1 A.smooth.isC2Plus hu).differentiableAt one_ne_zero).hasFDerivAt
  have hv : fderiv ℝ (gradient f) u.val w.val = r • w.val := by
    rw [← coe_tangentialHessian_eq (isC2Plus_iff.mp A.smooth.isC2Plus).1
      (fun z _ ha => A.K.innerSupportFun_smul_of_nonneg z ha) hu w, he]
    rfl
  have hX : HasDerivAt X (r • w.val) 0 :=
    (hc'.comp_hasDerivAt (f:=fun t => (c t).val) 0 hd).congr_deriv hv
  have h₀ : X 0 = A.X u := by simp only [X,hc]
  have hg : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) (A.X u)) (X 0) := by
    rw [h₀]
    exact ((Paper.gradient_c1 A.dual.smooth.isC2Plus (A.X_ne_zero u)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h₁ (v : Directions n) : gradient g (A.X v) = (A.h v)⁻¹ • v.val := by
    have hh : A.dual.X (A.dir v) = (A.h v)⁻¹ • v.val :=
      polarBody_gradient_polarGaussDir A.smooth A.dimension A.inside v
    rw [← hh]
    change gradient g (A.X v) = gradient g (A.dir v).val
    rw [A.dir_eq]
    exact (gradient_smul_of_pos (isC2Plus_iff.mp A.dual.smooth.isC2Plus).1
      (fun x _ hx => A.dual.K.innerSupportFun_smul_of_nonneg x hx)
      (A.X_ne_zero v) (inv_pos.mpr (norm_pos_iff.mpr (A.X_ne_zero v)))).symm
  have hf : HasFDerivAt f (fderiv ℝ f u.val) (c 0).val := by
    rw [hc]
    exact ((A.support_smooth u).differentiableAt (by simp)).hasFDerivAt
  have hs : HasDerivAt (fun t => A.h (c t)) (fderiv ℝ f u.val w.val) 0 :=
    hf.comp_hasDerivAt (f:=fun t => (c t).val) 0 hd
  have h₂ := (hg.comp_hasDerivAt 0 hX).unique
    (((hs.inv (A.h_pos _).ne').smul hd).congr_of_eventuallyEq
      (show gradient g ∘ X =ᶠ[𝓝 0] _ from Eventually.of_forall fun t => h₁ (c t)))
  have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  have hh := congrArg (fun y => ⟪y,w.val⟫) h₂
  have hw' : ‖w.val‖ = 1 := hw
  simp only [map_smul,inner_add_left,real_inner_smul_left,hc,ht,mul_zero,
    real_inner_self_eq_norm_sq,hw',one_pow,mul_one,add_zero,Pi.inv_apply] at hh
  rw [A.dir_eq,fderiv_gradient_smul_of_pos (isC2Plus_iff.mp A.dual.smooth.isC2Plus).1
    (fun x _ hx => A.dual.K.innerSupportFun_smul_of_nonneg x hx)
    (A.X_ne_zero u) (inv_pos.mpr (norm_pos_iff.mpr (A.X_ne_zero u))),inv_inv]
  change r * ⟪‖A.X u‖ • (fderiv ℝ (gradient g) (A.X u) w.val),w.val⟫ = _
  rw [real_inner_smul_left,mul_left_comm,div_eq_mul_inv]
  exact congrArg (fun z => ‖A.X u‖ * z) hh

end GaussFlow.Radial
