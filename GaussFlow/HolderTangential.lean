module

public import GaussFlow.HolderPatch

/-! # Positivity of the Hessian in gnomonic coordinates -/

public section
noncomputable section

open scoped RealInnerProductSpace ContDiff Gradient
open Set Metric TauCeti InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d : ℕ} {L : ConvexBody (E (d + 2))}

/-- The Hessian of the homogeneous support function is positive in every
nonradial direction. -/
theorem hessian_positive_of_nonradial (hL : L.IsC2Plus) {x w : E (d + 2)} (hx : x ≠ 0)
    (hw : ∀ a : ℝ, w ≠ a • x) :
    0 < ⟪fderiv ℝ (∇ L.innerSupportFun) x w, w⟫ := by
  have hh := (ConvexBody.isC2Plus_iff.mp hL).1
  have hom : ∀ z (c : ℝ), 0 ≤ c → L.innerSupportFun (c • z) = c * L.innerSupportFun z :=
    fun z _ hc => L.innerSupportFun_smul_of_nonneg z hc
  have hnorm := norm_pos_iff.mpr hx
  let n : Sphere (d + 2) := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_cancel₀ hnorm.ne'])⟩
  let t := ⟪n.val, w⟫
  let u := w - t • n.val
  have hu : u ∈ (ℝ ∙ n.val)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [u, t]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp n.property, one_pow, mul_one, sub_self]
  have hne : (⟨u, hu⟩ : (ℝ ∙ n.val)ᗮ) ≠ 0 := by
    intro h
    have hu0 : w = t • n.val := sub_eq_zero.mp (congrArg Subtype.val h)
    exact hw (t * ‖x‖⁻¹) (by rw [mul_smul]; exact hu0)
  have hpos : 0 < ⟪fderiv ℝ (∇ L.innerSupportFun) n.val u, u⟫ :=
    (ConvexBody.isC2Plus_iff.mp hL).2 n ⟨u, hu⟩ hne
  have hn : n.val ≠ 0 := smul_ne_zero (inv_ne_zero hnorm.ne') hx
  have hrad := ConvexBody.fderiv_gradient_self hh hom hn
  have hscale : fderiv ℝ (∇ L.innerSupportFun) x =
      ‖x‖⁻¹ • fderiv ℝ (∇ L.innerSupportFun) n.val := by
    have hnx : ‖x‖ • n.val = x := smul_inv_smul₀ hnorm.ne' x
    conv_lhs => rw [← hnx]
    exact ConvexBody.fderiv_gradient_smul_of_pos hh hom hn hnorm
  rw [hscale]
  change 0 < ⟪‖x‖⁻¹ • (fderiv ℝ (∇ L.innerSupportFun) n.val w), w⟫
  rw [real_inner_smul_left]
  refine mul_pos (inv_pos.mpr hnorm) ?_
  have hw' : w = u + t • n.val := (sub_add_cancel w _).symm
  rw [hw', map_add, map_smul, hrad, smul_zero, add_zero, inner_add_right, real_inner_smul_right,
    ConvexBody.inner_fderiv_gradient_symm hh hn u n.val, hrad, inner_zero_right, mul_zero, add_zero]
  exact hpos

/-- In a gnomonic chart the gradient is the horizontal projection of the
support point in the rotated frame. -/
theorem gnomonic_gradient (hL : L.IsC2Plus) (Q : E (d + 2) ≃ₗᵢ[ℝ] E (d + 2)) :
    ∇ (gnomonicSupportFn L Q) = fun y =>
      gnomonicProj (d + 1) (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y)))) := by
  funext y
  have hne : Q (gnomonicLift y) ≠ 0 := fun h =>
    gnomonicLift_ne_zero y (by simpa using congrArg Q.symm h)
  have hdiff := ((ConvexBody.isC2Plus_iff.mp hL).1.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hne)).differentiableAt (by norm_num)
  have hfd : HasFDerivAt (gnomonicSupportFn L Q)
      ((fderiv ℝ L.innerSupportFun (Q (gnomonicLift y))).comp
        (Q.toContinuousLinearMap.comp (gnomonicEmbed (d + 1)).toContinuousLinearMap)) y := by
    rw [show gnomonicSupportFn L Q = fun z => L.innerSupportFun (Q (gnomonicLift z))
      from funext fun _ => supportFn_eq_innerSupportFun L _]
    exact hdiff.hasFDerivAt.comp y
      (Q.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))
  have hgr : HasGradientAt (gnomonicSupportFn L Q)
      (gnomonicProj (d + 1) (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y))))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfd using 1
    ext v
    simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
    rw [← Q.inner_map_map, Q.apply_symm_apply, hdiff.hasGradientAt.hasFDerivAt.fderiv]
    rfl
  exact hgr.gradient

/-- Every nonzero horizontal direction is transverse to the gnomonic lift. -/
theorem gnomonic_positive (hL : L.IsC2Plus) (Q : E (d + 2) ≃ₗᵢ[ℝ] E (d + 2))
    (y v : E (d + 1)) (hv : v ≠ 0) :
    0 < ⟪fderiv ℝ (∇ (gnomonicSupportFn L Q)) y v, v⟫ := by
  have hx : Q (gnomonicLift y) ≠ 0 := fun h =>
    gnomonicLift_ne_zero y (by simpa using congrArg Q.symm h)
  have hgrad : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (d + 2))) :=
    (toDual ℝ (E (d + 2))).symm.contDiff.comp_contDiffOn
      ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
  have hdiff := (hgrad.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hfd : fderiv ℝ (∇ (gnomonicSupportFn L Q)) y =
      (gnomonicProj (d + 1)).toContinuousLinearMap.comp
        (Q.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (∇ L.innerSupportFun) (Q (gnomonicLift y))).comp
            (Q.toContinuousLinearMap.comp (gnomonicEmbed (d + 1)).toContinuousLinearMap))) := by
    rw [gnomonic_gradient hL]
    exact ((gnomonicProj (d + 1)).toContinuousLinearMap.hasFDerivAt.comp y
      (Q.symm.toContinuousLinearMap.hasFDerivAt.comp y
        (hdiff.hasFDerivAt.comp y
          (Q.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))))).fderiv
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
  rw [← Q.inner_map_map]
  change 0 < ⟪Q (Q.symm (fderiv ℝ (∇ L.innerSupportFun) (Q (gnomonicLift y))
    (Q (gnomonicEmbed (d + 1) v)))), Q (gnomonicEmbed (d + 1) v)⟫
  rw [Q.apply_symm_apply]
  apply hessian_positive_of_nonradial hL hx
  intro a ha
  rw [← map_smul] at ha
  have he := Q.injective ha
  have ha0 : a = 0 := by
    simpa using (congrArg (fun z : E (d + 2) => z (Fin.last (d + 1))) he).symm
  exact hv (by simpa [ha0] using congrArg (gnomonicProj (d + 1)) he)

end GaussFlow.Holder
