import GaussFlow.TransformGradient

/-! # Preservation of smooth strict convexity under the changes of frame in §8.2 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
open CurvatureImageIterations (linearImage coe_linearImage supportFn supportFn_eq_innerSupportFun)
namespace GaussFlow.Transform
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} (T : Ambient n ≃ₗ[ℝ] Ambient n) (A : Body n)
    {x : Ambient n} (u : Directions n) 


def direction : Directions n := ⟨‖transpose T u.val‖⁻¹ • transpose T u.val,by
  simp [norm_smul]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nonzero T (EvolutionTensor.unit_ne u)))⟩

theorem length_pos : 0 < ‖transpose T u.val‖ :=
  norm_pos_iff.mpr (nonzero T (EvolutionTensor.unit_ne u))

theorem radial : transpose T u.val = ‖transpose T u.val‖ • (direction T u).val :=
  (smul_inv_smul₀ (length_pos T u).ne' _).symm

theorem transverse {y : Ambient n} (hy : ∀ c : ℝ, y ≠ c • u.val) :
    0 < ⟪fderiv ℝ (gradient A.K.innerSupportFun) u.val y,y⟫ := by
  let c := ⟪u.val,y⟫
  let w : Tangent u := ⟨y - c • u.val,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by simp [inner_sub_right,real_inner_smul_right,c])⟩
  have hw : w ≠ 0 := fun h => hy c (sub_eq_zero.mp (congrArg Subtype.val h))
  have he := (isC2Plus_iff.mp A.smooth.isC2Plus).2 u w hw
  have hc := (isC2Plus_iff.mp A.smooth.isC2Plus).1
  have hu := EvolutionTensor.unit_ne u
  have h₀ := fderiv_gradient_self hc (fun x _ h => A.K.innerSupportFun_smul_of_nonneg x h) hu
  have ht := inner_fderiv_gradient_symm hc hu y u.val
  rw [h₀,inner_zero_right] at ht
  change 0 < ⟪fderiv ℝ (gradient A.K.innerSupportFun) u.val (y-c • u.val),y-c • u.val⟫ at he
  rwa [map_sub,map_smul,h₀,smul_zero,sub_zero,inner_sub_right,real_inner_smul_right,ht,
    mul_zero,sub_zero] at he

theorem convex : (image T A).IsSmoothStrictlyConvex := by
  have hc := smooth T A
  refine ⟨hc,isC2Plus_iff.mpr ⟨hc.of_le (by simp),?_⟩⟩
  intro v w hw
  have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  have he (c : ℝ) : transpose T w.val ≠ c • (direction T v).val := by
    intro he
    let d := c * ‖transpose T v.val‖⁻¹
    have hu : w.val = d • v.val := by
      apply Affine.adjoint_injective T
      rw [map_smul]
      simpa only [direction,smul_smul,d] using! he
    have hd : d = 0 := by
      rw [hu,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] at ht
      exact ht
    exact hw (Subtype.ext (hu.trans (by rw [hd,zero_smul]; rfl)))
  rw [hessian T A (EvolutionTensor.unit_ne v),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hi (x : Ambient n) : ⟪direct T x,w.val⟫ = ⟪x,transpose T w.val⟫ :=
    (LinearMap.adjoint_inner_right T.toLinearMap x w.val).symm
  rw [hi,radial T v,fderiv_gradient_smul_of_pos (isC2Plus_iff.mp A.smooth.isC2Plus).1
    (fun x _ hx => A.K.innerSupportFun_smul_of_nonneg x hx)
    (EvolutionTensor.unit_ne _) (length_pos T v)]
  change 0 < ⟪‖transpose T v.val‖⁻¹ • (fderiv ℝ (gradient A.K.innerSupportFun)
    (direction T v).val (transpose T w.val)),transpose T w.val⟫
  rw [real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (length_pos T v)) (transverse A _ he)

def body : Body n where
  K := image T A
  dim := A.dim
  inside := CurvatureImageIterations.hasOriginInInterior_linearImage (A:=T) A.inside
  smooth := convex T A

theorem height : (body T A).h u = ‖transpose T u.val‖ * A.h (direction T u) := by
  change (image T A).innerSupportFun u.val = _
  rw [support,Function.comp_apply]
  exact (congrArg A.K.innerSupportFun (radial T u)).trans
    (A.K.innerSupportFun_smul_of_nonneg _ (norm_nonneg _))

end GaussFlow.Transform
