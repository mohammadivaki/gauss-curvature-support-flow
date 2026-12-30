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

/-! # The trace controls the radius form in every unit direction -/

theorem projected (v : Tangent u) :
    ⟪tangentialHessian A.K.innerSupportFun u.val v,v⟫ ≤ Trace.sumR A u * ‖v‖^2 := by
  obtain ⟨_,_,e,r,_,_,he,hr,_⟩ := Paper.principal_radii_curvatures A.smooth.isC2Plus
    ⟨0,A.inside⟩ u
  have he' : (∑ i, r i) = Trace.sumR A u := by
    rw [← Trace.entries A u e,Body.entries_eq e (A.support_smooth u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,he,
      real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one]
  let L := tangentialHessian A.K.innerSupportFun u.val
  have hs : L.IsSymmetric := tangentialHessian_isSymmetric
    (isC2Plus_iff.mp A.smooth.isC2Plus).1 (norm_ne_zero_iff.mp (by simp))
  change ⟪L v,v⟫ ≤ _
  rw [← e.sum_inner_mul_inner,← e.sum_sq_inner_left v,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hs v (e i),show L (e i) = _ from he i,real_inner_smul_right,real_inner_comm (e i) v]
  have hi : r i ≤ Trace.sumR A u := (Finset.single_le_sum (f:=r)
    (fun j _ => (hr.1 j).le) (Finset.mem_univ _)).trans_eq he'
  nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg ⟪e i,v⟫)]

theorem ambient (v : Ambient n) (hv : ‖v‖ = 1) :
    ⟪fderiv ℝ (gradient A.K.innerSupportFun) u.val v,v⟫ ≤ Trace.sumR A u := by
  let c := ⟪u.val,v⟫
  let w : Tangent u := ⟨v - c • u.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      simp [inner_sub_right,real_inner_smul_right,c])⟩
  let L := fderiv ℝ (gradient A.K.innerSupportFun) u.val
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc := (isC2Plus_iff.mp A.smooth.isC2Plus).1
  have hh := fun x a ha => A.K.innerSupportFun_smul_of_nonneg x (show 0 ≤ a from ha)
  have h₀ : L u.val = 0 := fderiv_gradient_self hc hh hu
  have hw : L w.val = L v := by
    change L (v - c • u.val) = _
    rw [map_sub,map_smul,h₀,smul_zero,sub_zero]
  have ht : ⟪L v,u.val⟫ = 0 := by
    rw [show ⟪L v,u.val⟫ = ⟪v,L u.val⟫ from inner_fderiv_gradient_symm hc hu _ _,h₀,inner_zero_right]
  have h : ‖w‖ ^ 2 ≤ 1 := by
    change ‖v - c • u.val‖^2 ≤ _
    rw [norm_sub_sq_real,hv,real_inner_smul_right,real_inner_comm u.val v,norm_smul,
      norm_eq_of_mem_sphere,Real.norm_eq_abs,mul_one,sq_abs]
    change 1^2 - 2 * (c*c) + c^2 ≤ 1
    nlinarith [sq_nonneg c]
  have he := projected A u w
  rw [inner_tangentialHessian_eq] at he
  change ⟪L w.val,w.val⟫ ≤ _ at he
  rw [hw] at he
  change ⟪L v,v - c • u.val⟫ ≤ _ at he
  rw [inner_sub_right,real_inner_smul_right,ht,mul_zero,sub_zero] at he
  exact he.trans (mul_le_of_le_one_right (Trace.positive A u A.dim).le h)

end GaussFlow.Radial
