import GaussFlow.ContractSmooth
import GaussFlow.Centroid

/-! # The polar of the limiting ellipsoid in §8.2 -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow
open CurvatureImageIterations (linearImage unitBall)

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {ι : Type*} {l : Filter ι} {B : ι → Polar.Body n} {A : Polar.Body n}

/-- An origin-centered ellipsoid. -/
def Ellipsoid (K : ConvexBody (Ambient n)) : Prop :=
  ∃ T : Ambient n ≃ₗ[ℝ] Ambient n, K = linearImage T.toLinearMap (unitBall (n+1))

private theorem polar_ball (m : ℕ) :
    CurvatureImageIterations.polarBody (unitBall m)
      (CurvatureImageIterations.hasOriginInInterior_unitBall m) = unitBall m := by
  ext x
  rw [SetLike.mem_coe,CurvatureImageIterations.mem_polarBody_iff_supportFn_le_one,
    CurvatureImageIterations.supportFn_unitBall]
  change ‖x‖ ≤ 1 ↔ x ∈ closedBall 0 1
  rw [mem_closedBall,dist_zero_right]

theorem normalized_dual_ellipsoid (h : Ellipsoid A.K) : Ellipsoid (normed A.dual).K := by
  obtain ⟨T,he⟩ := h
  let L := LinearMap.adjoint T.symm.toLinearMap
  have hd : A.dual.K = linearImage L (unitBall (n+1)) := by
    change A.K.polarBody A.inside = _
    refine (Affine.polar_eq (K:=A.K) A.inside).symm.trans ?_
    have hi := A.inside
    exact (show CurvatureImageIterations.polarBody A.K hi = _ by
      generalize A.K = K at hi he ⊢
      subst K
      rw [Affine.polar_image T (CurvatureImageIterations.hasOriginInInterior_unitBall _),polar_ball])
  let a := dilation (support A.dual.K)
  have ha : 0 < a := dilation_pos (volume_pos _)
  have hinj : Function.Injective (a • L) := by
    intro x y heq
    exact Affine.adjoint_injective T.symm
      (smul_right_injective _ ha.ne' (show a • L x = a • L y from heq))
  let M := LinearEquiv.ofBijective (a • L) ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨M,?_⟩
  change a • A.dual.K = _
  rw [hd]
  ext x
  rw [ConvexBody.coe_smul]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨L y,⟨y,hy,rfl⟩,rfl⟩

theorem ellipsoid_limit [l.IsCountablyGenerated] (hA : Ellipsoid A.K)
    (h : UnifiedFlow.SmoothLimit l (fun i => normalized (support (B i).K)) (support A.K)) :
    ∃ L : Polar.Body n, Ellipsoid L.K ∧ V (support L.K) = UnifiedFlow.ball n ∧
      UnifiedFlow.SmoothLimit l (fun i => normalized (support (B i).dual.K)) (support L.K) := by
  refine ⟨normed A.dual,normalized_dual_ellipsoid hA,normed_volume _,?_⟩
  rw [normed_support]
  exact normalized_polar_smooth h

end GaussFlow.Contract
