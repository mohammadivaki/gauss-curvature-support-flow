import GaussFlow.CriticalMotion

/-! # The John subsequence in §8.2, with limiting body the unit ball -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow
namespace GaussFlow.Critical
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 200000

open CurvatureImageIterations (linearImage unitBall coe_linearImage continuous_linearImage)
open UnifiedFlow.Image

variable {n : ℕ} {hn : 0 < n} {K : ConvexBody (Ambient n)}
    {C L : ℝ → ConvexBody (Ambient n)} {z : ℝ → Spherical.Space n}

theorem round_frame (hn : 0 < n) (I : IsImage (index n) (one n) K K) :
    ∃ U : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det U.toLinearMap = 1 ∧
      linearImage U.toLinearMap K = unitBall (n+1) := by
  obtain ⟨T,he,hd⟩ := ellipsoid_det hn I
  obtain ⟨U,hU,hu⟩ := Affine.orient (show 2 ≤ n+1 from by omega) T.symm
  rw [Affine.det_inverse,abs_inv,hd,inv_one] at hU
  refine ⟨U,hU,?_⟩
  have hx (x : Ambient n) : x ∈ K ↔ ‖T.symm x‖ ≤ 1 := by
    have eq := Affine.inv_image T (unitBall (n+1))
    rw [← he] at eq
    rw [← mem_closedBall_zero_iff]
    change x ∈ K ↔ T.symm x ∈ (unitBall (n+1) : Set (Ambient n))
    rw [← eq,coe_linearImage]
    exact (T.symm.injective.mem_set_image).symm
  apply ConvexBody.ext
  rw [coe_linearImage]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change U y ∈ closedBall (0 : Ambient n) 1
    rw [mem_closedBall_zero_iff]
    rw [hu]
    exact (hx y).mp hy
  intro hx'
  refine ⟨U.symm x,(hx _).mpr ?_,U.apply_symm_apply x⟩
  rw [← hu,U.apply_symm_apply]
  exact mem_closedBall_zero_iff.mp hx'

theorem round_sequence (P : Image.Family hn (index n) (one n) z C L) :
    ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      Tendsto (fun i => linearImage (T i).toLinearMap (C (s i))) atTop (𝓝 (unitBall (n+1))) := by
  obtain ⟨K,s,T,hs,ht,hT,hK,_,_,I⟩ := first_fixed P
  obtain ⟨U,hu,h⟩ := round_frame hn I
  refine ⟨s,fun i => (T i).trans U,hs,ht,fun i => ?_,?_⟩
  · change LinearMap.det (U.toLinearMap.comp (T i).toLinearMap) = 1
    rw [LinearMap.det_comp,hu,hT,one_mul]
  have he := ((continuous_linearImage U.toLinearMap).tendsto _).comp hK
  rw [h] at he
  refine he.congr fun i => ?_
  apply ConvexBody.ext
  simp only [Function.comp_apply,coe_linearImage,Set.image_image]
  rfl

end GaussFlow.Critical
