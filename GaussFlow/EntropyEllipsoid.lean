module
public import GaussFlow.EntropyPoint
public import GaussVendor.NonSymmetricJohn

/-!
# John's ellipsoid in Lemma 6.1

We use the inscribed ellipsoid J. The enclosing ellipsoid E of the
paper is (n+1)J after translation to John's center.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}


open CurvatureImageIterations (linearImage unitBall)

theorem john (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ (z : Ambient n) (T : Ambient n ≃ₗ[ℝ] Ambient n),
      let J := linearImage T.toLinearMap (unitBall (n+1))
      J ≤ (-z) +ᵥ K ∧ (-z) +ᵥ K ≤ ((n:ℝ)+1) • J := by
  obtain ⟨e,he₁,he₂,_⟩ := Convex.exists_affineEquiv_john_ellipsoid K.convex K.isCompact hi
  rw [finrank_euclideanSpace_fin,Nat.cast_succ] at he₂
  let z := e.symm 0
  let T := e.symm.linear
  have he (x : Ambient n) : e.symm x = T x + z := by
    simpa only [vadd_eq_add, add_zero, T, z] using e.symm.map_vadd 0 x
  refine ⟨z,T,?_⟩
  intro J
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [ConvexBody.mem_vadd,neg_neg]
    obtain ⟨y,hy,rfl⟩ := he₁ hx
    change z + T (e y) ∈ K
    have hs : z + T (e y) = y := (add_comm _ _).trans ((he _).symm.trans (e.symm_apply_apply _))
    exact hs.symm ▸ hy
  intro y hy
  rw [ConvexBody.mem_vadd,neg_neg] at hy
  let d : ℝ := (n:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  let a := e (z + y)
  have ha : ‖a‖ ≤ d := mem_closedBall_zero_iff.mp (he₂ ⟨z+y,hy,rfl⟩)
  have hu : d⁻¹ • a ∈ closedBall (0 : Ambient n) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_one₀ hd).mpr ha
  have he' : T a = y := by
    apply add_right_cancel (b := z)
    rw [← he,show a = e (z+y) from rfl,e.symm_apply_apply,add_comm]
  exact ⟨T (d⁻¹ • a),⟨d⁻¹ • a,hu,rfl⟩,by
    change d • T (d⁻¹ • a) = y
    rw [map_smul,smul_smul,mul_inv_cancel₀ hd.ne',one_smul,he']⟩

theorem ellipsoid (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hv : vol K = omega n) :
    ∃ (z : Ambient n) (J : ConvexBody (Ambient n)), z ∈ interior (K : Set (Ambient n)) ∧
      (0 : Ambient n) ∈ interior (J : Set (Ambient n)) ∧ J.IsOriginSymmetric ∧
      J ≤ (-z) +ᵥ K ∧ (-z) +ᵥ K ≤ ((n:ℝ)+1) • J ∧
      omega n / ((n:ℝ)+1)^(n+1) ≤ vol J := by
  obtain ⟨z,T,h⟩ := john hi
  let L : ConvexBody (Ambient n) := (-z) +ᵥ K
  let J := linearImage T.toLinearMap (unitBall (n+1))
  have h₁ : J ≤ L := h.1
  have h₂ : L ≤ ((n:ℝ)+1) • J := h.2
  have hJ : (0 : Ambient n) ∈ interior (J : Set (Ambient n)) :=
    CurvatureImageIterations.hasOriginInInterior_linearImage (A := T)
      (CurvatureImageIterations.hasOriginInInterior_unitBall _)
  have hz : z ∈ interior (K : Set (Ambient n)) := by
    apply CurvatureImageIterations.mem_interior_of_hasOriginInInterior_translate_neg
    rw [CurvatureImageIterations.translate_eq_vadd]
    exact interior_mono (show (J : Set (Ambient n)) ⊆ L from h₁) hJ
  refine ⟨z,J,hz,hJ,?_,h₁,h₂,?_⟩
  · rw [ConvexBody.isOriginSymmetric_def]
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨-u,CurvatureImageIterations.isOriginSymmetric_unitBall _ u hu,map_neg _ _⟩
  · have hh := CurvatureImageIterations.vol_mono h₂
    rw [CurvatureImageIterations.vol_smul_of_nonneg (by positivity),
      show L = CurvatureImageIterations.translate K (-z) from
        (CurvatureImageIterations.translate_eq_vadd _ _).symm,
      CurvatureImageIterations.vol_translate] at hh
    rw [← hv,div_le_iff₀' (by positivity)]
    exact hh

theorem ellipsoid_polar (ha : 0 < a) (hv : a ≤ vol J)
    (hJ : (0 : Ambient n) ∈ interior (J : Set (Ambient n))) (hs : J.IsOriginSymmetric) :
    (∫ u, profile J u ^ (-((n:ℝ)+1)) ∂dω n) ≤ polarBound n a := by
  unfold profile
  rw [polar_volume hJ]
  unfold polarBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀' ha]
  have h := volume_product J hJ hs
  rw [finrank_euclideanSpace_fin,Nat.cast_succ] at h
  exact (mul_le_mul_of_nonneg_right hv measureReal_nonneg).trans h

theorem diam_translate {R : ℝ} (hR : 0 ≤ R) (z : Ambient n)
    (h : (((-z) +ᵥ K : ConvexBody (Ambient n)) : Set (Ambient n)) ⊆ closedBall 0 R) :
    diam (K : Set (Ambient n)) ≤ 2 * R := by
  apply diam_le_of_subset_closedBall (x := z) hR
  intro x hx
  have hh : x-z ∈ ((-z) +ᵥ K : ConvexBody (Ambient n)) := by
    rw [ConvexBody.mem_vadd,neg_neg,add_sub_cancel]
    exact hx
  rw [mem_closedBall,dist_eq_norm]
  exact mem_closedBall_zero_iff.mp (h hh)

theorem diam_ellipsoid {R : ℝ} (hR : 0 ≤ R)
    (ho : (-z) +ᵥ K ≤ ((n:ℝ)+1) • J) (h : ∀ u, profile J u ≤ R) :
    diam (K : Set (Ambient n)) ≤ 2 * (((n:ℝ)+1) * R) := by
  refine diam_translate (by positivity) z ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := ho hx
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp ((profile_support J).subset_ball hR h hy)) (by positivity)

theorem long_segment {R : ℝ} (hR : 0 < R) (hs : J.IsOriginSymmetric)
    (u : Sphere n) (h : R < profile J u) :
    ∃ v : Sphere n, ∀ w : Sphere n, R * |⟪v.val,w.val⟫| ≤ profile J w := by
  obtain ⟨x,hx,hxu⟩ := (profile_support J u).1
  have hxR : R < ‖x‖ := h.trans_le (by
    rw [← hxu]; simpa [norm_eq_of_mem_sphere] using real_inner_le_norm x u.val)
  have hn := hR.trans hxR
  let v : Sphere n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hn.ne']⟩
  have he : x = ‖x‖ • v.val := by simp [v,smul_smul,hn.ne']
  refine ⟨v,fun w => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right hxR.le (abs_nonneg _)) ?_
  rw [← abs_of_nonneg (norm_nonneg x),← abs_mul,← real_inner_smul_left,← he]
  have hm := (profile_support J).inner_le (hs.neg_mem hx) w
  rw [inner_neg_left] at hm
  exact abs_le.mpr ⟨neg_le.mp hm,(profile_support J).inner_le hx w⟩

end GaussFlow.Entropy
