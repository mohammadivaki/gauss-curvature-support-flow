import GaussFlow.Covariance
import GaussFlow.John
import GaussFlow.EntropyPoint

/-! # The Santaló point and Blaschke selection at the critical exponent -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow

open UnifiedFlow.Image
open CurvatureImageIterations (E translate linearImage translate_eq_vadd supportOnSphere
  HasOriginInInterior hasOriginInInterior_linearImage hasOriginInInterior_translate_neg)

namespace GaussFlow.Critical

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K J L : ConvexBody (Ambient n)}


open UnifiedFlow.Center UnifiedFlow.Bounds

theorem translated_mean (K : ConvexBody (Ambient n)) (x : Ambient n) :
    Affine.powerMean (index n) (translate K (-x)) =
      Center.energy K (index n) (one n) x / (dω n).real univ := by
  rw [powerMean_eq,translate_eq_vadd,Center.energy,gap_eq]
  rfl

theorem santalo_of_centered (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hc : Centered (index n) (one n) (supportFn K)) : Affine.IsSantalo K := by
  have he : GaussFlow.Entropy.IsPoint (index n) (one n) K 0 :=
    ⟨hi,by rw [GaussFlow.Entropy.gap_zero]; exact hc⟩
  refine ⟨hi,fun y hy => ?_⟩
  by_cases h : 0 = y
  · rw [← h,neg_zero,CurvatureImageIterations.translate_zero]
  have hlt := he.neg (index_neg n) (one_cont n) (one_pos n) hy h
  unfold Center.energy at hlt
  rw [GaussFlow.Entropy.gap_zero] at hlt
  rw [powerMean_eq,translated_mean]
  exact div_le_div_of_nonneg_right hlt.le (mass_pos_one _).le

theorem centered_of_santalo (hn : 0 < n) (h : Affine.IsSantalo K) :
    Centered (index n) (one n) (supportFn K) := by
  have he := GaussFlow.Entropy.point_spec (p := index n) hn
    (show (interior (K : Set (Ambient n))).Nonempty from ⟨0,h.1⟩)
    (one_cont n) (one_pos n) (Or.inl ⟨rfl,index_ne n⟩)
  have heq : GaussFlow.Entropy.point (index n) (one n) K = 0 := by
    by_contra hne
    have hlt := he.neg (index_neg n) (one_cont n) (one_pos n) h.1 hne
    have hle := h.2 _ he.1
    rw [powerMean_eq,translated_mean,div_le_div_iff_of_pos_right (mass_pos_one n)] at hle
    unfold Center.energy at hlt
    rw [GaussFlow.Entropy.gap_zero] at hlt
    exact hlt.not_ge hle
  have hf := he.2
  rw [heq,GaussFlow.Entropy.gap_zero] at hf
  exact hf

theorem transport (hn : 0 < n) (T : Ambient n ≃ₗ[ℝ] Ambient n)
    (hT : LinearMap.det T.toLinearMap = 1) (I : IsImage (index n) (one n) K J) :
    ∃ L, IsImage (index n) (one n) (linearImage T.toLinearMap K) L ∧
      vol L = vol J ∧ mix (linearImage T.toLinearMap K) L = mix K J := by
  have hn' : 2 ≤ n+1 := by omega
  have he := (santalo_of_centered I.inside I.balanced).map hn' T
  have hu : Affine.powerMean (index n) (linearImage T.toLinearMap K) = 1 := by
    unfold index
    rw [Affine.mean_image T hn' I.inside,Affine.det_inverse,hT,inv_one,abs_one,one_mul]
    exact (unit_iff K).mpr I.unit
  obtain ⟨L,hL⟩ := exists_image hn (one_cont n) (one_pos n) he.1 ((unit_iff _).mp hu)
    (centered_of_santalo hn he)
  exact ⟨L,hL,invariants hn T hT I hL⟩

theorem radius (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ {K J : ConvexBody (Ambient n)}, IsImage (index n) (one n) K J →
      (K : Set (Ambient n)) ⊆ closedBall 0 R → ∀ u : Sphere n, r ≤ K.innerSupportFun u.val := by
  obtain ⟨r,hr,h⟩ := inverse_lower n hR ((dω n).real univ)
  refine ⟨r,hr,fun {K J} I hb => ?_⟩
  have hh : ∀ u : Sphere n, profile K u ≤ R :=
    (CurvatureImageIterations.subset_closedBall_iff_supportOnSphere_le hR.le).mp hb
  have hp (u : Sphere n) : 0 < profile K u := (K.innerSupportFun_pos_iff I.inside).mpr
    (norm_ne_zero_iff.mp (by simp))
  refine h _ (profile_cont K) hp (supp_lip hR (profile_support K) hh) ?_
  have hu := I.unit
  rw [mass_one] at hu
  simp only [moment,one,div_one,index,Nat.cast_succ] at hu
  exact hu.le

/-- The extra use of John in Lemma 7.8. Both limits are taken on the
same subsequence, with the centroid convention of §3. -/
theorem select (hn : 0 < n) {C L : ℕ → ConvexBody (Ambient n)}
    (H : ∀ i, IsImage (index n) (one n) (C i) (L i)) :
    ∃ (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n) (D : ℕ → ConvexBody (Ambient n))
      (K J : ConvexBody (Ambient n)) (l : ℕ → ℕ), StrictMono l ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      (∀ i, vol (D i) = vol (L i)) ∧
      (∀ i, mix (linearImage (T i).toLinearMap (C i)) (D i) = mix (C i) (L i)) ∧
      Tendsto ((fun i => linearImage (T i).toLinearMap (C i)) ∘ l) atTop (𝓝 K) ∧
      Tendsto (D ∘ l) atTop (𝓝 J) ∧ IsImage (index n) (one n) K J := by
  choose T hT hb using fun i => Affine.bounded (show 2 ≤ n+1 by omega)
    (santalo_of_centered (H i).inside (H i).balanced) ((unit_iff _).mpr (H i).unit)
  choose D hD hv hm using fun i => transport hn (T i) (hT i) (H i)
  let A (i : ℕ) := linearImage (T i).toLinearMap (C i)
  let R := 2 * ((n+1 : ℕ) : ℝ)
  have hc := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) R)
  obtain ⟨K,_,l,ml,hK⟩ := hc.tendsto_subseq (x:=A) hb
  obtain ⟨r,hr,h⟩ := radius n (show 0 < R by unfold R; positivity)
  have hi := WeakMeasure.limit_inside hK hr (fun i => h (hD (l i)) (hb (l i)))
  obtain ⟨J,I,hJ⟩ := limit_image hn (one_cont n) (one_pos n) hi (E:=D ∘ l)
    (fun i => hD (l i)) hK
  exact ⟨T,D,K,J,l,ml,hT,hv,hm,hK,hJ,I⟩

end GaussFlow.Critical
