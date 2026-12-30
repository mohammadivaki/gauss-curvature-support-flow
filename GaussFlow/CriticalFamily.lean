import GaussFlow.CriticalPosition
import UnifiedFlow.ImageSection

/-!
# Lemma 7.8 and the limiting equation in §8.2

In the time variable fixing the polar volume, the right side of (7.1)
is bounded below by a positive constant if the quotient stays away
from one. As in §7, the contradiction follows by selecting a convergent
subsequence after applying a possibly different special linear map
at each time.
-/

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


variable {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
    (P : Family hn (index n) (one n) z C L)
include P

theorem limits {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n) (K J : ConvexBody (Ambient n))
      (l : ℕ → ℕ), StrictMono l ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      Tendsto (fun i => linearImage (T i).toLinearMap (C (w (l i)))) atTop (𝓝 K) ∧
      Tendsto ((vol ∘ C) ∘ (w ∘ l)) atTop (𝓝 (vol K)) ∧
      Tendsto ((vol ∘ L) ∘ (w ∘ l)) atTop (𝓝 (vol J)) ∧
      Tendsto ((fun t => mix (C t) (L t)) ∘ (w ∘ l)) atTop (𝓝 (mix K J)) ∧
      IsImage (index n) (one n) K J := by
  obtain ⟨T,D,K,J,l,ml,hT,hv,hm,hK,hJ,I⟩ :=
    select hn (C:=C ∘ w) (L:=L ∘ w) (fun i => P.image _ (hw i).le)
  refine ⟨T ∘ l,K,J,l,ml,fun i => hT (l i),hK,?_,?_,?_,I⟩
  · exact (continuous_vol.continuousAt.tendsto.comp hK).congr'
      (Eventually.of_forall fun i => volume_map _ (hT (l i)) _)
  · exact (continuous_vol.continuousAt.tendsto.comp hJ).congr'
      (Eventually.of_forall fun i => hv (l i))
  · exact (continuous_mix.continuousAt.tendsto.comp (hK.prodMk_nhds hJ)).congr'
      (Eventually.of_forall fun i => hm (l i))

theorem lemma_7_8 :
    ∃ w : ℕ → ℝ, (∀ i, 0 < w i) ∧ Tendsto w atTop atTop ∧
      Tendsto ((fun s => mix (C s) (L s) / vol (L s)) ∘ w) atTop (𝓝 1) := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  let s (i : ℕ) := (i:ℝ)+1
  have hs (i) : 0 < s i := by unfold s; positivity
  have ht : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨_,K,J,l,ml,_,_,hK,hJ,_,I⟩ := limits P hs
  have hlog := limit_logB n (index n) (mass_pos (dω n) P.flow.contφ P.flow.posφ)
    (vol_pos ⟨0,I.inside⟩) (vol_pos I.full)
    hK hJ
  have hb := (cofinal (P.lemma_5_3 (index_ne n)).2 (s:=s ∘ l) (fun i => hs (l i))
    (ht.comp ml.tendsto_atTop) hlog).1
  exact UnifiedFlow.Image.lemma_7_8 (b:=fun t => logB n (index n) (mass (dω n) (one n)) (vol (C t)) (vol (L t)))
    (q:=fun t => ((n:ℝ)+1) * Image.eta n (one n) z t)
    (mul_pos (show 0 < (n:ℝ)+1 by positivity) (eta_pos P.flow le_rfl))
    (fun t h => mul_le_mul_of_nonneg_left (Image.eta_mono P.flow (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h.le) (by positivity))
    (fun _ h => P.derivative (index_ne n) h) (fun _ h => P.ratio_ge h) hb


/-- The first limit in §8.2 is a fixed point of the curvature image. -/
theorem first_fixed :
    ∃ (K : ConvexBody (Ambient n)) (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      Tendsto (fun i => linearImage (T i).toLinearMap (C (s i))) atTop (𝓝 K) ∧
      Tendsto ((vol ∘ C) ∘ s) atTop (𝓝 (vol K)) ∧
      Tendsto ((vol ∘ L) ∘ s) atTop (𝓝 (vol K)) ∧ IsImage (index n) (one n) K K := by
  obtain ⟨w,hw,ht,hr⟩ := lemma_7_8 P
  obtain ⟨T,K,J,l,ml,hT,hK,hv,hu,hm,I⟩ := limits P hw
  have he : mix K J / vol J = 1 := tendsto_nhds_unique
    (hm.div hu (vol_pos I.full).ne') (hr.comp ml.tendsto_atTop)
  have heq := I.fixed_of_mix hn P.flow.contφ P.flow.posφ
    ((div_eq_one_iff_eq (vol_pos I.full).ne').mp he)
  subst J
  exact ⟨K,w ∘ l,T,fun i => hw (l i),ht.comp ml.tendsto_atTop,hT,hK,hv,hu,I⟩

end GaussFlow.Critical
