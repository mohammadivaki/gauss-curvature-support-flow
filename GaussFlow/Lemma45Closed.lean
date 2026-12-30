import GaussFlow.Lemma45

/-! # Lemma 4.5 on the closed interval of existence -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open UnifiedFlow GuanMa GuanMa.Parallel Pinching Continuation
variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t T : ℝ} (u : Directions n)

open Spherical.Space

theorem continuous_slab (hD : Icc 0 T ⊆ D) :
    ContinuousOn (F P).uncurry (Icc 0 T ×ˢ univ) := by
  rintro ⟨s,v⟩ ⟨hs,_⟩
  let B := model (P.B s).dual
  obtain ⟨g,hg,hq⟩ := P.dual_extension (hD hs) v
  let ι := fun z : ℝ × Directions n => (z.1,z.2.val)
  have hi : Continuous ι := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  let Y := fun z : ℝ × Directions n => ∑ i, dd (g z.1) z.2.val
    (transport B v i z.2.val) (transport B v i z.2.val)
  have hy : ContinuousAt Y (s,v) := by
    unfold ContinuousAt Y
    refine tendsto_finsetSum _ fun i _ => ?_
    have ht : ContinuousAt (fun z : ℝ × Directions n => transport B v i z.2.val) (s,v) :=
      (GRW.transport_c B v i).comp (f:=Prod.snd) (x:=(s,v)) continuous_snd.continuousAt
    have hc := (smooth_dx (smooth_dx hg)).continuousAt.comp (f:=ι) (x:=(s,v)) hi.continuousAt
    exact (hc.clm_apply ht).clm_apply ht
  have he : (F P).uncurry =ᶠ[𝓝[Icc 0 T ×ˢ univ] (s,v)] Y := by
    have hh : Tendsto ι (𝓝 (s,v)) (𝓝 (s,v.val)) := hi.continuousAt
    have he := hh.eventually (eventually_eventually_nhds.mpr hq)
    have h₁ := (show Tendsto (fun z : ℝ × Directions n => z.2.val) (𝓝 (s,v)) (𝓝 v.val) from
      (continuous_subtypeVal.comp continuous_snd).continuousAt).eventually (regular_near v)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,mem_nhdsWithin_of_mem_nhds h₁]
      with z hz hz' hd
    have ht' : Tendsto (fun x : Ambient n => (z.1,x)) (𝓝 z.2.val) (𝓝 (ι z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have ha : g z.1 =ᶠ[𝓝 z.2.val] (P.B z.1).dual.K.innerSupportFun :=
      (ht'.eventually hz').mono fun _ h => h (hD hz.1)
    change F P z.1 z.2 = _
    rw [F,transported v _ B _ hd.2]
    exact Finset.sum_congr rfl fun _ _ => dd_congr _ _ ha.symm
  exact hy.continuousWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin ⟨hs,mem_univ _⟩)

private theorem upper_from_left {g : ℝ → ℝ} (hD : Icc 0 T ⊆ D)
    (ht : t ∈ Ioc 0 T) (hg : ContinuousAt g t) (hb : ∀ s ∈ Ioo 0 T, F P s u ≤ g s) :
    F P t u ≤ g t := by
  have he : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 T :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1)).mono fun _ hs => ⟨hs.1, hs.2.trans_le ht.2⟩
  have htend : Tendsto (fun s => (s,u)) (𝓝[<] t) (𝓝[Icc 0 T ×ˢ univ] (t,u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      tendsto_const_nhds,?_⟩
    exact he.mono fun s hs => ⟨Ioo_subset_Icc_self hs,mem_univ _⟩
  have hc := (continuous_slab P hD (t,u) ⟨Ioc_subset_Icc_self ht,mem_univ _⟩).tendsto
  exact le_of_tendsto_of_tendsto (hc.comp htend) (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (he.mono hb)

private def before (P : Polar.Family n (Icc 0 T)) : Polar.Family n (Ico 0 T) where
  B := P.B
  F := P.F
  agrees s hs := P.agrees s (Ico_subset_Icc_self hs)
  smooth s hs := P.smooth s (Ico_subset_Icc_self hs)

variable (Q : Polar.Family n (Icc 0 T)) {a b d M : ℝ}
  (hf : ExpandsOn n (Critical.index n) (Critical.one n) (Icc 0 T) Q.h Q.S)
  (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 0 < M)
  (hh : ∀ t ∈ Icc 0 T, ∀ v, Q.h t v ∈ Icc a b)
  (hs : ∀ t ∈ Icc 0 T, ∀ v, Q.S t v ∈ Icc d M)

include hf in
private theorem before_equation :
    ExpandsOn n (Critical.index n) (Critical.one n) (Ico 0 T) (before Q).h (before Q).S := by
  intro s hs
  obtain ⟨hd,hv⟩ := hf _ (Ico_subset_Icc_self hs)
  exact ⟨hd,fun v => ⟨(hv v).1,(hv v).2.mono Ico_subset_Icc_self⟩⟩

include hf hn ha hb hd hM hh hs

theorem smoothing_closed (ht : t ∈ Ioc 0 T) :
    F Q t u ≤ cutoff (C n a b M) (K n a b d) (expn n) +
      weight (K n a b d) (expn n) * t^(-(↑(n-1):ℝ)) := by
  refine upper_from_left Q u (g:=fun s => cutoff (C n a b M) (K n a b d) (expn n) +
      weight (K n a b d) (expn n) * s^(-(↑(n-1):ℝ))) (Subset.refl _) ht ?_ ?_
  · exact continuousAt_const.add (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl ht.1.ne')))
  intro s h
  exact smoothing (before Q) u hn ha hb hd hM (Motion.Window.finite (h.1.trans h.2))
    (before_equation Q hf) ⟨h.1.le,h.2⟩ (fun r hr => hh r (Icc_subset_Icc_right h.2.le hr))
    (fun r hr => hs r (Icc_subset_Icc_right h.2.le hr)) h.1

theorem uniform_closed {Z : ℝ} (hz : ∀ v, F Q 0 v ≤ Z) (ht : t ∈ Icc 0 T) :
    F Q t u ≤ max Z (cutoff (C n a b M) (K n a b d) (expn n)) := by
  rcases ht.1.eq_or_lt with he|hpos
  · rw [← he]
    exact (hz _).trans (le_max_left _ _)
  refine upper_from_left Q u (g:=fun _ => max Z (cutoff (C n a b M) (K n a b d) (expn n)))
    (Subset.refl _) ⟨hpos,ht.2⟩ continuousAt_const ?_
  intro s h
  exact uniform_bound (before Q) u hn ha hb hd hM (Motion.Window.finite (h.1.trans h.2))
    (before_equation Q hf) ⟨h.1.le,h.2⟩ (fun r hr => hh r (Icc_subset_Icc_right h.2.le hr))
    (fun r hr => hs r (Icc_subset_Icc_right h.2.le hr)) hz

end GaussFlow.Trace

namespace GaussFlow

open UnifiedFlow UnifiedFlow.Polar Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {a b d M : ℝ} {T : ℝ}

theorem lemma_4_5_closed (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 0 < M) :
    ∃ L > 0, ∀ {T : ℝ} (P : Polar.Family n (Icc 0 T)),
      ExpandsOn n (Critical.index n) (Critical.one n) (Icc 0 T) P.h P.S →
      (∀ s ∈ Icc 0 T, ∀ v, P.h s v ∈ Icc a b) →
      (∀ s ∈ Icc 0 T, ∀ v, P.S s v ∈ Icc d M) →
      ∀ t ∈ Ioc 0 T, let Z := L * (1 + t^(-(↑(n-1):ℝ)))
      Curvatures (P.B t) (M⁻¹ / Z^(n-1)) Z := by
  let c := C n a b M
  let k := Trace.K n a b d
  let r := expn n
  let l := cutoff c k r
  let w := weight k r
  have hl : 0 < l := cutoff_pos
  have hw : 0 < w := weight_pos (K_pos hn ha hb hd) (expn_pos hn)
  refine ⟨l+w,by positivity,?_⟩
  intro T P hf hh hs t ht
  have hp := ht.1
  dsimp only
  apply from_trace (by positivity) _ (fun u => (hs t (Ioc_subset_Icc_self ht) u).2)
  intro u
  have hv : F P t u ≤ l + w * t^(-(↑(n-1):ℝ)) :=
    smoothing_closed u P hf hn ha hb hd hM hh hs ht
  change F P t u ≤ _
  linarith only [hv,hw,mul_pos hl (Real.rpow_pos_of_pos hp (-(↑(n-1):ℝ)))]

theorem lemma_4_5_uniform (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 0 < M)
    (P : Polar.Family n (Icc 0 T))
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) (Icc 0 T) P.h P.S)
    (hh : ∀ s ∈ Icc 0 T, ∀ v, P.h s v ∈ Icc a b)
    (hs : ∀ s ∈ Icc 0 T, ∀ v, P.S s v ∈ Icc d M)
    {Z : ℝ} (hz : ∀ v, F P 0 v ≤ Z) :
    let B := max Z (cutoff (C n a b M) (Trace.K n a b d) (expn n))
    ∀ t ∈ Icc 0 T, Curvatures (P.B t) (M⁻¹ / B^(n-1)) B := by
  intro B t ht
  apply from_trace (lt_of_lt_of_le cutoff_pos (le_max_right _ _)) _
    (fun u => (hs t ht u).2)
  exact fun u => uniform_closed u P hf hn ha hb hd hM hh hs hz ht

/-- The same constant in both inequalities on p. 2144. -/
theorem lemma_4_5_paper (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ {T : ℝ} (P : Polar.Family n (Icc 0 T)),
      ExpandsOn n (Critical.index n) (Critical.one n) (Icc 0 T) P.h P.S →
      (∀ s ∈ Icc 0 T, ∀ v, P.h s v ∈ Icc a b) →
      (∀ s ∈ Icc 0 T, ∀ v, (P.S s v)⁻¹ ∈ Icc d M) →
      ∀ t ∈ Ioc 0 T, let Z := 1 + t^(-(↑(n-1):ℝ))
      Curvatures (P.B t) (1 / (C * Z^(n-1))) (C * Z) := by
  obtain ⟨L,hL,hest⟩ := lemma_4_5_closed hn ha hb (inv_pos.mpr hM) (inv_pos.mpr hd)
  let C := max L (d⁻¹ * L^(n-1))
  have hC : 0 < C := hL.trans_le (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro T P hf hh hs t ht Z u
  have hs' (s : ℝ) (hst : s ∈ Icc 0 T) (v) : P.S s v ∈ Icc M⁻¹ d⁻¹ := by
    obtain ⟨h₁,h₂⟩ := hs s hst v
    simpa only [mem_Icc,inv_inv] using And.intro (inv_anti₀ (hd.trans_le h₁) h₂) (inv_anti₀ hd h₁)
  obtain ⟨e,k,hk,hbnd⟩ := hest P hf hh hs' t ht u
  have hp := ht.1
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨e,k,hk,fun i => ⟨?_,(hbnd i).2.trans
    (mul_le_mul_of_nonneg_right (show L ≤ C from le_max_left ..) hZ.le)⟩⟩
  refine le_trans ?_ (hbnd i).1
  change 1 / (C * Z^(n-1)) ≤ (d⁻¹)⁻¹ / (L * Z)^(n-1)
  rw [inv_inv,mul_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hd).mp
    (show d⁻¹ * L^(n-1) ≤ C from le_max_right ..)) (by positivity)

theorem lemma_4_5_uniform_exists (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hM : 0 < M) (hT : 0 ≤ T) (P : Polar.Family n (Icc 0 T))
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) (Icc 0 T) P.h P.S)
    (hh : ∀ s ∈ Icc 0 T, ∀ v, P.h s v ∈ Icc a b)
    (hs : ∀ s ∈ Icc 0 T, ∀ v, P.S s v ∈ Icc d M) :
    ∃ l > 0, ∃ L > 0, ∀ t ∈ Icc 0 T, Curvatures (P.B t) l L := by
  have hc : ContinuousOn (F P 0) univ :=
    (continuous_slab P (Subset.refl _)).comp (f:=fun u : Directions n => ((0 : ℝ),u))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨left_mem_Icc.mpr hT,mem_univ _⟩)
  obtain ⟨Z,hZ⟩ := isCompact_univ.exists_bound_of_continuousOn hc
  let B := max Z (cutoff (C n a b M) (Trace.K n a b d) (expn n))
  have hB : 0 < B := lt_of_lt_of_le cutoff_pos (le_max_right _ _)
  have hz : ∀ u, F P 0 u ≤ Z := fun u => le_trans (le_abs_self _) (by
    simpa [Real.norm_eq_abs] using hZ u (mem_univ _))
  exact ⟨M⁻¹ / B^(n-1),by positivity,B,hB,
    lemma_4_5_uniform hn ha hb hd hM P hf hh hs hz⟩

end GaussFlow

