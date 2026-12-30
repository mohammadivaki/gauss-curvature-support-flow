module
public import GaussFlow.EntropyTangent

/-!
# Lemma 3.1, the unweighted case

To allow a singular derivative when a supporting hyperplane passes through
the candidate point, first minimize on the compact sets on which the
support gap is at least δ. At a putative boundary limit the reflected
directions in the proof on pp. 2140–2141 give a strictly positive test
integral. Truncation affects only the upper hemisphere. The corresponding
one-sided derivative at the constrained minima gives the opposite sign.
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


theorem gap_joint (K : ConvexBody (Ambient n)) : Continuous (Function.uncurry (Center.gap K)) :=
  ((profile_cont K).comp continuous_snd).sub
    (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd))

theorem functional_deriv (p : ℝ) (hδ : 0 < δ) (hy : y ∈ core K δ) (v : Ambient n) :
    HasDerivAt (fun t : ℝ => functional p (fun _ => 1) K (y + t • v))
      (∫ u : Sphere n, ⟪u.val,v⟫ * weight p (Center.gap K y u) ∂dω n) 0 := by
  let D := {t : ℝ | y + t • v ∈ core K (δ/2)}
  have hd : (0:ℝ) ∈ interior D := by
    have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
    apply mem_interior_iff_mem_nhds.mpr
    apply hc.continuousAt.preimage_mem_nhds
    rw [zero_smul,add_zero]
    exact core_nhds (half_lt_self hδ) hy
  let H := fun (t : ℝ) u => Center.gap K (y + t • v) u
  let G := fun (t : ℝ) (u : Sphere n) => ⟪u.val,v⟫ * weight p (H t u)
  have hc : Continuous (Function.uncurry H) :=
    ((profile_cont K).comp continuous_snd).sub
      ((continuous_const.add (continuous_fst.smul continuous_const)).inner
        (continuous_subtypeVal.comp continuous_snd))
  have hs : MapsTo (Function.uncurry H) (D ×ˢ univ) (Ioi 0) :=
    fun x hx => (half_pos hδ).trans_le (hx.1 x.2)
  have hf : ContinuousOn (Function.uncurry (fun t u => primitive p (H t u))) (D ×ˢ univ) :=
    (primitive_cont p).comp hc.continuousOn hs
  have hg : ContinuousOn (Function.uncurry G) (D ×ˢ univ) :=
    ((continuous_subtypeVal.comp continuous_snd).inner continuous_const).continuousOn.fun_mul
      ((weight_continuous p).comp hc.continuousOn hs)
  have he : HasDerivAt (fun t : ℝ => ∫ u, primitive p (H t u) ∂dω n) (∫ u, G 0 u ∂dω n) 0 := by
    refine diff_int (F := fun t u => primitive p (H t u)) (G := G) hf
      (hg.mono (fun _ hx => ⟨interior_subset hx.1,hx.2⟩)) ?_ hd
    intro t ht u
    have ha : HasDerivAt (fun t : ℝ => H t u) (-⟪v,u.val⟫) t := by
      simp only [H,Center.gap,inner_add_left,real_inner_smul_left]
      simpa using (((hasDerivAt_id' t).mul_const ⟪v,u.val⟫).const_add
        ⟪y,u.val⟫).const_sub (profile K u)
    have hpos : 0 < H t u := hs (show (t,u) ∈ D ×ˢ univ from ⟨interior_subset ht,trivial⟩)
    apply ((primitive_deriv p hpos).comp t ha).congr_deriv
    unfold G
    rw [real_inner_comm v]
    ring
  simpa only [functional,div_one,H,G,zero_smul,add_zero] using he

theorem point_of_core (hδ : 0 < δ) (hr : δ < r) (hy : y ∈ core K r)
    (hm : IsMinOn (functional p (fun _ => 1) K) (core K δ) y) :
    IsPoint p (fun _ => 1) K y := by
  refine ⟨interior_of_gap (fun u => (hδ.trans hr).trans_le (hy u)),?_⟩
  intro v
  have h := hm.hasLineDerivAt_eq_zero (functional_deriv p (hδ.trans hr) hy v) (by
    have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
    apply hc.continuousAt.preimage_mem_nhds
    rw [zero_smul,add_zero]
    exact core_nhds hr hy)
  simp only [div_one]
  simp only [weight,mul_left_comm _ (orientation p),integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by unfold orientation; split <;> norm_num)

theorem gap_near (K : ConvexBody (Ambient n)) (x y : Ambient n) (u : Sphere n) :
    Center.gap K x u - dist x y ≤ Center.gap K y u := by
  have h := real_inner_le_norm (y-x) u.val
  rw [inner_sub_left,norm_eq_of_mem_sphere,mul_one,← dist_eq_norm,dist_comm] at h
  unfold Center.gap
  linarith

private theorem reflected_nonpos (hp : p ≠ 1) (hδ : 0 < δ) (hy : y ∈ core K δ)
    (hm : IsMinOn (functional p (fun _ => 1) K) (core K δ) y)
    (v : Sphere n) (hr : δ < r)
    (hl : ∀ u : Sphere n, ⟪u.val,v.val⟫ ≤ 0 → r ≤ Center.gap K y u) :
    (∫ u, test v r (weight p) (Center.gap K y) u ∂dω n) ≤ 0 := by
  have hh : 0 ≤ ∫ u : Sphere n, ⟪u.val,-v.val⟫ * weight p (Center.gap K y u) ∂dω n := by
    apply ge_of_tendsto (functional_deriv p hδ hy (-v.val)).tendsto_slope_zero_right
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr hr))] with t ht ht'
    rw [zero_add,zero_smul,add_zero,smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr (hm ?_))
    intro u
    rcases le_total ⟪u.val,v.val⟫ 0 with hu|hu
    · have h := gap_near K y (y + t • -v.val) u
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_neg,
        norm_eq_of_mem_sphere,Real.norm_eq_abs,abs_of_pos ht,mul_one] at h
      linarith only [h,hl u hu,ht']
    · have h : δ ≤ Center.gap K y u := hy u
      unfold Center.gap at *
      rw [inner_add_left,real_inner_smul_left,inner_neg_left,real_inner_comm u.val v.val]
      linarith only [h,mul_nonneg (le_of_lt ht) hu]
  simp only [inner_neg_right,neg_mul,integral_neg,neg_nonneg] at hh
  have hpos : ∀ u, 0 < Center.gap K y u := fun u => hδ.trans_le (hy u)
  have hc : Continuous (fun u : Sphere n => ⟪u.val,v.val⟫ * weight p (Center.gap K y u)) :=
    (continuous_subtypeVal.inner continuous_const).mul
      ((weight_continuous p).comp_continuous (gap_cont K y) hpos)
  refine le_trans ?_ hh
  apply integral_mono (int_of_cont (test_cont v (hδ.trans hr) (weight_continuous p) (gap_cont K y)))
    (int_of_cont hc)
  intro u
  unfold test
  rcases le_total ⟪u.val,v.val⟫ 0 with h|h
  · rw [max_eq_right (hl u h)]
  exact mul_le_mul_of_nonneg_left ((weight_strictAnti hp).antitoneOn (hpos u)
    ((hδ.trans hr).trans_le (le_max_left _ _)) (le_max_right _ _)) h

theorem gap_limit_interior (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    {Y : ℕ → Ambient n} {d : ℕ → ℝ} (hd : ∀ i, 0 < d i) (hd' : Tendsto d atTop (𝓝 0))
    (hY : ∀ i, Y i ∈ core K (d i))
    (hm : ∀ i, IsMinOn (functional p (fun _ => 1) K) (core K (d i)) (Y i))
    (h : Tendsto Y atTop (𝓝 y)) : y ∈ interior (K : Set (Ambient n)) := by
  apply interior_of_gap
  intro w
  by_contra! hbad
  have ht : (interior (((-y) +ᵥ K : ConvexBody (Ambient n)) : Set (Ambient n))).Nonempty := by
    change (interior ((Homeomorph.addLeft (-y)) '' (K : Set (Ambient n)))).Nonempty
    rw [← Homeomorph.image_interior]
    exact hi.image _
  rw [gap_eq] at hbad
  obtain ⟨v,r,hr,hv,hl⟩ := separating_normal ht hbad
  have hopp : r < profile ((-y) +ᵥ K) (-v) := by
    have hh := hl (-v) (by simp [coe_neg_sphere,inner_neg_left,norm_eq_of_mem_sphere])
    linarith
  have hpos := reflected_test_pos hv hr hopp (weight_continuous p) (weight_strictAnti hp)
  rw [← gap_eq] at hpos
  have hc : Continuous (fun x => ∫ u, test v r (weight p) (Center.gap K x) u ∂dω n) := by
    have hF : Continuous (Function.uncurry (fun x => test v r (weight p) (Center.gap K x))) :=
      ((continuous_subtypeVal.comp continuous_snd).inner continuous_const).mul
        ((weight_continuous p).comp_continuous (continuous_const.max (gap_joint K))
          (fun _ => hr.trans_le (le_max_left _ _)))
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := dω n) hF isCompact_univ)
  obtain ⟨i,hi₁,hi₂,hi₃⟩ := ((hd'.eventually (gt_mem_nhds hr)).and
    ((h.eventually (ball_mem_nhds y hr)).and
      ((hc.continuousAt.tendsto.comp h).eventually (lt_mem_nhds hpos)))).exists
  apply hi₃.not_ge
  refine reflected_nonpos hp (hd i) (hY i) (hm i) v hi₁ ?_
  intro u hu
  have hh := hl u hu
  rw [← gap_eq] at hh
  have hdist := mem_ball.mp hi₂
  rw [dist_comm] at hdist
  linarith only [hh,hdist,gap_near K y (Y i) u]


theorem exists_unweighted (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ x, IsPoint p (fun _ => 1) K x := by
  obtain ⟨z,r,hr,hz⟩ := exists_core hi
  let d := fun j : ℕ => min r (1/(j+1:ℝ))
  have hd : ∀ i, 0 < d i := fun i => lt_min hr (by positivity)
  have hd' : Tendsto d atTop (𝓝 0) := by
    simpa only [min_eq_right hr.le] using
      ((tendsto_const_nhds (x := r)).min tendsto_one_div_add_atTop_nhds_zero_nat)
  have hf i : ∃ y ∈ core K (d i), IsMinOn (functional p (fun _ => 1) K) (core K (d i)) y :=
    (core_compact K (hd i).le).exists_isMinOn
      ⟨z,fun u => (min_le_left _ _).trans (hz u)⟩
      (functional_cont p continuous_const (fun _ => one_pos) (hd i))
  choose Y hY hm using hf
  obtain ⟨y,_,σ,hσ,h⟩ := K.isCompact.tendsto_subseq
    (fun i => core_subset (hd i).le (hY i))
  have hds := hd'.comp hσ.tendsto_atTop
  have hh := gap_limit_interior hp hi (fun i => hd (σ i)) hds
    (fun i => hY (σ i)) (fun i => hm (σ i)) h
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty (gap_cont K y).continuousOn
  have hu' := half_pos (gap_pos hh u)
  obtain ⟨i,hd₁,hi'⟩ := ((hds.eventually (gt_mem_nhds hu')).and
    (h.eventually (ball_mem_nhds y hu'))).exists
  refine ⟨Y (σ i),point_of_core (hd (σ i)) hd₁ ?_ (hm (σ i))⟩
  intro v
  have hdist : dist (Y (σ i)) y < Center.gap K y u / 2 := mem_ball.mp hi'
  rw [dist_comm] at hdist
  have hmin : Center.gap K y u ≤ Center.gap K y v := hu (mem_univ v)
  linarith only [hmin,gap_near K y (Y (σ i)) v,hdist]

end GaussFlow.Entropy
