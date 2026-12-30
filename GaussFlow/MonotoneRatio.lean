module
public import GaussFlow.MonotoneExpansion

/-!
# Equation (7.1) and the subsequence of Lemma 7.8

We integrate on the original time interval. The same proof applies to
p = 0, with the weighted average of log h in place of the logarithm
of the p-th moment divided by p.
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

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}

namespace Trajectory

def ratio (p : ℝ) (φ : Profile n) (J : ConvexBody (Ambient n)) :=
  mix J (image p φ J) / vol (image p φ J)

def logB (p : ℝ) (φ : Profile n) (J : ConvexBody (Ambient n)) :=
  Real.log (invariantB p φ J) / (1-p)

variable (F : Trajectory p φ D K S)
include F

theorem ratio_ge (ha : Admissible p φ (K 0)) (ht : t ∈ D) :
    1 ≤ ratio p φ (K t) := by
  have I := image_spec F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)
  exact (one_le_div (F.image_pos ha ht)).mpr
    (remark_3_6 F.dim (F.full ht) F.weight F.pos (F.admissible ha ht) I).2.2.1

theorem eq_7_1 (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≠ 1) (ht : t ∈ interior D) {ε : ℝ} (hr : 1+ε ≤ ratio p φ (K t)) :
    ((n:ℝ)+1) * ε * deriv (fun s => logRoot p φ (profile (K s))) t ≤
      deriv (fun s => logB p φ (K s)) t := by
  rw [(F.logRoot_deriv ht).deriv]
  unfold logB
  rw [(F.logB_deriv ha hc hp ht).deriv]
  have H := mul_le_mul_of_nonneg_left (show ε ≤ ratio p φ (K t) - 1 by linarith)
    (mul_pos (by positivity : 0 < (n:ℝ)+1) (F.multiplier_pos (interior_subset ht))).le
  rw [mul_right_comm _ ε]
  unfold multiplier ratio at H
  unfold rateB multiplier
  convert H using 1
  ring

theorem integrate (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≠ 1) {s ε : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t)
    (hr : ∀ r ∈ Icc s t, 1+ε ≤ ratio p φ (K r)) :
    ((n:ℝ)+1)*ε * (logRoot p φ (profile (K t)) - logRoot p φ (profile (K s))) ≤
      logB p φ (K t) - logB p φ (K s) := by
  let c := ((n:ℝ)+1) * ε
  let b := fun u => logB p φ (K u)
  let a := fun u => logRoot p φ (profile (K u))
  have hi := F.interval.ordConnected.out hs ht
  have hb : ContinuousOn b (Icc s t) :=
    ((logB_continuous p F.dim F.weight F.pos).comp F.continuous (F.maps ha)).mono hi
  have hA : ContinuousOn a (Icc s t) := by
    refine (((logRoot_continuous p F.dim F.weight F.pos).comp F.continuous
      (F.maps ha)).mono hi).congr ?_
    intro r h
    simp only [Function.comp_apply,F.shifted_eq ha hc (hi h),a]
  have hd (u : ℝ) (hu : u ∈ interior (Icc s t)) :
      HasDerivAt (fun r => b r - c * a r) (deriv b u - c * deriv a u) u := by
    have hu' := interior_mono hi hu
    exact (F.logB_deriv ha hc hp hu').differentiableAt.hasDerivAt.sub
      ((F.logRoot_deriv hu').differentiableAt.hasDerivAt.const_mul c)
  have hm : MonotoneOn (fun r => b r - c * a r) (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t) (hb.sub (continuousOn_const.mul hA))
      (fun _ hu => (hd _ hu).differentiableAt.differentiableWithinAt)
    intro u hu
    change 0 ≤ deriv (fun r => b r - c * a r) u
    rw [(hd u hu).deriv]
    exact sub_nonneg.mpr (F.eq_7_1 ha hc hp (interior_mono hi hu) (hr _ (interior_subset hu)))
  have he := hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  change c * (a t - a s) ≤ b t - b s
  dsimp only at he
  linarith

theorem ratio_sequence (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≠ 1) (hl : Tendsto (fun s : D => logRoot p φ (profile (K s.val))) atTop atTop)
    {C : ℝ} (hu : ∀ s ∈ D, logB p φ (K s) ≤ C) :
    ∃ w : ℕ → D, Tendsto w atTop atTop ∧
      Tendsto (fun i => ratio p φ (K (w i).val)) atTop (𝓝 1) := by
  let : Nonempty D := ⟨⟨0,F.start⟩⟩
  have h (s : D) (ε : ℝ) (hε : 0 < ε) : ∃ t : D, s ≤ t ∧ ratio p φ (K t.val) < 1+ε := by
    by_contra! hbad
    have ht := ((hl.atTop_mul_const (by positivity : 0 < ((n:ℝ)+1)*ε))).eventually
      (eventually_gt_atTop (C - logB p φ (K s.val) +
        ((n:ℝ)+1)*ε * logRoot p φ (profile (K s.val))))
    obtain ⟨t,hst,hh⟩ := ((eventually_ge_atTop s).and ht).exists
    have he := F.integrate ha hc hp s.prop t.prop hst
      (fun r hr => hbad ⟨r,F.interval.ordConnected.out s.prop t.prop hr⟩ hr.1)
    linarith [hu t.val t.prop]
  choose v hx using fun i : ℕ => (hl.eventually (eventually_ge_atTop (i:ℝ))).exists
  have hv : Tendsto v atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (logRoot p φ (profile (K x.val))))] with i hi
    by_contra! hle
    have hh : logRoot p φ (profile (K (v i).val)) ≤ logRoot p φ (profile (K x.val)) :=
      logRoot_mono F.weight F.pos (slice_cont F.flow.conth (v i).prop) (F.flow.posh _ (v i).prop)
        (slice_cont F.flow.conth x.prop) (F.flow.posh _ x.prop) p
        (fun u => F.increasing u (v i).prop x.prop hle.le)
    exact hi.not_ge ((hx i).trans hh)
  choose w hw hq using fun i : ℕ => h (v i) (1/((i:ℝ)+1)) (by positivity)
  refine ⟨w,tendsto_atTop_mono hw hv,?_⟩
  have ht : Tendsto (fun i : ℕ => 1 + 1/((i:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => F.ratio_ge ha (w i).prop) (fun i => (hq i).le)

/-- Lemma 7.8 for p > −(n+1), in the physical time variable. -/
theorem lemma_7_8 (hp : -((n:ℝ)+1) < p) (hp₁ : p ≠ 1)
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) (ho : Outer K D) :
    ∃ w : ℕ → D, Tendsto w atTop atTop ∧
      Tendsto (fun i => ratio p φ (K (w i).val)) atTop (𝓝 1) := by
  obtain ⟨_,h⟩ := F.upper_logB hp ha hc
  exact F.ratio_sequence ha hc hp₁ (F.logRoot_tendsto hp ha hc ho) h

end Trajectory
end GaussFlow.Entropy
