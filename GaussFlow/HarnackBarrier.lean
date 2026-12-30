import GaussFlow.HarnackDifferential
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# The maximum principle for the Harnack estimate

We minimize (s−a)Q on a closed time interval starting at a > 0,
and let a tend to zero. This avoids restrictions on the time
derivatives of the initial support function.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    {t a : ℝ}

include hf

theorem delayed (ha : a < t) (hD : Icc a t ⊆ interior D) (u : Directions n) :
    -(alpha n) ≤ (t-a) * Q P t u := by
  by_contra! h
  let G (q : ℝ × Directions n) := (q.1 - a) * Q P q.1 q.2
  have hc : ContinuousOn G (Icc a t ×ˢ univ) := by
    intro q hq
    have H := continuous_Q P hf (hD hq.1) q.2
    exact ((continuousAt_fst.sub continuousAt_const).mul H).continuousWithinAt
  obtain ⟨⟨s,w⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(t,u),right_mem_Icc.mpr ha.le,mem_univ _⟩ hc
  change s ∈ Icc a t at hs
  have hg : (s-a) * Q P s w < -(alpha n) :=
    lt_of_le_of_lt (hm (a:=(t,u)) ⟨right_mem_Icc.mpr ha.le,mem_univ _⟩) h
  have hn := alpha_nonneg n
  have hq : Q P s w < 0 :=
    neg_of_mul_neg_right (hg.trans_le (neg_nonpos.mpr hn)) (sub_nonneg.mpr hs.1)
  have hs' : a < s := by
    rcases hs.1.eq_or_lt with he|hl
    · rw [← he, sub_self, zero_mul] at hg
      exact False.elim (by linarith)
    exact hl
  obtain ⟨V,hV,hv⟩ := differential P hf (hD hs) w hq
    (fun v => le_of_mul_le_mul_left (hm (a:=(s,v)) ⟨hs,mem_univ _⟩) (sub_pos.mpr hs'))
  have hmin : IsLocalMinOn (fun r => (r-a) * Q P r w) (Iic s) s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs')]
      with r hr h₁
    exact hm (a:=(r,w)) ⟨⟨le_of_lt h₁,(show r ≤ s from hr).trans hs.2⟩,mem_univ _⟩
  have hd := ((hasDerivAt_id' s).sub_const a).mul hV
  have hz := hmin.hasDerivWithinAt_Iic_nonpos hd.hasDerivWithinAt
  change 1 * Q P s w + (s-a)*V ≤ 0 at hz
  linarith only [mul_le_mul_of_nonneg_left hz hn,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs.1),mul_lt_mul_of_neg_right hg hq]

theorem lower (ht : 0 < t) (hD : Ioc 0 t ⊆ interior D) (u : Directions n) :
    -(alpha n) ≤ t * Q P t u := by
  have htend : Tendsto (fun a : ℝ => (t-a) * Q P t u) (𝓝[>] (0:ℝ)) (𝓝 (t * Q P t u)) := by
    have h : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=t)).sub h).mul_const (Q P t u)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with a ha ha'
  exact delayed P hf ha' (fun s hs => hD ⟨lt_of_lt_of_le ha hs.1,hs.2⟩) u

end GaussFlow.Harnack

