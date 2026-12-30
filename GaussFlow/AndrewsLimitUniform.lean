import GaussFlow.AndrewsLimitLocal
import UnifiedFlow.ImageEntropyLimit

/-! # A common exponent and constant for the end of the orbit

We use sequential compactness, taking exponents tending to one and
constants tending to infinity. A violation for each pair would give
a sequence converging to a stationary solution at which the local
inequality fails.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow.Andrews

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {p c : ℝ} {g : Profile 1} {z : ℝ → Spherical.Space 1}
    (F : RadiiFlow.Orbit.Evolution one_pos p g z)
    (H : (RadiiFlow.Orbit.Model 1 one_pos).Bounds (z '' Ici 0))

open RadiiFlow.Entropy RadiiFlow.Orbit

private theorem eta_along {x : Spherical.Space 1} {s : ℕ → ℝ}
    (h : Tendsto (z ∘ s) atTop (𝓝 x)) :
    Tendsto (Image.eta 1 g z ∘ s) atTop
      (𝓝 (RadiiFlow.Orbit.volume (Model 1 one_pos) x / mass (dω 1) g)) := by
  have hc := continuousOn_univ.mp (volume_cont (Model 1 one_pos) univ)
  exact ((hc.tendsto x).comp h).div_const _

include F H

theorem eta_limit :
    ∃ c : ℝ, (∀ t, 0 < t → Image.eta 1 g z t ≤ c) ∧ Tendsto (Image.eta 1 g z) atTop (𝓝 c) := by
  let t (i : ℕ) := (i:ℝ)+1
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hp (i) : 0 < t i := by unfold t; positivity
  obtain ⟨x,_,_,l,ml,hx⟩ := UnifiedFlow.subsequence F H ht (fun i => (hp i).le)
  exact ⟨_,Image.cofinal ((Image.eta_mono F).mono Ioi_subset_Ici_self)
    (fun i => hp (l i)) (ht.comp ml.tendsto_atTop) (eta_along (s:=t ∘ l) hx)⟩

theorem uniform (h : Local p g z) :
    ∃ c θ M : ℝ, (∀ t, 0 < t → Image.eta 1 g z t ≤ c) ∧
      Tendsto (Image.eta 1 g z) atTop (𝓝 c) ∧ (1:ℝ)/2 ≤ θ ∧ θ < 1 ∧ 0 < M ∧
      ∀ᶠ t : ℝ in atTop, (c - Image.eta 1 g z t)^θ ≤ M * Real.sqrt (deriv (Image.eta 1 g z) t) := by
  obtain ⟨c,hc,ht⟩ := eta_limit F H
  let θ (i : ℕ) := 1 - (1/((i:ℝ)+1))/2
  have hl (i) : (1:ℝ)/2 ≤ θ i := by
    have hu : 1/((i:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    unfold θ
    linarith
  have hu (i) : θ i < 1 := by unfold θ; exact sub_lt_self _ (by positivity)
  have he : Tendsto θ atTop (𝓝 1) := by
    simpa only [zero_div,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2)
  by_contra hn
  have hp (i : ℕ) : ∃ t ≥ (i:ℝ)+1, ¬ ((c - Image.eta 1 g z t) ^ θ i ≤
      ((i:ℝ)+1) * Real.sqrt (deriv (Image.eta 1 g z) t)) := by
    apply frequently_atTop.mp _ ((i:ℝ)+1)
    exact not_eventually.mp (fun h => hn ⟨c,θ i,_,hc,ht,hl i,hu i,by positivity,h⟩)
  choose t hge hbad using hp
  have hp' (i) : 0 < t i := (by positivity : 0 < (i:ℝ)+1).trans_le (hge i)
  have htt : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hge i)) tendsto_natCast_atTop_atTop
  obtain ⟨x,_,hs,l,ml,hx⟩ := UnifiedFlow.subsequence F H htt (fun i => (hp' i).le)
  have htl := htt.comp ml.tendsto_atTop
  have heq := tendsto_nhds_unique (eta_along (g:=g) (s:=t ∘ l) hx) (ht.comp htl)
  rw [heq] at hs
  obtain ⟨α,M,hα,hα',_,U,hU,hlocal⟩ := h x c hs ht ⟨t ∘ l,htl,hx⟩
  have hM : Tendsto (fun j => (l j:ℝ)+1) atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp ml.tendsto_atTop)
  obtain ⟨i,⟨⟨hi,hMi⟩,hxi⟩,hi'⟩ := ((((he.comp ml.tendsto_atTop).eventually (lt_mem_nhds hα')).and
    (hM.eventually (eventually_ge_atTop M))).and (hx.eventually hU) |>.and
    ((ht.comp htl).eventually (lt_mem_nhds (sub_lt_self c one_pos)))).exists
  have hle : c - Image.eta 1 g z (t (l i)) ≤ 1 := by
    change c - 1 < Image.eta 1 g z (t (l i)) at hi'
    linarith
  exact hbad (l i) ((Real.rpow_le_rpow_of_exponent_ge'
    (sub_nonneg.mpr (hc _ (hp' _))) hle (by linarith : 0 ≤ α) (le_of_lt hi)).trans
      ((hlocal _ (hp' _) hxi).trans (mul_le_mul_of_nonneg_right hMi (Real.sqrt_nonneg _))))

end GaussFlow.Andrews
