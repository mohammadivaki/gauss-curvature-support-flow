import GaussFlow.Annulus

/-! # The pinching estimate in §8.2, on the comparison interval -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

variable {x y : ℝ} 

def AtBall (x : ℝ) (H : ℕ → Profile n) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ u, |H i u - x| < ε

theorem pinched (hD : Lifetime D) (he : Escapes P)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (h : separated (exponent n) b x y) (hi : ∀ u, P.h 0 u ∈ Icc x y) :
    Icc 0 b ⊆ D ∧ (∀ t ∈ Icc 0 b, ∀ u, P.h t u ∈ Icc x (radius (exponent n) y 1 b)) ∧
      (∀ u, P.h (b/8) u ≤ radius (exponent n) y 1 (b/8)) ∧
      (∀ u, radius (exponent n) x 1 (b/4) ≤ P.h (b/4) u) := by
  obtain ⟨hb,hx,hx',hy,hu,_⟩ := h
  have hy' := hx.trans (hx'.trans hy)
  have hl : 0 < x^exponent n + b*exponent n*1 := hu.trans_le (add_le_add_left
    (Real.rpow_le_rpow_of_nonpos hx (hx'.trans hy).le negative.le) _)
  obtain ⟨hd,hb'⟩ := between P hD he hf hb hx hy' hi hu
  refine ⟨hd,?_,fun u => (hb' _ ⟨by linarith,by linarith⟩ u).2,
    fun u => (hb' _ ⟨by linarith,by linarith⟩ u).1⟩
  intro t ht u
  have hx₀ := (rising negative hx hl).monotoneOn ⟨le_rfl,hb.le⟩ ht ht.1
  rw [radius_zero hx] at hx₀
  exact ⟨hx₀.trans (hb' _ ht u).1, (hb' _ ht u).2.trans
    ((rising negative hy' hu).monotoneOn ht ⟨hb.le,le_rfl⟩ ht.2)⟩

theorem inside {H : ℕ → Profile n} (h : AtBall 1 H) (hx : x < 1) (hy : 1 < y) :
    ∀ᶠ i in atTop, ∀ u, H i u ∈ Icc x y := by
  filter_upwards [h (min (1-x) (y-1)) (lt_min (by linarith) (by linarith))] with i hi u
  have h₁ := (lt_min_iff.mp (hi u)).1
  have h₂ := (lt_min_iff.mp (hi u)).2
  exact ⟨by linarith [(abs_lt.mp h₁).1],by linarith [(abs_lt.mp h₂).2]⟩

theorem endpoint {Ds : ℕ → Set ℝ} (Q : (i : ℕ) → Polar.Family n (Ds i))
    (hD : ∀ i, Lifetime (Ds i)) (he : ∀ i, Escapes (Q i))
    (hf : ∀ i, ExpandsOn n (Critical.index n) (Critical.one n) (Ds i) (Q i).h (Q i).S)
    (h : separated (exponent n) b x y) (hi : AtBall 1 (fun i => (Q i).h 0)) :
    AtBall (radius (exponent n) 1 1 b) (fun i => (Q i).h b) := by
  obtain ⟨hb,_,_,hy,hu,_⟩ := h
  let q := exponent n
  have hp : 0 < (1:ℝ)^q + b*q*1 := hu.trans_le (add_le_add_left
    (Real.rpow_le_rpow_of_nonpos zero_lt_one hy.le negative.le) _)
  intro ε hε
  have hc := (continuous_radius zero_lt_one hp).tendsto
  have hw : ∀ᶠ z : ℝ in 𝓝 1, |radius q z 1 b - radius q 1 1 b| < ε := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hc ε hε)
  have hw₁ := hw.and (show ∀ᶠ z : ℝ in 𝓝 1, 0 < z from lt_mem_nhds zero_lt_one)
  have hw₂ := hw.and (show ∀ᶠ z : ℝ in 𝓝 1, z < y from gt_mem_nhds hy)
  obtain ⟨l,hl,h₁,hl'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 from self_mem_nhdsWithin).and
    (hw₁.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨r,hr,h₂,hr'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 1, 1 < z from self_mem_nhdsWithin).and
    (hw₂.filter_mono nhdsWithin_le_nhds)).exists
  have hr₀ := zero_lt_one.trans hr
  have hr₁ : 0 < r^q + b*q*1 := hu.trans_le (add_le_add_left
    (Real.rpow_le_rpow_of_nonpos hr₀ hr'.le negative.le) _)
  filter_upwards [inside hi hl hr] with i hii u
  have hh := (between (Q i) (hD i) (he i) (hf i) hb hl' hr₀ hii hr₁).2 b ⟨hb.le,le_rfl⟩ u
  rw [abs_lt]
  exact ⟨by linarith only [hh.1,(abs_lt.mp h₁).1],by linarith only [hh.2,(abs_lt.mp h₂).2]⟩

end GaussFlow.Window
