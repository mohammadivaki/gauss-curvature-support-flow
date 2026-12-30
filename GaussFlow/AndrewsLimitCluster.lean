import GaussFlow.AndrewsLimitUniform
import GaussFlow.AndrewsLimitTest
import GaussFlow.AndrewsLimitLength

/-! # Uniqueness of the limit along a fixed orbit

A continuous test determines a scalar quantity of finite variation.
For any two limits we test against the difference of the two support
functions. The integral of its square must vanish.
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

variable {b : ℝ} (hp : p < 1)
    (hb : ∀ t, 0 ≤ t → ∀ u, supp z t u ≤ b) (h : Local p g z)

private theorem separate {x y : Spherical.Space 1}
    (h : ∀ w : ContinuousMap (Directions 1) ℝ, tested w x ≤ tested w y) : x = y := by
  let f := Spherical.Space.S 1 x
  let k := Spherical.Space.S 1 y
  let w := f - k
  have he : f = k := by
    refine ContinuousMap.ext fun u => ?_
    by_contra hn
    have hc : Continuous (fun v => w v * f v - w v * k v) :=
      (w.continuous.mul f.continuous).fun_sub (w.continuous.mul k.continuous)
    have hsq (v) : w v * f v - w v * k v = (f v - k v)^2 := by rw [← mul_sub,sq]; rfl
    have hi := integral_pos_of_integrable_nonneg_ne_zero (μ:=dω 1) hc (integrable_cont _ hc)
      (fun v => (hsq v).symm ▸ sq_nonneg _) ((hsq u).trans_ne (sq_pos_of_ne_zero
        (sub_ne_zero.mpr hn)).ne')
    rw [integral_sub (integrable_cont _ (w.continuous.fun_mul f.continuous))
        (integrable_cont _ (w.continuous.fun_mul k.continuous))] at hi
    exact (sub_pos.mp hi).not_ge (h w)
  exact (Orbit.Model 1 one_pos).injective he

include F H hp hb h

theorem limit_unique {x y : Spherical.Space 1} {s w : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hw : Tendsto w atTop atTop)
    (hx : Tendsto (z ∘ s) atTop (𝓝 x)) (hy : Tendsto (z ∘ w) atTop (𝓝 y)) :
    x = y := by
  obtain ⟨c,θ,M,hc,hlim,_,hθ,hM,hgap⟩ := uniform F H h
  have he (i : ℕ) : ∃ j ≥ i, w i < s j :=
    ((eventually_ge_atTop i).and (hs.eventually (eventually_gt_atTop (w i)))).exists
  choose l hl hlt using he
  have ht : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  apply separate
  intro v
  obtain ⟨N,hN,hv⟩ := test_bound F v hp hb
  obtain ⟨B,hB,hinc⟩ := length hθ hM hN (fun _ ht => Image.eta_diff F ht)
    (fun _ ht => (derivative_test F v ht).differentiableAt) (Image.eta_mono F) hc hlim hgap hv
  have h₁ := ((tested_continuous v).tendsto x).comp (hx.comp ht)
  have h₂ := ((tested_continuous v).tendsto y).comp hy
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto (h₁.sub h₂) (hB.comp hw)
    ((hw.eventually hinc).mono fun i hi => hi (s (l i)) (hlt i).le))

theorem convergence : ∃ x ∈ closure (z '' Ici 0), Tendsto z atTop (𝓝 x) := by
  obtain ⟨x,hx,_,l,ml,hl⟩ := UnifiedFlow.subsequence F H
    (t:=fun i => (i:ℝ)) tendsto_natCast_atTop_atTop Nat.cast_nonneg
  have hs : Tendsto (fun i => (l i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ml.tendsto_atTop
  refine ⟨x,hx,?_⟩
  apply tendsto_of_subseq_tendsto
  intro t ht
  have ht' : Tendsto (fun i => max 0 (t i)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) ht
  obtain ⟨y,_,_,k,mk,hk⟩ := UnifiedFlow.subsequence F H ht' (fun i => le_max_left 0 (t i))
  have he := limit_unique F H hp hb h hs (ht'.comp mk.tendsto_atTop) hl hk
  rw [he]
  refine ⟨k,hk.congr' ?_⟩
  filter_upwards [(ht.comp mk.tendsto_atTop).eventually (eventually_ge_atTop 0)] with i hi
  exact congrArg z (max_eq_right hi)

end GaussFlow.Andrews
