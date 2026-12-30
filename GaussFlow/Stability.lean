import GaussFlow.WindowFinal
import GaussFlow.SpectralDecay
import GaussFlow.Interpolation

/-! # A uniform estimate in a neighbourhood of the unit ball -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

open CurvatureImageIterations (linearImage unitBall supportOnSphere_unitBall
  supportOnSphere_eq_innerSupportFun)
open RadiiFlow.Parabolic

variable {hn : 0 < n} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    (F : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (U : Unscale n (Critical.index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u)


open Dissipation

variable (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (he : Escapes P) {x y : ℝ} (hb : separated (exponent n) b x y)



include F U H hf he hb

theorem stability :
    ∃ η M d : ℝ, 0 < η ∧ η ≤ 1/2 ∧ x ≤ 1-η ∧ 1+η ≤ y ∧
    0 < M ∧ 0 < d ∧ ∀ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 →
      ∀ α β : ℝ, 0 < α → α + d ≤ β →
      (∀ w ∈ Icc α β, ∀ u, |height T C w u - 1| ≤ η) →
      1 - E C β ≤ M * deriv (E C) β := by
  obtain ⟨M,δ,hM,hδ,_,hgap⟩ := decay hn
  obtain ⟨B,_,hB⟩ := higher P F U H hf he hb 3
  obtain ⟨ε,hε,hi⟩ := Interpolation.near n hδ B
  obtain ⟨s₀,hs⟩ := eventually_atTop.1
    ((tendsto_one F).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  let η := min (min ε (1/2)) (min (1-x) (y-1))
  have hy : 0 < η := lt_min (lt_min hε (by norm_num))
    (lt_min (sub_pos.mpr hb.2.2.1) (sub_pos.mpr hb.2.2.2.1))
  have hε' : η ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have hy' : η ≤ 1/2 := (min_le_left ..).trans (min_le_right ..)
  have hx : η ≤ 1-x := (min_le_right ..).trans (min_le_left ..)
  have hyy : η ≤ y-1 := (min_le_right ..).trans (min_le_right ..)
  let d := max s₀ (delay C b y)
  have hd : 0 < d := (delay_pos F hb).trans_le (le_max_right ..)
  refine ⟨η,M,d,hy,hy',by linarith,by linarith,hM,hd,?_⟩
  intro T hT α β ha hab h
  have ha' : α ≤ β := by linarith
  have hβ : 0 < β := ha.trans_le ha'
  refine hgap F T hT β hβ (hs β (by linarith [show s₀ ≤ d from le_max_left ..])).le ?_
  have hend (u) := h β ⟨ha',le_rfl⟩ u
  apply hi _ (smooth_frame F T hβ.le) _ (fun u => (hend u).trans hε')
  apply hB T hT α β ha (by linarith [show delay C b y ≤ d from le_max_right ..])
  · intro w hw u
    obtain ⟨hl,hu⟩ := abs_le.mp (h w hw u)
    exact ⟨by linarith,by linarith⟩
  exact fun u => by linarith [(abs_le.mp (hend u)).1]

include hT in
theorem all_orders
    (hs : ∀ᶠ t : ℝ in atTop, ∀ u, height T C t u ∈ Icc x y ∧ 1/2 ≤ height T C t u)
    (j : ℕ) :
    ∃ B ≥ 0, ∀ᶠ t : ℝ in atTop, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (linearImage T.toLinearMap (C t)).innerSupportFun u.val‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := higher P F U H hf he hb j
  obtain ⟨α,hα⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and hs)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (α + delay C b y)] with β hβ
  exact h T hT α β (hα _ le_rfl).1 hβ (fun w hw u => ((hα w hw.1).2 u).1)
    (fun u => ((hα β (by linarith [delay_pos F hb])).2 u).2)

end GaussFlow.Window
