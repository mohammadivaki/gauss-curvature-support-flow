import GaussFlow.InnerOuter

/-! # A pair of expanding balls with a fixed separation in time -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

variable {q x : ℝ}

theorem continuous_radius (hx : 0 < x) (h : 0 < x^q + t*q*1) :
    ContinuousAt (fun y : ℝ => radius q y 1 t) x := by
  by_cases hq : q = 0
  · simp only [radius,hq,ite_true]
    exact continuousAt_const.mul continuousAt_id
  simp only [radius,ite_eq_right hq]
  exact ((continuousAt_id.rpow_const (Or.inl hx.ne')).add continuousAt_const).rpow_const
    (Or.inl h.ne')

def separated (q b x y : ℝ) : Prop :=
  0 < b ∧ 0 < x ∧ x < 1 ∧ 1 < y ∧
  0 < y^q + b*q*1 ∧ radius q y 1 (b/8) < radius q x 1 (b/4)

theorem choose_balls (hq : q < 0) : ∃ b x y : ℝ, separated q b x y := by
  let B := (-1/2 : ℝ)/q
  have hb : 0 < B := div_pos_of_neg_of_neg (by norm_num) hq
  have he : B*q = -1/2 := div_mul_cancel₀ _ hq.ne
  have hu : 0 < (1:ℝ)^q + B*q*1 := by rw [Real.one_rpow,he]; norm_num
  have hh := rising hq zero_lt_one hu
    (show B/8 ∈ Icc 0 B from ⟨by linarith,by linarith⟩)
    (show B/4 ∈ Icc 0 B from ⟨by linarith,by linarith⟩) (by linarith)
  have he₁ := continuous_radius zero_lt_one (period q hq hu (show B/8 ≤ B by linarith))
  have he₂ := continuous_radius zero_lt_one (period q hq hu (show B/4 ≤ B by linarith))
  have hr : ContinuousAt (fun z : ℝ => z^q + B*q*1) 1 :=
    (continuousAt_id.rpow_const (Or.inl one_ne_zero)).add continuousAt_const
  have H := (hr.eventually (lt_mem_nhds hu)).and
    (he₁.eventually (gt_mem_nhds hh))
  obtain ⟨y,hy,hy',hy''⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 1, 1 < z from self_mem_nhdsWithin).and
    (H.filter_mono nhdsWithin_le_nhds)).exists
  have H' := (show ∀ᶠ z : ℝ in 𝓝 1, 0 < z from lt_mem_nhds zero_lt_one).and
    (he₂.eventually (lt_mem_nhds hy''))
  obtain ⟨x,hx,hx',hx''⟩ := ((show ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 from self_mem_nhdsWithin).and
    (H'.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨B,x,y,hb,hx',hx,hy,hy',hx''⟩

end GaussFlow.Window
