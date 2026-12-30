module

public import UnifiedFlow.ImageSection

/-! # The constant in (8.2) and the stationary equation -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic

open UnifiedFlow UnifiedFlow.Image
namespace GaussFlow
open RadiiFlow.Entropy

variable {n : ℕ} {p a b c t : ℝ} {hn : 0 < n} {g : Profile n}
    {K J : ConvexBody (Ambient n)} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- The coefficient c refers to the body of volume ω in the display
following (8.2). Integrating the area measure against the support
function introduces the ambient dimension, here n+1. -/
theorem eq_8_2 (F : RadiiFlow.Orbit.Evolution hn p g z)
    (hp : p ≠ 1) (he : Centered p g (supp z 0))
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c₀ > (0:ℝ), ∃ c > (0:ℝ),
      Tendsto (fun s => moment (dω n) g p (normalized (Spherical.Space.S n (z s))))
        atTop (𝓝 (((n:ℝ)+1) * ball n / c)) ∧
      ∀ (w : ℕ → ℝ) (B : ℕ → ConvexBody (Ambient n))
      (K : ConvexBody (Ambient n)), (∀ i, 0 ≤ w i) → Tendsto w atTop atTop →
      (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u) →
      Tendsto B atTop (𝓝 K) → IsImage p g K K ∧ WeakCluster.Stationary p g c₀ K ∧
      vol (rescaled K) = ball n ∧
      WeakCluster.Stationary p g c (rescaled K) := by
  obtain ⟨c₀,hc₀,m,hm,hlim,hs⟩ := UnifiedFlow.Image.section_8_1 F hp he ha hh
  have hd : 0 < ((n:ℝ)+1) * ball n := mul_pos (by positivity) (ball_pos n)
  refine ⟨c₀,hc₀,_,div_pos hd hm,?_,hs⟩
  rw [div_div_eq_mul_div,mul_comm _ m,mul_div_cancel_right₀ _ hd.ne']
  exact hlim

end GaussFlow
