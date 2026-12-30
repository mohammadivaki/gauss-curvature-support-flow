import UnifiedFlow.ImageFlowBasic
import UnifiedFlow.Stationary

/-! # The local gradient inequality at the stationary limits of the planar flow -/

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

/-- At a stationary limit the coefficient c is the limit of the multiplier.
Both the exponent and the constant may depend on the stationary limit. -/
def Local (p : ℝ) (g : Profile 1) (z : ℝ → Spherical.Space 1) : Prop :=
  ∀ (x : Spherical.Space 1) (c : ℝ), Soliton 1 p g (Spherical.Space.S 1 x) c →
    Tendsto (Image.eta 1 g z) atTop (𝓝 c) →
    (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (z ∘ t) atTop (𝓝 x)) →
    ∃ θ M : ℝ, (1:ℝ)/2 ≤ θ ∧ θ < 1 ∧ 0 < M ∧ ∃ U ∈ 𝓝 x, ∀ t : ℝ, 0 < t → z t ∈ U →
      (c - Image.eta 1 g z t)^θ ≤ M * Real.sqrt (deriv (Image.eta 1 g z) t)

end GaussFlow.Andrews
