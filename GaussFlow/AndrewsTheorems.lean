import GaussFlow.AndrewsGradient

/-! # The whole-family statements on p. 2135

The proofs in §§8.1 and 9 are in PlanarLimits. For p < 1 we use the
analytic gradient inequality to pass from the stationary subsequence
to convergence of the whole planar flow. -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Motion RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {p : ℝ} {g : Profile 1} {Z : Surface 1}

theorem theorem_A2_full (hp : -2 < p) (hp1 : p ≠ 1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : UnifiedFlow.Symmetric g)
    (hZ : InitialHypersurface Z) (hs : UnifiedFlow.Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      (∀ s ∈ D, UnifiedFlow.Symmetric (Motion.support X s)) ∧
      UnifiedFlow.Symmetric (Embedding.support L) ∧ C1Limit p g D X L c ∧
      FullLimit D X (Embedding.support L) :=
  Andrews.theorem_A2 hp hp1 hg hφ₀ he hZ hs (fun _ => Andrews.gradient p g Z)

theorem theorem_A3_full (hp : -2 < p) (hp' : p ≤ -1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere 1, (1 / (g u * Embedding.support Z u ^ (1-p))) • u.val ∂dω 1) = 0) :
    ∃ D X ν L c, Solution p g Z D X ν ∧ C1Limit p g D X L c ∧
      FullLimit D X (Embedding.support L) :=
  Andrews.theorem_A3 hp hp' hg hφ₀ hZ h₀ hm (Andrews.gradient p g Z)

end GaussFlow
