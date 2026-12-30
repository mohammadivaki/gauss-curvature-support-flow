module

public import GaussFlow.ReductionPower
public import GaussFlow.AnalyticFinite

/-!
# The gradient estimate by analytic reduction

Near the given point the inverse of A maps the range of B onto an
analytic family. The finite-dimensional gradient inequality applies
to the restriction of U to this family. The error in U is quadratic
in the residual.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace GaussFlow.Reduction

set_option maxHeartbeats 650000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace E] {x₀ : E} {A : E → E} {U : E → ℝ} {C : ℝ}

theorem gradient_finite {k : ℕ} (P : E →L[ℝ] EuclideanSpace ℝ (Fin k))
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] E)
    (hA : AnalyticAt ℝ A x₀) (hU : AnalyticAt ℝ U x₀)
    (hinv : (fderiv ℝ A x₀).IsInvertible) (h₀ : A x₀ = B (P x₀)) (hC : 0 < C) :
    ∃ θ ∈ Ico (1/2:ℝ) 1, ∃ M > (0:ℝ), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
      ∀ r : ℝ, 0 ≤ r → ‖A x - B (P x)‖ ≤ r → ‖fderiv ℝ U x‖ ≤ C*r →
        |U x - U x₀|^θ ≤ M*r :=
  lift_estimate PaperLib.PDE.analyticAt_exists_lojasiewicz_gradient_euc P B hA hU hinv h₀ hC

/-- Two parameters suffice in the planar case. -/
theorem gradient (P : E →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)
    (hA : AnalyticAt ℝ A x₀) (hU : AnalyticAt ℝ U x₀)
    (hinv : (fderiv ℝ A x₀).IsInvertible) (h₀ : A x₀ = B (P x₀)) (hC : 0 < C) :
    ∃ θ ∈ Ico (1/2:ℝ) 1, ∃ M > (0:ℝ), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
      ∀ r : ℝ, 0 ≤ r → ‖A x - B (P x)‖ ≤ r → ‖fderiv ℝ U x‖ ≤ C*r →
        |U x - U x₀|^θ ≤ M*r :=
  gradient_finite P B hA hU hinv h₀ hC

end GaussFlow.Reduction
