module

public import GaussFlow.ReductionChart
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Transfer of the gradient inequality from a finite-dimensional subspace -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace GaussFlow.Reduction

set_option maxHeartbeats 650000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem scalar {θ x y z r K D : ℝ} (hθ : θ ∈ Ico (1/2:ℝ) 1)
    (hK : 0 < K) (hD : 0 < D) (hr : 0 ≤ r)
    (hu : |x - z| ≤ 1) (hq : |x - y| ≤ K*r^2) (hl : |y - z|^θ ≤ D*r) :
    |x - z|^θ ≤ (K^θ + D + 1) * r := by
  have hp : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  rcases le_total r 1 with h|h
  · have hq' : |x - y|^θ ≤ K^θ * r := by
      refine (Real.rpow_le_rpow (abs_nonneg _) hq hp.le).trans ?_
      rw [Real.mul_rpow hK.le (sq_nonneg _),← Real.rpow_natCast_mul hr]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK.le _)
      have hd : (1:ℝ) ≤ (↑(2:ℕ):ℝ) * θ := by norm_num; linarith [hθ.1]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hr h zero_le_one hd
    calc
      _ ≤ (|x - y| + |y - z|)^θ := Real.rpow_le_rpow (abs_nonneg _)
        (abs_sub_le x y z) hp.le
      _ ≤ |x - y|^θ + |y - z|^θ :=
        Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp.le hθ.2.le
      _ ≤ _ := (add_le_add hq' hl).trans (by linarith)
  · have hv := Real.rpow_le_rpow (abs_nonneg _) hu hp.le
    rw [Real.one_rpow] at hv
    exact (hv.trans h).trans (le_mul_of_one_le_left hr (le_add_of_nonneg_left (by positivity)))

variable [CompleteSpace E] {x₀ : E} {A : E → E} {U : E → ℝ} {C : ℝ}

theorem lift_estimate {k : ℕ}
    (hfin : ∀ {V : EuclideanSpace ℝ (Fin k) → ℝ} {a : EuclideanSpace ℝ (Fin k)},
      AnalyticAt ℝ V a →
        ∃ R > (0:ℝ), ∃ D > (0:ℝ), ∃ θ ∈ Ico (1/2:ℝ) 1,
          ∀ p ∈ ball a R, |V p - V a|^θ ≤ D * ‖gradient V p‖)
    (P : E →L[ℝ] EuclideanSpace ℝ (Fin k))
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] E)
    (hA : AnalyticAt ℝ A x₀) (hU : AnalyticAt ℝ U x₀)
    (hinv : (fderiv ℝ A x₀).IsInvertible) (h₀ : A x₀ = B (P x₀)) (hC : 0 < C) :
    ∃ θ ∈ Ico (1/2:ℝ) 1, ∃ M > (0:ℝ), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
      ∀ r : ℝ, 0 ≤ r → ‖A x - B (P x)‖ ≤ r → ‖fderiv ℝ U x‖ ≤ C*r →
        |U x - U x₀|^θ ≤ M*r := by
  obtain ⟨V,hV,hv,K,hK,he⟩ := reduction P B hA hU hinv h₀ hC
  obtain ⟨R,hR,D,hD,θ,hθ,hl⟩ := hfin hV
  have hm : ∀ᶠ x in 𝓝 x₀, P x ∈ ball (P x₀) R :=
    P.continuous.continuousAt.eventually (ball_mem_nhds _ hR)
  refine ⟨θ,hθ,K^θ + D*K + 1,by positivity,_,he.and hm,?_⟩
  intro x hx r hr hrA hrU
  obtain ⟨⟨hu,hh⟩,hp⟩ := hx
  obtain ⟨hd,hq⟩ := hh r hr hrA hrU
  refine scalar hθ hK (mul_pos hD hK) hr hu hq ?_
  have hi := hl (P x) hp
  rw [hv,gradient,LinearIsometryEquiv.norm_map] at hi
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left hd hD.le)

end GaussFlow.Reduction
