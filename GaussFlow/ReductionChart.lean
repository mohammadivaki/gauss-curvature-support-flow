module

public import GaussFlow.ReductionLocal
public import Mathlib.Analysis.Analytic.Linear

/-! # The restriction of the energy to the inverse image of the linear subspace -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace GaussFlow.Reduction

set_option maxHeartbeats 650000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [CompleteSpace E] {x₀ : E} {A : E → E} {U : E → ℝ} {C : ℝ}

theorem reduction (P : E →L[ℝ] F) (B : F →L[ℝ] E)
    (hA : AnalyticAt ℝ A x₀) (hU : AnalyticAt ℝ U x₀)
    (hinv : (fderiv ℝ A x₀).IsInvertible) (h₀ : A x₀ = B (P x₀)) (hC : 0 < C) :
    ∃ V : F → ℝ, AnalyticAt ℝ V (P x₀) ∧ V (P x₀) = U x₀ ∧
      ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 x₀, |U x - U x₀| ≤ 1 ∧
        ∀ r : ℝ, 0 ≤ r → ‖A x - B (P x)‖ ≤ r → ‖fderiv ℝ U x‖ ≤ C*r →
          ‖fderiv ℝ V (P x)‖ ≤ K*r ∧ |U x - V (P x)| ≤ K*r^2 := by
  obtain ⟨G,hG,hg,hleft⟩ := analytic_inverse hA hinv
  let Y : F → E := G ∘ B
  have hY : AnalyticAt ℝ Y (P x₀) := hG.comp_of_eq (B.analyticAt _) h₀.symm
  have hy : Y (P x₀) = x₀ := by rw [show Y (P x₀) = G (B (P x₀)) from rfl,← h₀,hg]
  obtain ⟨R,hR,L,hL,_,hl⟩ := local_bound hG
  obtain ⟨S,hS,Q,hQ,hq,_⟩ := local_bound hY
  obtain ⟨T,hT,D,hD,hd⟩ := energy_bound hU
  let K := (D * L + C) * (Q + L)
  refine ⟨U ∘ Y,hU.comp_of_eq hY hy,congrArg U hy,K,by unfold K; positivity,?_⟩
  have h₁ : ∀ᶠ x in 𝓝 x₀, A x ∈ ball (A x₀) R :=
    hA.continuousAt.eventually (ball_mem_nhds _ hR)
  have h₂ : ∀ᶠ x in 𝓝 x₀, B (P x) ∈ ball (A x₀) R := by
    rw [h₀]
    exact (B.continuous.comp P.continuous).continuousAt.eventually (ball_mem_nhds _ hR)
  have h₃ : ∀ᶠ x in 𝓝 x₀, P x ∈ ball (P x₀) S :=
    P.continuous.continuousAt.eventually (ball_mem_nhds _ hS)
  have h₄ : ∀ᶠ x in 𝓝 x₀, Y (P x) ∈ ball x₀ T := by
    have hu := (hY.continuousAt.tendsto.comp P.continuous.continuousAt.tendsto)
    rw [hy] at hu
    exact hu.eventually (ball_mem_nhds _ hT)
  have h₅ : ∀ᶠ x in 𝓝 x₀, U x ∈ ball (U x₀) 1 :=
    hU.continuousAt.eventually (ball_mem_nhds _ one_pos)
  filter_upwards [hleft,h₁,h₂,h₃,h₄,h₅,ball_mem_nhds x₀ hT] with x hx hx₁ hx₂ hx₃ hx₄ hx₅ hx₆
  rw [mem_ball,Real.dist_eq] at hx₅
  refine ⟨hx₅.le,?_⟩
  intro r hr hrA hrU
  have hdist : ‖Y (P x) - x‖ ≤ L*r := by
    have h := hl _ hx₁ _ hx₂
    rw [hx,norm_sub_rev (B (P x))] at h
    exact h.trans (mul_le_mul_of_nonneg_left hrA hL.le)
  obtain ⟨hu₁,hu₂,hu₃⟩ := hd _ hx₆ _ hx₄
  have hrate : D * ‖Y (P x) - x‖ + ‖fderiv ℝ U x‖ ≤ (D * L + C) * r := by
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hdist hD.le) hrU
  obtain ⟨hdy,hdy'⟩ := hq _ hx₃
  constructor
  · rw [fderiv_comp _ hu₁ hdy]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ ((D*L+C)*r) * (Q+L) := mul_le_mul (hu₂.trans hrate)
        (hdy'.trans (le_add_of_nonneg_right hL.le)) (norm_nonneg _) (by positivity)
      _ = K*r := by unfold K; ring
  · rw [Function.comp_apply,abs_sub_comm]
    refine hu₃.trans ?_
    calc
      _ ≤ ((D*L+C)*r) * ((Q+L)*r) := mul_le_mul hrate
        (hdist.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ.le) hr))
          (norm_nonneg _) (by positivity)
      _ = K*r^2 := by unfold K; ring

end GaussFlow.Reduction
