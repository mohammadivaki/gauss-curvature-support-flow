module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Composition

/-! # Local estimates in the analytic reduction -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace GaussFlow.Reduction

set_option maxHeartbeats 650000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analytic_inverse [CompleteSpace E] {A : E → E} {x₀ : E}
    (hA : AnalyticAt ℝ A x₀) (hinv : (fderiv ℝ A x₀).IsInvertible) :
    ∃ G : E → E, AnalyticAt ℝ G (A x₀) ∧ G (A x₀) = x₀ ∧ ∀ᶠ x in 𝓝 x₀, G (A x) = x := by
  obtain ⟨L,hL⟩ := hinv
  have hs : HasStrictFDerivAt A (L : E →L[ℝ] E) x₀ := hL ▸ hA.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph A
  have he : (e : E → E) = A := hs.toOpenPartialHomeomorph_coe
  have hm : x₀ ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · rw [← he]
    exact e.analyticAt_symm' hm (by rw [he]; exact hA) (i := L) (by rw [he]; exact hs.hasFDerivAt.fderiv)
  · rw [← he]
    exact e.left_inv hm
  · filter_upwards [e.open_source.mem_nhds hm] with x hx
    rw [← he]
    exact e.left_inv hx

theorem local_bound [CompleteSpace F] {f : E → F} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ R > (0:ℝ), ∃ L > (0:ℝ),
      (∀ y ∈ ball x₀ R, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ L) ∧
      ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  let L := ‖fderiv ℝ f x₀‖ + 1
  have he : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ L := by
    have hl : ‖fderiv ℝ f x₀‖ < L := lt_add_one _
    filter_upwards [hf.eventually_analyticAt,hf.fderiv.continuousAt.norm.eventually
      (gt_mem_nhds hl)] with y hy hb using ⟨hy.differentiableAt,hb.le⟩
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨R,hR,L,by unfold L; positivity,fun y hy => hr hy,?_⟩
  intro x hx y hy
  exact (convex_ball x₀ R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hr hz).1) (fun z hz => (hr hz).2) hx hy

theorem energy_bound {U : E → ℝ} {x₀ : E} (hU : AnalyticAt ℝ U x₀) :
    ∃ R > (0:ℝ), ∃ L > (0:ℝ), ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R,
      DifferentiableAt ℝ U y ∧
      ‖fderiv ℝ U y‖ ≤ L * ‖y - x‖ + ‖fderiv ℝ U x‖ ∧
      |U y - U x| ≤ (L * ‖y - x‖ + ‖fderiv ℝ U x‖) * ‖y - x‖ := by
  obtain ⟨R,hR,L,hL,_,hl⟩ := local_bound hU.fderiv
  obtain ⟨S,hS,_,_,hd,_⟩ := local_bound hU
  refine ⟨min R S,lt_min hR hS,L,hL,?_⟩
  intro x hx y hy
  have hsub := (convex_ball x₀ (min R S)).segment_subset hx hy
  have hdiff (z) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ U z :=
    (hd _ (ball_subset_ball (min_le_right R S) (hsub hz))).1
  have hb (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ U z‖ ≤ L * ‖y - x‖ + ‖fderiv ℝ U x‖ := by
    have h := ball_subset_ball (min_le_left R S) (x := x₀)
    calc
      ‖fderiv ℝ U z‖ ≤ ‖fderiv ℝ U z - fderiv ℝ U x‖ + ‖fderiv ℝ U x‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add_left ((hl x (h hx) z (h (hsub hz))).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hL.le)) _
  refine ⟨hdiff _ (right_mem_segment ..),hb _ (right_mem_segment ..),?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hdiff hb
    (left_mem_segment ..) (right_mem_segment ..)

end GaussFlow.Reduction
