import GaussFlow.AndrewsLimitLocal

/-! # The finite length estimate for a scalar test

If the multiplier increases to c, composing the deficit with the power
1 − θ bounds the variation on every later interval. If the multiplier
already equals c, it is constant thereafter.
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

variable {f g : ℝ → ℝ} {M N c θ : ℝ}

private theorem decreasing (hg : ∀ᶠ t : ℝ in atTop, ∃ d : ℝ, HasDerivAt g d t ∧ d ≤ 0) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, g b ≤ g a := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 hg
  have hc : ContinuousOn g (Ici t) := fun s hs =>
    (ht s hs).choose_spec.1.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ g (interior (Ici t)) := fun s hs =>
    (ht s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
  have hn : ∀ s ∈ interior (Ici t), deriv g s ≤ 0 := by
    intro s hs
    obtain ⟨d,hder,hneg⟩ := ht s (interior_subset hs)
    rwa [hder.deriv]
  have hm := antitoneOn_of_deriv_nonpos (convex_Ici _) hc hd hn
  filter_upwards [eventually_ge_atTop t] with a ha b hb
  exact hm ha (ha.trans hb) hb

private theorem gradient_bound {x u v : ℝ} (hx : 0 < x) (hθ : θ < 1)
    (hN : 0 < N) (hu : 0 ≤ u) (hv : v ≤ N * Real.sqrt u)
    (hgap : x^θ ≤ M * Real.sqrt u) :
    v + N*M/(1-θ) * (-u * (1-θ) * x^(1-θ-1)) ≤ 0 := by
  have hp := Real.rpow_pos_of_pos hx θ
  have hq := sub_pos.mpr hθ
  have h : v * x^θ ≤ N*M*u := by
    calc
      _ ≤ N * Real.sqrt u * (M * Real.sqrt u) :=
        mul_le_mul hv hgap hp.le (by positivity)
      _ = N * M * u := by rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hu]
  rw [show 1-θ-1 = -θ by ring,Real.rpow_neg hx.le]
  field_simp
  linarith only [h]

theorem length (hθ : θ < 1) (hM : 0 < M) (hN : 0 < N)
    (hf : ∀ t, 0 < t → DifferentiableAt ℝ f t)
    (hg : ∀ t, 0 < t → DifferentiableAt ℝ g t)
    (hmono : MonotoneOn f (Ici 0)) (hc : ∀ t, 0 < t → f t ≤ c)
    (hlim : Tendsto f atTop (𝓝 c))
    (hgap : ∀ᶠ t : ℝ in atTop, (c - f t)^θ ≤ M * Real.sqrt (deriv f t))
    (hv : ∀ t, 0 < t → 0 ≤ deriv f t ∧ deriv g t ≤ N * Real.sqrt (deriv f t)) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, g b - g a ≤ B a := by
  by_cases he : ∃ t, 0 < t ∧ f t = c
  · obtain ⟨t,ht,he⟩ := he
    have H : ∀ᶠ s in atTop, ∃ d : ℝ, HasDerivAt g d s ∧ d ≤ 0 := by
      filter_upwards [eventually_gt_atTop t] with s hs
      have hh := ht.trans hs
      have hce : f =ᶠ[𝓝 s] fun _ => c := by
        filter_upwards [lt_mem_nhds hs] with r hr
        exact (hc r (ht.trans hr)).antisymm (he.ge.trans (hmono ht.le (ht.trans hr).le hr.le))
      refine ⟨_,(hg s hh).hasDerivAt,?_⟩
      have hzero := ((hasDerivAt_const s c).congr_of_eventuallyEq hce).deriv
      simpa only [hzero,Real.sqrt_zero,mul_zero] using (hv s hh).2
    exact ⟨fun _ => 0,tendsto_const_nhds,(decreasing H).mono fun _ ha b hb => sub_nonpos.mpr (ha b hb)⟩
  have hp (s) (hs : 0 < s) : 0 < c - f s :=
    sub_pos.mpr ((hc s hs).lt_of_ne (fun h => he ⟨s,hs,h⟩))
  let B (t : ℝ) := N*M/(1-θ) * (c-f t)^(1-θ)
  have he : Tendsto (fun t => c - f t) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x:=c)).sub hlim
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero] using (he.rpow_const_nhds_zero (sub_pos.mpr hθ)).const_mul (N*M/(1-θ))
  have hd : ∀ᶠ t : ℝ in atTop, ∃ d : ℝ, HasDerivAt (fun t => g t + B t) d t ∧ d ≤ 0 := by
    filter_upwards [hgap,eventually_gt_atTop 0] with t ht ht'
    have h := ((hf t ht').hasDerivAt.const_sub c).rpow_const (p:=1-θ) (Or.inl (hp t ht').ne')
    refine ⟨_,(hg t ht').hasDerivAt.add (h.const_mul (N*M/(1-θ))),?_⟩
    exact gradient_bound (hp _ ht') hθ hN (hv t ht').1 (hv t ht').2 ht
  refine ⟨B,hB,?_⟩
  filter_upwards [decreasing hd,eventually_gt_atTop 0] with a ha hpa b hb
  have hpos : 0 ≤ B b := mul_nonneg
    (div_nonneg (mul_pos hN hM).le (sub_pos.mpr hθ).le)
    (Real.rpow_nonneg (hp b (hpa.trans_le hb)).le _)
  linarith only [ha b hb,hpos]

end GaussFlow.Andrews
