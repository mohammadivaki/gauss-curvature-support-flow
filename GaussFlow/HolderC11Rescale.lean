/-
Adapted from M. N. Ivaki's formalization of Iterations of curvature images,
CurvatureImageIterations/PDE/GnomonicC11.lean.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/GnomonicC11.lean
-/
module

public import CurvatureImageIterations.PDE.GnomonicC11
import all CurvatureImageIterations.PDE.GnomonicC11

/-! # Hölder distortion in the comparison with the unit-determinant solution -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

theorem quad_upper_from_compare_unit_det (d : ℕ) {α : ℝ} (ha : 0 < α)
    {K_g δ_star η_star s_star C_q r_m r_h lam_h Lam_h C₃_h ρ E_star δ_s r_low : ℝ}
    (hKg : 0 ≤ K_g) (hδ_star : 0 < δ_star) (hs_star : 0 < s_star)
    (hCq_pos : 0 < C_q) (hr_m_pos : 0 < r_m) (hrh_pos : 0 < r_h)
    (hlam_pos : 0 < lam_h) (hlam_le1 : lam_h ≤ 1) (hLam_ge1 : 1 ≤ Lam_h) (hC3_nn : 0 ≤ C₃_h)
    (hρ_pos : 0 < ρ) (hρ_ball : ρ * (Real.sqrt lam_h)⁻¹ ≤ r_h / 4)
    (hρ_tay : C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ ≤ δ_star / 3)
    (hE_pos : 0 < E_star)
    (hE_2 : E_star ≤ δ_star * ρ ^ 2 / 6)
    (hE_3 : E_star ≤ (δ_star * ρ * Real.sqrt lam_h) ^ 2 / (144 * Lam_h))
    (hE_4 : E_star ≤ Lam_h * (r_h / 4) ^ 2 / 16)
    (hδs_pos : 0 < δ_s) (hr_low : 0 < r_low)
    (hδ4 : K_g * ((2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹)) ^ α ≤ η_star)
    (hIter : ∀ {v g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
      ConvexOn ℝ Set.univ v → ContDiff ℝ 1 v → v 0 = 0 → ∇ v 0 = 0 →
      TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          (fun y => (v y : EReal)) =
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).withDensity
          (fun y => ENNReal.ofReal (g y)) →
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |v z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ δ_star) →
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g z - 1| ≤ η_star * ‖z‖ ^ α) →
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (s_star / 2),
        v y ≤ C_q * ‖y‖ ^ 2)
    {u g h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {h₀ d₀ α₀ : ℝ}
    {T₀ : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    {D Ω₀ : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hu0 : u 0 = 0) (hu_nn : ∀ y, 0 ≤ u y)
    (hMA : TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
        (fun y => (u y : EReal)) =
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).withDensity
        (fun y => ENNReal.ofReal (g y)))
    (hg_mod : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g y - 1| ≤ K_g * ‖y‖ ^ α)
    (hT₀symm_norm : ‖(T₀.symm.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearMap‖ ≤ 2 * δ_s / r_m)
    (hT₀_norm : ‖(T₀.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearMap‖ ≤ 2 / r_low)
    (hd₀_eq : d₀ = |LinearMap.det (T₀.symm.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1)))|)
    (hd₀_pos : 0 < d₀) (hd₀_le : d₀ ≤ (δ_s / r_m) ^ (d + 1))
    (hα₀_eq : α₀ = d₀ ^ (-(2 : ℝ) / ((d + 1 : ℕ) : ℝ)))
    (hα₀_pos : 0 < α₀) (hα₀_pow : α₀ ^ (d + 1) = d₀⁻¹ ^ 2)
    (hΩ₀_sub : ∀ z ∈ Ω₀, T₀.symm z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (hD_open : IsOpen D) (hD_sub_Ω₀ : D ⊆ Ω₀) (hz₀D : T₀ 0 ∈ D)
    (hh_cd : ContDiffOn ℝ ∞ h D) (hh_det : ∀ z ∈ D, (fderiv ℝ (∇ h) z).det = 1)
    (hball_rh_D : Metric.closedBall (T₀ 0) r_h ⊆ D)
    (hHess_h : ∀ z ∈ Metric.ball (T₀ 0) r_h, ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
      lam_h * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ h) z v, v⟫ ∧ ⟪fderiv ℝ (∇ h) z v, v⟫ ≤ Lam_h * ‖v‖ ^ 2)
    (hC3_h : ∀ z ∈ Metric.ball (T₀ 0) (r_h / 2), ‖iteratedFDeriv ℝ 3 h z‖ ≤ C₃_h)
    (hw₀_h_close : ∀ z ∈ D, |α₀ * (u (T₀.symm z) - h₀) - h z| ≤ E_star)
    (hw₀_ge_z₀ : ∀ z, α₀ * (u (T₀.symm (T₀ 0)) - h₀) ≤ α₀ * (u (T₀.symm z) - h₀)) :
    ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
        ((s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h)),
      u y ≤ ((δ_s / r_m) ^ 2 * C_q * Lam_h * (2 / r_low) ^ 2) * ‖y‖ ^ 2 := by
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  let z₀ : Ed := T₀ 0
  let w₀ : Ed → ℝ := fun z => α₀ * (u (T₀.symm z) - h₀)
  have hLam_pos : 0 < Lam_h := lt_of_lt_of_le zero_lt_one hLam_ge1
  -- Bound `‖∇ h z₀‖ ≤ 4 * √(Lam_h * E_star)` using `h(w) - h(z₀) ≥ -2 E_star` and `D² h ≤ Lam_h I`.
  have hgrad_h_z₀ : ‖∇ h z₀‖ ≤ 4 * Real.sqrt (Lam_h * E_star) := by
    by_cases hg0 : ∇ h z₀ = 0
    · rw [hg0, norm_zero]; positivity
    · have hgn : 0 < ‖∇ h z₀‖ := norm_pos_iff.mpr hg0
      set t : ℝ := Real.sqrt (4 * E_star / Lam_h)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = 4 * E_star / Lam_h := Real.sq_sqrt (by positivity)
      have ht_lt : t < r_h := by
        have hsq : t ^ 2 < r_h ^ 2 := by rw [ht_sq, div_lt_iff₀ hLam_pos]; nlinarith
        nlinarith
      set w : Ed := (-(t / ‖∇ h z₀‖)) • ∇ h z₀
      have hw_norm : ‖w‖ = t := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), div_mul_cancel₀ _ hgn.ne']
      have hseg_rh : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • w ∈ Metric.ball z₀ r_h := fun s hs => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, hw_norm]
        exact (mul_le_of_le_one_left ht_pos.le hs.2).trans_lt ht_lt
      have hseg_D : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • w ∈ D := fun s hs =>
        hball_rh_D (Metric.ball_subset_closedBall (hseg_rh s hs))
      have hh_cd2 : ContDiffOn ℝ 2 h D := hh_cd.of_le (by simp)
      have hh_up : h (z₀ + w) ≤ h z₀ + ⟪∇ h z₀, w⟫ + (Lam_h / 2) * t ^ 2 := by
        let φ : ℝ → ℝ := fun τ' =>
          (Lam_h / 2) * τ' ^ 2 * t ^ 2 - (h (z₀ + τ' • w) - h z₀ - τ' * ⟪∇ h z₀, w⟫)
        have hφ_d1 : ∀ τ' ∈ Icc (0 : ℝ) 1, HasDerivAt φ
            (Lam_h * τ' * t ^ 2 - (⟪∇ h (z₀ + τ' • w), w⟫ - ⟪∇ h z₀, w⟫)) τ' := fun τ' hτ' => by
          have hline : HasDerivAt (fun s : ℝ => z₀ + s • w) w τ' := by
            simpa using ((hasDerivAt_id τ').smul_const w).const_add z₀
          have hh_at := ((hh_cd.contDiffAt (hD_open.mem_nhds (hseg_D τ' hτ'))).differentiableAt
            (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt τ' hline
          rw [toDual_apply_apply] at hh_at
          have h1 : HasDerivAt (fun s : ℝ => (Lam_h / 2) * s ^ 2 * t ^ 2) (Lam_h * τ' * t ^ 2) τ' :=
            (((hasDerivAt_pow 2 τ').const_mul (Lam_h / 2)).mul_const (t ^ 2)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun s : ℝ => s * ⟪∇ h z₀, w⟫) ⟪∇ h z₀, w⟫ τ' := by
            simpa using (hasDerivAt_id τ').mul_const ⟪∇ h z₀, w⟫
          exact h1.sub ((hh_at.sub_const (h z₀)).sub h2)
        have hφ_d1_nn : ∀ τ' ∈ Icc (0 : ℝ) 1,
            0 ≤ Lam_h * τ' * t ^ 2 - (⟪∇ h (z₀ + τ' • w), w⟫ - ⟪∇ h z₀, w⟫) := fun τ' hτ' => by
          let ψ : ℝ → ℝ := fun s => Lam_h * s * t ^ 2 - (⟪∇ h (z₀ + s • w), w⟫ - ⟪∇ h z₀, w⟫)
          have hψ_d : ∀ s ∈ Icc (0 : ℝ) τ', HasDerivAt ψ
              (Lam_h * t ^ 2 - ⟪fderiv ℝ (∇ h) (z₀ + s • w) w, w⟫) s := fun s hs => by
            have hsD := hseg_D s ⟨hs.1, hs.2.trans hτ'.2⟩
            have hline : HasDerivAt (fun r : ℝ => z₀ + r • w) w s := by
              simpa using ((hasDerivAt_id s).smul_const w).const_add z₀
            have hg_diff : DifferentiableAt ℝ (∇ h) (z₀ + s • w) :=
              ((toDual ℝ Ed).symm.contDiff.contDiffAt.comp (z₀ + s • w)
                ((hh_cd2.contDiffAt (hD_open.mem_nhds hsD)).fderiv_right
                  (m := 1) (by norm_num))).differentiableAt one_ne_zero
            have hinner_d : HasDerivAt (fun r : ℝ => ⟪∇ h (z₀ + r • w), w⟫)
                ⟪fderiv ℝ (∇ h) (z₀ + s • w) w, w⟫ s := by
              simpa using (hg_diff.hasFDerivAt.comp_hasDerivAt s hline).inner ℝ (hasDerivAt_const s w)
            have hlin_d : HasDerivAt (fun r : ℝ => Lam_h * r * t ^ 2) (Lam_h * t ^ 2) s := by
              simpa using ((hasDerivAt_id s).const_mul Lam_h).mul_const (t ^ 2)
            exact hlin_d.sub (hinner_d.sub_const _)
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ')
            (fun s hs => (hψ_d s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            fun s hs => by
              have hsI := interior_subset hs
              rw [(hψ_d s hsI).deriv]
              have := (hHess_h (z₀ + s • w) (hseg_rh s ⟨hsI.1, hsI.2.trans hτ'.2⟩) w).2
              rw [hw_norm] at this; linarith
          have h0τ := hmono (left_mem_Icc.mpr hτ'.1) (right_mem_Icc.mpr hτ'.1) hτ'.1
          simpa [ψ] using h0τ
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun τ' hτ' => (hφ_d1 τ' hτ').continuousAt.continuousWithinAt)
          (fun τ' hτ' => (hφ_d1 τ' (interior_subset hτ')).differentiableAt.differentiableWithinAt)
          fun τ' hτ' => by rw [(hφ_d1 τ' (interior_subset hτ')).deriv]; exact hφ_d1_nn τ' (interior_subset hτ')
        have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
        simp only [φ, zero_pow two_ne_zero, mul_zero, zero_mul, zero_smul, add_zero, sub_self,
          one_pow, mul_one, one_smul] at h01
        linarith
      have hzw_D : z₀ + w ∈ D := by simpa using hseg_D 1 (right_mem_Icc.mpr zero_le_one)
      have hh_diff_low : -2 * E_star ≤ h (z₀ + w) - h z₀ := by
        have h1 := (abs_le.mp (hw₀_h_close (z₀ + w) hzw_D)).2
        have h2 := (abs_le.mp (hw₀_h_close z₀ hz₀D)).1
        linarith [hw₀_ge_z₀ (z₀ + w)]
      have hinner_w : ⟪∇ h z₀, w⟫ = -(t * ‖∇ h z₀‖) := by
        dsimp only [w]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgn.ne']
      have hmul_le : t * ‖∇ h z₀‖ ≤ 4 * E_star := by
        rw [hinner_w, ht_sq] at hh_up
        have : (Lam_h / 2) * (4 * E_star / Lam_h) = 2 * E_star := by
          field_simp [hLam_pos.ne']; ring
        linarith
      have hsq_le : ‖∇ h z₀‖ ^ 2 ≤ (4 * Real.sqrt (Lam_h * E_star)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hmul_le 2
        rw [mul_pow, ht_sq] at h1
        have h2 : (4 * E_star) * ‖∇ h z₀‖ ^ 2 ≤ (4 * E_star) * (4 * Lam_h * E_star) := by
          have := mul_le_mul_of_nonneg_left h1 hLam_pos.le
          have hl : Lam_h * (4 * E_star / Lam_h * ‖∇ h z₀‖ ^ 2) = (4 * E_star) * ‖∇ h z₀‖ ^ 2 := by
            field_simp [hLam_pos.ne']
          have hr : Lam_h * (4 * E_star) ^ 2 = (4 * E_star) * (4 * Lam_h * E_star) := by ring
          linarith
        have h3 : ‖∇ h z₀‖ ^ 2 ≤ 4 * Lam_h * E_star := le_of_mul_le_mul_left h2 (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith [mul_pos hLam_pos hE_pos]
      have hnn_rhs : 0 ≤ 4 * Real.sqrt (Lam_h * E_star) := by positivity
      nlinarith [norm_nonneg (∇ h z₀), hnn_rhs]
  -- Build `M₀ = (D² h(z₀))⁻¹/²` via `exists_invSqrt_of_symm_posDef`.
  let A_h : Ed →L[ℝ] Ed := fderiv ℝ (∇ h) z₀
  have hAh_symm : ∀ a b : Ed, ⟪A_h a, b⟫ = ⟪a, A_h b⟫ := by
    have hcd2 : ContDiffAt ℝ 2 h z₀ := (hh_cd.of_le (by simp)).contDiffAt (hD_open.mem_nhds hz₀D)
    have hgrad1 : ContDiffAt ℝ 1 (∇ h) z₀ :=
      (toDual ℝ Ed).symm.contDiff.contDiffAt.comp z₀ (hcd2.fderiv_right (m := 1) (by norm_num))
    exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
      (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨M₀, _, hAM₀, hdetM₀, hM₀_norm, hM₀i_norm, _⟩ :=
    exists_invSqrt_of_symm_posDef hlam_pos (hlam_le1.trans hLam_ge1)
      hAh_symm (hHess_h z₀ (mem_ball_self hrh_pos)) (hh_det z₀ hz₀D)
  -- Define `v₁(z) = (w₀ (z₀ + ρ • M₀ z) - w₀ z₀) / ρ²` and verify Section 4 hypotheses!
  let v₁ : Ed → ℝ := fun z => (w₀ (z₀ + ρ • M₀ z) - w₀ z₀) / ρ ^ 2
  let T₁ : Ed ≃ᵃ[ℝ] Ed :=
    ((LinearEquiv.smulOfNeZero ℝ Ed ρ hρ_pos.ne').trans M₀.toLinearEquiv).toAffineEquiv.trans
      ((AffineEquiv.constVAdd ℝ Ed z₀).trans T₀.symm)
  have hT₁_apply : ∀ z : Ed, T₁ z = T₀.symm (z₀ + ρ • M₀ z) := fun z => by
    simp only [T₁, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply,
      LinearEquiv.smulOfNeZero_apply, ContinuousLinearEquiv.coe_toLinearEquiv, map_smul]
    rfl
  have hT₁_0 : T₁ 0 = 0 := by
    rw [hT₁_apply, map_zero, smul_zero, add_zero]; exact T₀.symm_apply_apply 0
  have hT₁_lin : ∀ z : Ed, T₁ z = (T₀.symm.linear : Ed →ₗ[ℝ] Ed) (ρ • M₀ z) := fun z => by
    have hsub := T₀.symm.toAffineMap.linear_apply_vsub (z₀ + ρ • M₀ z) z₀
    simp only [vsub_eq_sub, add_sub_cancel_left] at hsub
    change (T₀.symm.linear : Ed →ₗ[ℝ] Ed) (ρ • M₀ z) = T₀.symm (z₀ + ρ • M₀ z) - T₀.symm z₀ at hsub
    rw [hT₁_apply, hsub, show T₀.symm z₀ = 0 from T₀.symm_apply_apply 0, sub_zero]
  have hv₁_eq_u : ∀ z : Ed, v₁ z = (α₀ / ρ ^ 2) * u (T₁ z) := fun z => by
    dsimp only [v₁, w₀]
    rw [hT₁_apply, show T₀.symm z₀ = 0 from T₀.symm_apply_apply 0, hu0]
    ring
  have hv₁_conv : ConvexOn ℝ Set.univ v₁ := by
    have heq : v₁ = fun z => (α₀ / ρ ^ 2) * u (T₁ z) := funext hv₁_eq_u
    rw [heq]
    exact convexOn_const_mul (div_nonneg hα₀_pos.le (sq_nonneg ρ))
      (convexOn_comp_affineEquiv T₁ hu_conv)
  have hv₁_cd : ContDiff ℝ 1 v₁ := by
    have hT₁_cd : ContDiff ℝ 1 (T₁ : Ed → Ed) := by
      have : (T₁ : Ed → Ed) = fun z => (T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap
          (ρ • M₀ z) := funext hT₁_lin
      rw [this]
      exact (T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap.contDiff.comp
        (ContDiff.smul (f := fun _ : Ed => ρ) (g := fun z : Ed => M₀ z) contDiff_const
          M₀.toContinuousLinearMap.contDiff)
    have : v₁ = fun z => (α₀ / ρ ^ 2) * u (T₁ z) := funext hv₁_eq_u
    rw [this]; exact contDiff_const.mul (hu_cd.comp hT₁_cd)
  have hv₁_0 : v₁ 0 = 0 := by rw [hv₁_eq_u, hT₁_0, hu0, mul_zero]
  have hv₁_grad0 : ∇ v₁ 0 = 0 := by
    have hmin : IsLocalMin v₁ 0 := Filter.Eventually.of_forall fun z => by
      rw [hv₁_0, hv₁_eq_u]; exact mul_nonneg (by positivity) (hu_nn _)
    have hfd0 : fderiv ℝ v₁ 0 = 0 := hmin.fderiv_eq_zero
    simp [gradient, hfd0]
  have hT₁_abs_det : |LinearMap.det (T₁.linear : Ed →ₗ[ℝ] Ed)| = ρ ^ (d + 1) * d₀ := by
    have hlin : (T₁.linear : Ed →ₗ[ℝ] Ed) =
        (T₀.symm.linear : Ed →ₗ[ℝ] Ed).comp
          (M₀.toLinearEquiv.toLinearMap.comp (ρ • LinearMap.id)) := by
      refine LinearMap.ext fun z => ?_
      have hsub := T₁.toAffineMap.linear_apply_vsub z 0
      simp only [vsub_eq_sub, sub_zero] at hsub
      change (T₁.linear : Ed →ₗ[ℝ] Ed) z = T₁ z - T₁ 0 at hsub
      rw [hsub, hT₁_0, sub_zero, hT₁_lin z, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, map_smul, map_smul, map_smul]; rfl
    rw [hlin, LinearMap.det_comp, LinearMap.det_comp, hdetM₀, one_mul, LinearMap.det_smul,
      LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, abs_mul,
      abs_of_pos (pow_pos hρ_pos _), ← hd₀_eq, mul_comm]
  let g₁ : Ed → ℝ := fun z => g (T₁ z)
  have hMA_v₁ : TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => (v₁ z : EReal)) =
      (volume : Measure Ed).withDensity (fun z => ENNReal.ofReal (g₁ z)) := by
    ext s hs
    have hv₁_er : (fun z : Ed => (v₁ z : EReal)) =
        fun z => ((α₀ / ρ ^ 2 : ℝ) : EReal) * ((fun y => (u y : EReal)) ∘ T₁) z := funext fun z => by
      simp [hv₁_eq_u, EReal.coe_mul]
    rw [hv₁_er, TauCeti.mongeAmpereMeasure_mul_of_pos volume _ (by positivity), smul_apply,
      smul_eq_mul, TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ T₁ hs,
      finrank_euclideanSpace_fin, hT₁_abs_det, hMA]
    have hTs_meas : MeasurableSet (T₁ '' s) := by
      rw [show T₁ '' s = T₁.symm ⁻¹' s from T₁.toEquiv.image_eq_preimage_symm s]
      exact hs.preimage T₁.symm.continuous_of_finiteDimensional.measurable
    rw [withDensity_apply _ hTs_meas, withDensity_apply _ hs, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have hpow_fac : (α₀ / ρ ^ 2) ^ (d + 1) * (ρ ^ (d + 1) * d₀) = (ρ ^ (d + 1) * d₀)⁻¹ := by
      rw [div_pow, hα₀_pow, ← pow_mul, show 2 * (d + 1) = (d + 1) + (d + 1) by omega, pow_add]
      field_simp [hd₀_pos.ne', hρ_pos.ne']
    rw [hpow_fac]
    have hchange : ∫⁻ y in T₁ '' s, ENNReal.ofReal (g y) ∂volume =
        ENNReal.ofReal (ρ ^ (d + 1) * d₀) * ∫⁻ z in s, ENNReal.ofReal (g₁ z) ∂volume := by
      have hmeas_emb : MeasurableEmbedding (T₁ : Ed → Ed) :=
        (AffineEquiv.toContinuousAffineEquiv T₁).toHomeomorph.measurableEmbedding
      have hdet_inv : |LinearMap.det (T₁.symm.linear : Ed →ₗ[ℝ] Ed)| = (ρ ^ (d + 1) * d₀)⁻¹ := by
        rw [← hT₁_abs_det, ← abs_inv]
        congr 1
        have h1 : LinearMap.det (T₁.symm.linear : Ed →ₗ[ℝ] Ed) *
            LinearMap.det (T₁.linear : Ed →ₗ[ℝ] Ed) = 1 := by
          rw [← LinearMap.det_comp]
          have : (T₁.symm.linear : Ed →ₗ[ℝ] Ed).comp (T₁.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by
            ext x; simp
          rw [this, LinearMap.det_id]
        exact eq_inv_of_mul_eq_one_left h1
      have hmap_vol : Measure.map T₁ (ENNReal.ofReal (ρ ^ (d + 1) * d₀) • (volume : Measure Ed)) =
          (volume : Measure Ed) := by
        ext t ht
        rw [Measure.map_apply hmeas_emb.measurable ht, smul_apply, smul_eq_mul,
          show T₁ ⁻¹' t = T₁.symm '' t from (T₁.symm.toEquiv.image_eq_preimage_symm t).symm,
          Measure.addHaar_image_affineEquiv volume T₁.symm t, hdet_inv, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
      conv_lhs => rw [← hmap_vol]
      rw [← lintegral_indicator hTs_meas, hmeas_emb.lintegral_map, lintegral_smul_measure, smul_eq_mul]
      congr 1
      rw [← lintegral_indicator hs]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem (mem_image_of_mem T₁ hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (fun hm => hz ((T₁.injective.mem_set_image).mp hm)),
          Set.indicator_of_notMem hz]
    rw [hchange, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  -- Verify `|g₁ z - 1| ≤ η_star * ‖z‖ ^ α` on `ball 0 1`.
  have hg₁_mod : ∀ z ∈ Metric.ball (0 : Ed) 1, |g₁ z - 1| ≤ η_star * ‖z‖ ^ α := fun z hz => by
    have hT₁z_norm : ‖T₁ z‖ ≤ (2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹ * ‖z‖) := by
      rw [hT₁_lin z]
      have h1 := ((T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap.le_opNorm (ρ • M₀ z)).trans
        (mul_le_mul_of_nonneg_right hT₀symm_norm (norm_nonneg _))
      have h2 : ‖ρ • M₀ z‖ ≤ ρ * (Real.sqrt lam_h)⁻¹ * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((M₀.toContinuousLinearMap.le_opNorm z).trans
            (mul_le_mul_of_nonneg_right hM₀_norm (norm_nonneg z))) hρ_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hT₁z_in : T₁ z ∈ Metric.ball (0 : Ed) 1 := by
      have hzΩ : z₀ + ρ • M₀ z ∈ D := hball_rh_D (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hρ_pos.le]
        have h1 : ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ := by
          have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          calc ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ * ‖z‖ :=
                (M₀.toContinuousLinearMap.le_opNorm z).trans
                  (mul_le_mul_of_nonneg_right hM₀_norm (norm_nonneg z))
            _ ≤ (Real.sqrt lam_h)⁻¹ * 1 := mul_le_mul_of_nonneg_left hzn.le (by positivity)
            _ = (Real.sqrt lam_h)⁻¹ := mul_one _
        calc ρ * ‖M₀ z‖ ≤ ρ * (Real.sqrt lam_h)⁻¹ := mul_le_mul_of_nonneg_left h1 hρ_pos.le
          _ ≤ r_h / 4 := hρ_ball
          _ ≤ r_h := by linarith)
      rw [hT₁_apply]; exact hΩ₀_sub _ (hD_sub_Ω₀ hzΩ)
    rw [← mul_assoc] at hT₁z_norm
    calc |g₁ z - 1| ≤ K_g * ‖T₁ z‖ ^ α := hg_mod (T₁ z) hT₁z_in
      _ ≤ K_g * (((2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹)) * ‖z‖) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hT₁z_norm ha.le) hKg
      _ = K_g * ((2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹)) ^ α * ‖z‖ ^ α := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _), mul_assoc]
      _ ≤ η_star * ‖z‖ ^ α := mul_le_mul_of_nonneg_right hδ4 (by positivity)
  -- The third-order Taylor estimate for h controls the error on the closed unit ball.
  have hv₁_close : ∀ z ∈ Metric.closedBall (0 : Ed) 1,
      |v₁ z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ δ_star := by
    have hh_cd2_sub : ContDiffOn ℝ 2 h (Metric.ball z₀ (r_h / 2)) :=
      (hh_cd.of_le (by simp)).mono ((Metric.ball_subset_ball (half_le_self hrh_pos.le)).trans
        (Metric.ball_subset_closedBall.trans hball_rh_D))
    have hfd2_lip : LipschitzOnWith C₃_h.toNNReal (fderiv ℝ (fderiv ℝ h))
        (Metric.closedBall z₀ (r_h / 4)) := by
      refine (convex_closedBall z₀ (r_h / 4)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y hy => ?_) (fun y hy => ?_)
      · have hyD : y ∈ D := hball_rh_D (Metric.closedBall_subset_closedBall (by linarith) hy)
        exact ((hh_cd.contDiffAt (hD_open.mem_nhds hyD)).fderiv_right (m := 2) (by simp)
          |>.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      · have hyB : y ∈ Metric.ball z₀ (r_h / 2) := Metric.closedBall_subset_ball (by linarith) hy
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        have hnorm := (hC3_h y hyB).trans (Real.le_coe_toNNReal C₃_h)
        rw [← norm_iteratedFDeriv_fderiv (f := h), ← norm_iteratedFDeriv_fderiv (f := fderiv ℝ h),
          norm_iteratedFDeriv_one] at hnorm
        exact hnorm
    obtain ⟨hd1, hd2⟩ := hh_cd2_sub.hasFDerivWithinAt_fderiv_and_fderiv_fderiv isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : r_h / 4 < r_h / 2))
    intro z hz
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    set ξ : Ed := ρ • M₀ z
    have hξ_norm : ‖ξ‖ ≤ ρ * (Real.sqrt lam_h)⁻¹ := by
      dsimp only [ξ]; rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      have h1 : ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ := by
        calc ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ * ‖z‖ :=
              (M₀.toContinuousLinearMap.le_opNorm z).trans
                (mul_le_mul_of_nonneg_right hM₀_norm (norm_nonneg z))
          _ ≤ (Real.sqrt lam_h)⁻¹ * 1 := mul_le_mul_of_nonneg_left hzn (by positivity)
          _ = (Real.sqrt lam_h)⁻¹ := mul_one _
      exact mul_le_mul_of_nonneg_left h1 hρ_pos.le
    have hξ_mem : z₀ + ξ ∈ Metric.closedBall z₀ (r_h / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hξ_norm.trans hρ_ball
    have hξ_D : z₀ + ξ ∈ D := hball_rh_D (Metric.closedBall_subset_closedBall (by linarith) hξ_mem)
    have htay := hfd2_lip.holderOnWith.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt hd1 hd2
      (x := z₀) (w := ξ) ((convex_closedBall z₀ (r_h / 4)).segment_subset
        (mem_closedBall_self (by positivity)) hξ_mem)
    simp only [Real.norm_eq_abs, smul_eq_mul, NNReal.coe_one] at htay
    rw [Real.coe_toNNReal C₃_h hC3_nn, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] at htay
    have hfd1_eq : fderiv ℝ h z₀ ξ = ⟪∇ h z₀, ξ⟫ := by
      have hd := (hh_cd.contDiffAt (hD_open.mem_nhds hz₀D)).differentiableAt (by simp)
      rw [hd.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply]
    have hfd2_eq : fderiv ℝ (fderiv ℝ h) z₀ ξ ξ = ⟪A_h ξ, ξ⟫ := by
      dsimp only [A_h]; rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    rw [hfd1_eq, hfd2_eq] at htay
    have hquad_ξ : (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫ = (1 / 2 : ℝ) * ρ ^ 2 * ‖z‖ ^ 2 := by
      dsimp only [ξ]; rw [map_smul, real_inner_smul_left, real_inner_smul_right, hAM₀ z]; ring
    have hsplit : v₁ z - (1 / 2 : ℝ) * ‖z‖ ^ 2 =
        ((w₀ (z₀ + ξ) - h (z₀ + ξ)) + (h z₀ - w₀ z₀) + ⟪∇ h z₀, ξ⟫ +
          (h (z₀ + ξ) - h z₀ - ⟪∇ h z₀, ξ⟫ - (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫)) / ρ ^ 2 := by
      dsimp only [v₁]; rw [hquad_ξ]; field_simp [hρ_pos.ne']; ring
    rw [hsplit, abs_div, abs_of_pos (sq_pos_of_pos hρ_pos), div_le_iff₀ (sq_pos_of_pos hρ_pos)]
    have he1 : |w₀ (z₀ + ξ) - h (z₀ + ξ)| ≤ E_star := hw₀_h_close (z₀ + ξ) hξ_D
    have he2 : |h z₀ - w₀ z₀| ≤ E_star := by rw [abs_sub_comm]; exact hw₀_h_close z₀ hz₀D
    have he12 : 2 * E_star ≤ (δ_star / 3) * ρ ^ 2 := by linarith
    have he3 : |⟪∇ h z₀, ξ⟫| ≤ (δ_star / 3) * ρ ^ 2 := by
      have hsq : (4 * Real.sqrt (Lam_h * E_star)) ^ 2 ≤
          ((δ_star / 3) * ρ * Real.sqrt lam_h) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hE_3 (show (0 : ℝ) ≤ 16 * Lam_h by positivity)
        have hR : 16 * Lam_h * ((δ_star * ρ * Real.sqrt lam_h) ^ 2 / (144 * Lam_h)) =
            ((δ_star / 3) * ρ * Real.sqrt lam_h) ^ 2 := by field_simp [hLam_pos.ne']; ring
        linarith
      have hgrad_le : 4 * Real.sqrt (Lam_h * E_star) ≤ (δ_star / 3) * ρ * Real.sqrt lam_h := by
        have hnn1 : 0 ≤ 4 * Real.sqrt (Lam_h * E_star) := by positivity
        have hnn2 : 0 ≤ (δ_star / 3) * ρ * Real.sqrt lam_h := by positivity
        nlinarith
      calc |⟪∇ h z₀, ξ⟫| ≤ ‖∇ h z₀‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ ((δ_star / 3) * ρ * Real.sqrt lam_h) * (ρ * (Real.sqrt lam_h)⁻¹) :=
            mul_le_mul (hgrad_h_z₀.trans hgrad_le) hξ_norm (norm_nonneg _) (by positivity)
        _ = (δ_star / 3) * ρ ^ 2 := by field_simp [(Real.sqrt_pos.mpr hlam_pos).ne']
    have he4 : |h (z₀ + ξ) - h z₀ - ⟪∇ h z₀, ξ⟫ - (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫| ≤ (δ_star / 3) * ρ ^ 2 := by
      calc _ ≤ C₃_h * ‖ξ‖ ^ 3 := htay
        _ ≤ C₃_h * (ρ * (Real.sqrt lam_h)⁻¹) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 3) hC3_nn
        _ = (C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ) * ρ ^ 2 := by ring
        _ ≤ (δ_star / 3) * ρ ^ 2 := mul_le_mul_of_nonneg_right hρ_tay (sq_nonneg ρ)
    have ht1 := abs_add_le ((w₀ (z₀ + ξ) - h (z₀ + ξ)) + (h z₀ - w₀ z₀) + ⟪∇ h z₀, ξ⟫)
      (h (z₀ + ξ) - h z₀ - ⟪∇ h z₀, ξ⟫ - (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫)
    have ht2 := abs_add_le ((w₀ (z₀ + ξ) - h (z₀ + ξ)) + (h z₀ - w₀ z₀)) ⟪∇ h z₀, ξ⟫
    have ht3 := abs_add_le (w₀ (z₀ + ξ) - h (z₀ + ξ)) (h z₀ - w₀ z₀)
    linarith
  -- Invoke Section 4 on `v₁` and undo `T₁` to obtain `u y ≤ C_unif * ‖y‖²`!
  have hv₁_quad := hIter hv₁_conv hv₁_cd hv₁_0 hv₁_grad0 hMA_v₁ hv₁_close hg₁_mod
  intro y hy
  set z : Ed := ρ⁻¹ • M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)
  have hT₁z : T₁ z = y := by
    rw [hT₁_lin z]
    dsimp only [z]
    rw [map_smul, map_smul, map_smul, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    change (T₀.symm.linear : Ed →ₗ[ℝ] Ed) ((T₀.linear : Ed →ₗ[ℝ] Ed) y) = y
    exact T₀.linear.symm_apply_apply y
  have hz_norm : ‖z‖ ≤ ρ⁻¹ * Real.sqrt Lam_h * (2 / r_low) * ‖y‖ := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    have h1 : ‖M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)‖ ≤
        Real.sqrt Lam_h * ((2 / r_low) * ‖y‖) := by
      have ha : ‖M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)‖ ≤
          Real.sqrt Lam_h * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) y‖ :=
        (M₀.symm.toContinuousLinearMap.le_opNorm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)).trans
          (mul_le_mul_of_nonneg_right hM₀i_norm (norm_nonneg _))
      have hb : ‖(T₀.linear : Ed →ₗ[ℝ] Ed) y‖ ≤ (2 / r_low) * ‖y‖ :=
        ((T₀.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right hT₀_norm (norm_nonneg y))
      exact ha.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
    calc ρ⁻¹ * ‖M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)‖
        ≤ ρ⁻¹ * (Real.sqrt Lam_h * ((2 / r_low) * ‖y‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ_pos.le)
      _ = ρ⁻¹ * Real.sqrt Lam_h * (2 / r_low) * ‖y‖ := by ring
  have hz_ball : z ∈ Metric.closedBall (0 : Ed) (s_star / 2) := by
    rw [mem_closedBall_zero_iff]
    have hyn : ‖y‖ ≤ (s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h) := mem_closedBall_zero_iff.mp hy
    calc ‖z‖ ≤ ρ⁻¹ * Real.sqrt Lam_h * (2 / r_low) *
            ((s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h)) :=
          hz_norm.trans (mul_le_mul_of_nonneg_left hyn (by positivity))
      _ = s_star / 2 := by
          field_simp [hρ_pos.ne', hr_low.ne', (Real.sqrt_pos.mpr hLam_pos).ne']
  have hv₁_le : v₁ z ≤ C_q * ‖z‖ ^ 2 := hv₁_quad z hz_ball
  rw [hv₁_eq_u z, hT₁z] at hv₁_le
  have hα₀_inv_le : α₀⁻¹ ≤ (δ_s / r_m) ^ 2 := by
    have h1 : α₀⁻¹ = d₀ ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      rw [hα₀_eq, neg_div, Real.rpow_neg hd₀_pos.le, inv_inv]
    rw [h1]
    calc d₀ ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ))
        ≤ ((δ_s / r_m) ^ (d + 1)) ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow hd₀_pos.le hd₀_le (by positivity)
      _ = (δ_s / r_m) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_two]
  have hu_le : u y ≤ (ρ ^ 2 * α₀⁻¹) * (C_q * ‖z‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hv₁_le (show (0 : ℝ) ≤ ρ ^ 2 * α₀⁻¹ by positivity)
    have hL : (ρ ^ 2 * α₀⁻¹) * (α₀ / ρ ^ 2 * u y) = u y := by field_simp [hρ_pos.ne', hα₀_pos.ne']
    rwa [hL] at hm
  have hz_sq : ‖z‖ ^ 2 ≤ (ρ⁻¹) ^ 2 * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hLam_pos.le] at h1; exact h1
  calc u y ≤ (ρ ^ 2 * α₀⁻¹) * (C_q * ((ρ⁻¹) ^ 2 * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2)) :=
        hu_le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_sq hCq_pos.le) (by positivity))
    _ = α₀⁻¹ * (C_q * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2) := by field_simp [hρ_pos.ne']
    _ ≤ (δ_s / r_m) ^ 2 * (C_q * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hα₀_inv_le (by positivity)
    _ = ((δ_s / r_m) ^ 2 * C_q * Lam_h * (2 / r_low) ^ 2) * ‖y‖ ^ 2 := by ring

end GaussFlow.Holder
