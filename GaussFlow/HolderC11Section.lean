/-
Adapted from M. N. Ivaki's formalization of Iterations of curvature images,
CurvatureImageIterations/PDE/GnomonicC11.lean.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/GnomonicC11.lean
-/
module

public import GaussFlow.HolderC11Iteration
public import GaussFlow.HolderC11Rescale
import all CurvatureImageIterations.PDE.GnomonicC11

/-! # The quadratic estimate on a small section -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

private theorem choose_section_scale {α η E : ℝ} (ha : 0 < α) (hη : 0 < η) (hE : 0 < E)
    (K C r l ρ : ℝ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ K * δ ^ α ≤ 1 / 2 ∧
      2 * C * (K * δ ^ α) ≤ E / 2 ∧ K * ((2 * δ / r) * (ρ * (Real.sqrt l)⁻¹)) ^ α ≤ η := by
  have ht : Tendsto (fun δ : ℝ => K * δ ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => K * δ ^ α) :=
      continuous_const.mul (Real.continuous_rpow_const ha.le)
    simpa [Real.zero_rpow ha.ne'] using
      ((hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  have hc : Tendsto (fun δ : ℝ => 2 * C * (K * δ ^ α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (2 * C)
  have hu : Tendsto (fun δ : ℝ => K * ((2 * δ / r) * (ρ * (Real.sqrt l)⁻¹)) ^ α)
      (𝓝[>] 0) (𝓝 0) := by
    have hf : Continuous (fun δ : ℝ => (2 * δ / r) * (ρ * (Real.sqrt l)⁻¹)) :=
      ((continuous_const.mul continuous_id).div_const r).mul continuous_const
    have hg : Continuous (fun δ : ℝ => K * ((2 * δ / r) * (ρ * (Real.sqrt l)⁻¹)) ^ α) :=
      continuous_const.mul ((Real.continuous_rpow_const ha.le).comp hf)
    simpa [Real.zero_rpow ha.ne'] using
      ((hg.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 / 2 ∧ K * δ ^ α ≤ 1 / 2 ∧
      2 * C * (K * δ ^ α) ≤ E / 2 ∧ K * ((2 * δ / r) * (ρ * (Real.sqrt l)⁻¹)) ^ α ≤ η := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hc.eventually (gt_mem_nhds (half_pos hE)), hu.eventually (gt_mem_nhds hη)]
        with δ h₀ h₁ h₂ h₃ h₄
    exact ⟨h₀,le_of_lt h₁,le_of_lt h₂,le_of_lt h₃,le_of_lt h₄⟩
  exact h.exists

theorem exists_quad_upper_of_small_section (d : ℕ) {α : ℝ} (ha : 0 < α) {K_g : ℝ} (hKg : 0 ≤ K_g) :
    ∃ δ_s : ℝ, 0 < δ_s ∧ δ_s ≤ 1 / 2 ∧
      ∀ {r_low : ℝ}, 0 < r_low →
        ∃ (r_unif C_unif : ℝ), 0 < r_unif ∧ 0 < C_unif ∧
          ∀ {u g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {h₀ : ℝ},
            0 < h₀ →
            ConvexOn ℝ Set.univ u →
            ContDiff ℝ 1 u →
            u 0 = 0 →
            ∇ u 0 = 0 →
            TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
                (fun y => (u y : EReal)) =
              (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).withDensity
                (fun y => ENNReal.ofReal (g y)) →
            (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g y - 1| ≤ K_g * ‖y‖ ^ α) →
            Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r_low ⊆
              {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | u y < h₀} →
            {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | u y < h₀} ⊆
              Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) δ_s →
            ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r_unif,
              u y ≤ C_unif * ‖y‖ ^ 2 := by
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  -- Step A: Gather all universal dimension-dependent constants BEFORE choosing `τ` and `δ_s`.
  obtain ⟨δ_star, η_star, s_star, C_q, hδ_star, hη_star, hs_star, _, hCq_pos, hIter⟩ :=
    GaussFlow.Holder.exists_quad_upper_of_near_quadratic_mongeAmpere d ha
  obtain ⟨r_m_raw, hr_m_raw, hAffNorm⟩ :=
    TauCeti.exists_affineEquiv_ball_subset_image_subset_ball Ed
  set r_m : ℝ := min r_m_raw 1
  have hr_m_pos : 0 < r_m := lt_min hr_m_raw one_pos
  obtain ⟨C_vol_nn, hC_vol⟩ := TauCeti.exists_mul_measure_sq_le_mul_ofReal_pow
    (volume : Measure Ed) (E := Ed)
  let Bvol : ℝ := (volume (Metric.ball (0 : Ed) 1)).toReal
  have hBvol_pos : 0 < Bvol :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Ed) one_pos).ne' measure_ball_lt_top.ne
  -- Universal lower bound `c_m > 0` on `-w₀ z₀` (via `hC_vol` with `lam = 1/2` and `vol(Ω₀) ≥ r_m^{d+1} Bvol`).
  let C_vol_pos : ℝ := max 1 (C_vol_nn : ℝ)
  have hC_vol_pos : 0 < C_vol_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_m : ℝ := ((1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2 / C_vol_pos) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hcm_pos : 0 < c_m := by dsimp only [c_m]; positivity
  -- Universal boundary distance `d_m > 0` for `z₀` in `Ω₀` (with `MA_{w₀}(Ω₀) ≤ (3/2) Bvol`).
  let d_m : ℝ := c_m ^ (d + 1) / ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d)
  have hdm_pos : 0 < d_m := by dsimp only [d_m]; positivity
  -- Universal Aleksandrov boundary-collar constant `C_alg` for `w₀` on `frontier D`.
  let C_alg : ℝ := ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hCalg_pos : 0 < C_alg := by dsimp only [C_alg]; positivity
  -- Universal interior `C²`/`C³` bounds for `h` near `z₀` from Section 2.
  obtain ⟨C_h, r_h, lam_h, Lam_h, C₃_h, hCh_pos, hrh_pos, hlam_pos, hlam_le1, hLam_ge1, hC3_nn, hIntBnd⟩ :=
    exists_unit_det_zero_bdry_interior_bounds d hcm_pos
  have hLam_pos : 0 < Lam_h := lt_of_lt_of_le zero_lt_one hLam_ge1
  -- Choose universal rescaling radius `ρ > 0` so Taylor remainder `≤ δ_star / 3`.
  let ρ : ℝ := min ((r_h / 4) * Real.sqrt lam_h)
    (δ_star * lam_h * Real.sqrt lam_h / (3 * (C₃_h + 1)))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_ball : ρ * (Real.sqrt lam_h)⁻¹ ≤ r_h / 4 := by
    have h1 : ρ ≤ (r_h / 4) * Real.sqrt lam_h := min_le_left _ _
    calc ρ * (Real.sqrt lam_h)⁻¹ ≤ ((r_h / 4) * Real.sqrt lam_h) * (Real.sqrt lam_h)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = r_h / 4 := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hlam_pos).ne' _
  have hρ_tay : C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ ≤ δ_star / 3 := by
    have h1 : ρ ≤ δ_star * lam_h * Real.sqrt lam_h / (3 * (C₃_h + 1)) := min_le_right _ _
    have hsq : Real.sqrt lam_h ^ 2 = lam_h := Real.sq_sqrt hlam_pos.le
    have hne : Real.sqrt lam_h ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
    have hnum : δ_star * lam_h * Real.sqrt lam_h = δ_star * Real.sqrt lam_h ^ 3 := by
      rw [pow_succ, hsq]; ring
    calc C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ
        ≤ (C₃_h + 1) * ((Real.sqrt lam_h)⁻¹) ^ 3 *
            (δ_star * lam_h * Real.sqrt lam_h / (3 * (C₃_h + 1))) := by
          have h2 : C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 ≤ (C₃_h + 1) * ((Real.sqrt lam_h)⁻¹) ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact (mul_le_mul_of_nonneg_right h2 hρ_pos.le).trans
            (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = δ_star / 3 := by
          rw [hnum]; field_simp [hne, show C₃_h + 1 ≠ 0 by positivity]
  -- Choose universal comparison tolerance `E_star > 0`.
  let E_star : ℝ := min (c_m / 4) (min (δ_star * ρ ^ 2 / 6)
    (min ((δ_star * ρ * Real.sqrt lam_h) ^ 2 / (144 * Lam_h)) (Lam_h * (r_h / 4) ^ 2 / 16)))
  have hE_pos : 0 < E_star := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  -- Choose universal inner approximation parameter `τ ∈ (0, 1/4)`.
  let τ : ℝ := min (1 / 8) (min (d_m / 4) ((E_star / (2 * C_alg)) ^ (d + 1)))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hτ_lt : τ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hτ_dm : τ ≤ d_m / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hμτ_le : C_alg * τ ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ E_star / 2 := by
    have h1 : τ ≤ (E_star / (2 * C_alg)) ^ (d + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : τ ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ E_star / (2 * C_alg) := by
      calc τ ^ (((d + 1 : ℕ) : ℝ)⁻¹)
          ≤ ((E_star / (2 * C_alg)) ^ (d + 1)) ^ (((d + 1 : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow hτ_pos.le h1 (by positivity)
        _ = E_star / (2 * C_alg) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ (by positivity), Real.rpow_one]
    calc C_alg * τ ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ C_alg * (E_star / (2 * C_alg)) :=
          mul_le_mul_of_nonneg_left h2 hCalg_pos.le
      _ = E_star / 2 := by field_simp [hCalg_pos.ne']
  -- Control the density variation both before and after the affine change of variables.
  obtain ⟨δ_s, hδs_pos, hδs_le, hδs_err, hδs_comp, hδs_aff⟩ :=
    choose_section_scale ha hη_star hE_pos K_g C_h r_m lam_h ρ
  refine ⟨δ_s, hδs_pos, hδs_le, fun {r_low} hr_low => ?_⟩
  let r_unif : ℝ := (s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h)
  let C_unif : ℝ := (δ_s / r_m) ^ 2 * C_q * Lam_h * (2 / r_low) ^ 2
  refine ⟨r_unif, C_unif, by positivity, by positivity, ?_⟩
  intro u g h₀ hh₀ hu_conv hu_cd hu0 hgrad0 hMA hg_mod hS_lo hS_hi
  -- Section `S = {y ∈ ball 0 1 | u y < h₀}` normalized to `ball 0 r_m ⊆ Ω₀ ⊆ ball 0 1`.
  let S : Set Ed := {y ∈ Metric.ball (0 : Ed) 1 | u y < h₀}
  have hS_open : IsOpen S := hu_cd.continuous.isOpen_preimage _ isOpen_Iio |> fun h1 =>
    isOpen_ball.inter h1
  have hS_conv : Convex ℝ S := by
    have hS_eq : S = Metric.ball (0 : Ed) 1 ∩ {y | y ∈ Set.univ ∧ u y < h₀} := by
      ext y; simp [S]
    rw [hS_eq]
    exact (convex_ball (0 : Ed) 1).inter (hu_conv.convex_lt h₀)
  have hS_bdd : Bornology.IsBounded S := isBounded_ball.subset (fun _ hy => hy.1)
  have h0S : (0 : Ed) ∈ S := ⟨mem_ball_self one_pos, by rw [hu0]; exact hh₀⟩
  have hu_nn : ∀ y : Ed, 0 ≤ u y := fun y => by
    have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv (hu_cd.differentiable one_ne_zero 0) (y := y)
    rw [hgrad0, inner_zero_left, hu0, sub_zero] at h1; exact h1
  obtain ⟨T₀, hT₀_in_raw, hT₀_out⟩ := hAffNorm S hS_conv hS_bdd ⟨0, hS_open.interior_eq.symm ▸ h0S⟩
  have hT₀_in : Metric.ball (0 : Ed) r_m ⊆ T₀ '' S :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hT₀_in_raw
  let Ω₀ : Set Ed := T₀.symm ⁻¹' S
  have hΩ₀_eq : Ω₀ = T₀ '' S := (T₀.toEquiv.image_eq_preimage_symm S).symm
  have hΩ₀_in : Metric.ball (0 : Ed) r_m ⊆ Ω₀ := hΩ₀_eq ▸ hT₀_in
  have hΩ₀_out : Ω₀ ⊆ Metric.ball (0 : Ed) 1 := hΩ₀_eq ▸ hT₀_out
  have hΩ₀_open : IsOpen Ω₀ := hS_open.preimage T₀.symm.continuous_of_finiteDimensional
  have hΩ₀_conv : Convex ℝ Ω₀ := hS_conv.affine_preimage (T₀.symm : Ed →ᵃ[ℝ] Ed)
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := isBounded_ball.subset hΩ₀_out
  -- Linear norm & determinant estimates for `T₀` and `T₀.symm`.
  have hT₀symm_norm : ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap‖ ≤ 2 * δ_s / r_m := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hstep : ∀ t : ℝ, 0 < t → t < 1 →
          t * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖ ≤ (2 * δ_s / r_m) * ‖v‖ := fun t ht0 ht1 => by
        set w : Ed := (t * r_m / ‖v‖) • v
        have hwΩ : w ∈ Ω₀ := hΩ₀_in (by
          rw [mem_ball_zero_iff]; dsimp only [w]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']; nlinarith)
        have h0Ω : (0 : Ed) ∈ Ω₀ := hΩ₀_in (mem_ball_self hr_m_pos)
        have hdiff : (T₀.symm.linear : Ed →ₗ[ℝ] Ed) w = T₀.symm w - T₀.symm 0 := by
          simpa using (T₀.symm : Ed →ᵃ[ℝ] Ed).linear_apply_vsub w 0
        have h1 : ‖T₀.symm w‖ < δ_s := mem_ball_zero_iff.mp (hS_hi hwΩ)
        have h2 : ‖T₀.symm 0‖ < δ_s := mem_ball_zero_iff.mp (hS_hi h0Ω)
        have h3 : ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) w‖ ≤ 2 * δ_s := by
          rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
        have hw_eq : ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) w‖ =
            (t * r_m / ‖v‖) * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖ := by
          dsimp only [w]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hw_eq] at h3
        have hm := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ‖v‖ / r_m by positivity)
        have hl : (‖v‖ / r_m) * ((t * r_m / ‖v‖) * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖) =
            t * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖ := by field_simp [hr_m_pos.ne', hvn.ne']
        have hr : (‖v‖ / r_m) * (2 * δ_s) = (2 * δ_s / r_m) * ‖v‖ := by ring
        linarith
      have hlim : Tendsto (fun t : ℝ => t * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖) (𝓝[<] 1)
          (𝓝 (1 * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [one_mul] at hlim
      exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        fun t ht => hstep t ht.1 ht.2)
  have hT₀_norm : ‖(T₀.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap‖ ≤ 2 / r_low := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hstep : ∀ t : ℝ, 0 < t → t < 1 →
          t * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖ ≤ (2 / r_low) * ‖v‖ := fun t ht0 ht1 => by
        set w : Ed := (t * r_low / ‖v‖) • v
        have hwS : w ∈ S := hS_lo (by
          rw [mem_ball_zero_iff]; dsimp only [w]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
          nlinarith)
        have hdiff : (T₀.linear : Ed →ₗ[ℝ] Ed) w = T₀ w - T₀ 0 := by
          simpa using (T₀ : Ed →ᵃ[ℝ] Ed).linear_apply_vsub w 0
        have h1 : ‖T₀ w‖ < 1 := mem_ball_zero_iff.mp (hT₀_out (mem_image_of_mem T₀ hwS))
        have h2 : ‖T₀ 0‖ < 1 := mem_ball_zero_iff.mp (hT₀_out (mem_image_of_mem T₀ h0S))
        have h3 : ‖(T₀.linear : Ed →ₗ[ℝ] Ed) w‖ ≤ 2 := by
          rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
        have hw_eq : ‖(T₀.linear : Ed →ₗ[ℝ] Ed) w‖ = (t * r_low / ‖v‖) * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖ := by
          dsimp only [w]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hw_eq] at h3
        have hm := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ‖v‖ / r_low by positivity)
        have hl : (‖v‖ / r_low) * ((t * r_low / ‖v‖) * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖) =
            t * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖ := by field_simp [hr_low.ne', hvn.ne']
        have hr : (‖v‖ / r_low) * 2 = (2 / r_low) * ‖v‖ := by ring
        linarith
      have hlim : Tendsto (fun t : ℝ => t * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖) (𝓝[<] 1)
          (𝓝 (1 * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [one_mul] at hlim
      exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        fun t ht => hstep t ht.1 ht.2)
  set d₀ : ℝ := |LinearMap.det (T₀.symm.linear : Ed →ₗ[ℝ] Ed)|
  have hd₀_pos : 0 < d₀ := abs_pos.mpr fun h0 => by
    have hmul : LinearMap.det ((T₀.symm.linear : Ed →ₗ[ℝ] Ed).comp (T₀.linear : Ed →ₗ[ℝ] Ed)) = 1 := by
      have : (T₀.symm.linear : Ed →ₗ[ℝ] Ed).comp (T₀.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id :=
        LinearMap.ext fun v => T₀.linear.symm_apply_apply v
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hd₀_le : d₀ ≤ (δ_s / r_m) ^ (d + 1) := by
    have hvol_S : volume S = ENNReal.ofReal d₀ * volume Ω₀ := by
      rw [← Measure.addHaar_image_affineEquiv volume T₀.symm Ω₀]
      have himg : T₀.symm '' Ω₀ = S := image_preimage_eq S T₀.symm.surjective
      rw [himg]
    have hlo_Ω : ENNReal.ofReal (r_m ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) ≤ volume Ω₀ := by
      have := Measure.addHaar_ball (volume : Measure Ed) (0 : Ed) hr_m_pos.le
      rw [finrank_euclideanSpace_fin] at this
      exact this.symm.trans_le (measure_mono hΩ₀_in)
    have hhi_S : volume S ≤ ENNReal.ofReal (δ_s ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) := by
      have := Measure.addHaar_ball (volume : Measure Ed) (0 : Ed) hδs_pos.le
      rw [finrank_euclideanSpace_fin] at this
      exact (measure_mono hS_hi).trans this.le
    have h1 : ENNReal.ofReal (d₀ * r_m ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) ≤
        ENNReal.ofReal (δ_s ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) := by
      rw [ENNReal.ofReal_mul hd₀_pos.le, mul_assoc]
      exact (mul_le_mul_right hlo_Ω _).trans (hvol_S ▸ hhi_S)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 := le_of_mul_le_mul_right h2 hBvol_pos
    rw [div_pow, le_div_iff₀ (pow_pos hr_m_pos _)]; exact h3
  -- Define normalized potential `w₀(z) = α₀ * (u (T₀.symm z) - h₀)` with `α₀ = d₀^(-2/(d+1))`.
  set α₀ : ℝ := d₀ ^ (-(2 : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hα₀_pos : 0 < α₀ := Real.rpow_pos_of_pos hd₀_pos _
  have hα₀_pow : α₀ ^ (d + 1) = d₀⁻¹ ^ 2 := by
    dsimp only [α₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd₀_pos.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)),
      Real.rpow_neg hd₀_pos.le, Real.rpow_two, inv_pow]
  let w₀ : Ed → ℝ := fun z => α₀ * (u (T₀.symm z) - h₀)
  have hw₀_conv : ConvexOn ℝ Set.univ w₀ := by
    have h1 : ConvexOn ℝ Set.univ (fun z : Ed => u (T₀.symm z)) :=
      convexOn_comp_affineEquiv T₀.symm hu_conv
    have h2 : ConvexOn ℝ Set.univ (fun z : Ed => u (T₀.symm z) - h₀) :=
      h1.sub (concaveOn_const h₀ convex_univ)
    exact convexOn_const_mul hα₀_pos.le h2
  have hw₀_cont : Continuous w₀ :=
    continuous_const.mul ((hu_cd.continuous.comp T₀.symm.continuous_of_finiteDimensional).sub continuous_const)
  have hw₀_fr : ∀ z ∈ frontier Ω₀, w₀ z = 0 := fun z hz => by
    have hfr_S : T₀.symm z ∈ frontier S := by
      let hH := (AffineEquiv.toContinuousAffineEquiv T₀.symm).toHomeomorph
      have hpre : Ω₀ = hH ⁻¹' S := rfl
      rw [hpre, ← hH.preimage_frontier S] at hz
      exact hz
    have hu_eq : u (T₀.symm z) = h₀ := by
      have hS_cl_1 : closure S ⊆ Metric.ball (0 : Ed) 1 :=
        (closure_mono hS_hi).trans (closure_ball_subset_closedBall.trans
          (closedBall_subset_ball (by linarith)))
      have hz1 : T₀.symm z ∈ Metric.ball (0 : Ed) 1 := hS_cl_1 hfr_S.1
      have hle : u (T₀.symm z) ≤ h₀ := by
        obtain ⟨seq, hsm, hsl⟩ := mem_closure_iff_seq_limit.mp hfr_S.1
        exact le_of_tendsto (hu_cd.continuous.continuousAt.tendsto.comp hsl)
          (Eventually.of_forall fun k => (hsm k).2.le)
      have hge : h₀ ≤ u (T₀.symm z) := by
        by_contra hlt; push Not at hlt
        exact hfr_S.2 (hS_open.interior_eq.symm ▸ ⟨hz1, hlt⟩)
      linarith
    simp [w₀, hu_eq]
  have hw₀_ge_z₀ : ∀ z : Ed, w₀ (T₀ 0) ≤ w₀ z := fun z => by
    simp only [w₀, AffineEquiv.symm_apply_apply, hu0]
    exact mul_le_mul_of_nonneg_left (by linarith [hu_nn (T₀.symm z)]) hα₀_pos.le
  set z₀ : Ed := T₀ 0
  have hz₀Ω : z₀ ∈ Ω₀ := by simp [Ω₀, z₀, h0S]
  -- Monge–Ampère measure of `w₀` on any open subset `U ⊆ Ω₀`.
  set ε₀ : ℝ := K_g * δ_s ^ α
  have hε₀_nn : 0 ≤ ε₀ := mul_nonneg hKg (by positivity)
  have hε₀_half : ε₀ ≤ 1 / 2 := hδs_err
  have hg_Ω₀ : ∀ z ∈ Ω₀, 1 - ε₀ ≤ g (T₀.symm z) ∧ g (T₀.symm z) ≤ 1 + ε₀ := fun z hz => by
    have hzS : T₀.symm z ∈ S := hz
    have hnorm : ‖T₀.symm z‖ < δ_s := mem_ball_zero_iff.mp (hS_hi hzS)
    have h1 := hg_mod (T₀.symm z) hzS.1
    have h2 : K_g * ‖T₀.symm z‖ ^ α ≤ ε₀ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm.le ha.le) hKg
    have h3 := abs_le.mp (h1.trans h2)
    exact ⟨by linarith, by linarith⟩
  have hMA_w₀_global : ∀ {s : Set Ed}, MeasurableSet s →
      TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => (w₀ z : EReal)) s =
        ENNReal.ofReal d₀⁻¹ * ∫⁻ y in T₀.symm '' s, ENNReal.ofReal (g y) ∂volume := by
    intro s hs
    have hw₀_eq : (fun z : Ed => (w₀ z : EReal)) =
        fun z => (α₀ : EReal) * (((fun y => (u y : EReal)) ∘ T₀.symm) z +
          ((inner ℝ z (0 : Ed) + (-h₀) : ℝ) : EReal)) := funext fun z => by
      simp [w₀, inner_zero_right, sub_eq_add_neg, EReal.coe_mul, EReal.coe_add]
    rw [hw₀_eq, TauCeti.mongeAmpereMeasure_mul_of_pos volume _ hα₀_pos, smul_apply, smul_eq_mul,
      TauCeti.mongeAmpereMeasure_add_affine volume _ (0 : Ed) (-h₀),
      TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ T₀.symm hs,
      finrank_euclideanSpace_fin, hα₀_pow, hMA]
    have hTs_meas : MeasurableSet (T₀.symm '' s) := by
      rw [show T₀.symm '' s = T₀ ⁻¹' s from T₀.symm.toEquiv.image_eq_preimage_symm s]
      exact hs.preimage T₀.continuous_of_finiteDimensional.measurable
    rw [withDensity_apply _ hTs_meas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    change d₀⁻¹ ^ 2 * d₀ = d₀⁻¹
    field_simp [hd₀_pos.ne']
  have hMA_w₀_ite : ∀ {U : Set Ed}, IsOpen U → Convex ℝ U → U ⊆ Ω₀ →
      ENNReal.ofReal (1 - ε₀) • (volume : Measure Ed).restrict U ≤
        TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => if z ∈ U then (w₀ z : EReal) else ⊤) ∧
      TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => if z ∈ U then (w₀ z : EReal) else ⊤) ≤
        ENNReal.ofReal (1 + ε₀) • (volume : Measure Ed).restrict U := by
    intro U hUo hUc hUsub
    have hite : TauCeti.mongeAmpereMeasure (volume : Measure Ed)
        (fun z => if z ∈ U then (w₀ z : EReal) else ⊤) =
        (TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => (w₀ z : EReal))).restrict U := by
      have h1 := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure Ed))
        hUo hUc (subset_univ U) hw₀_conv
      simpa only [mem_univ, ↓reduceIte] using h1
    rw [hite]
    have hvol_T : ∀ s : Set Ed, volume (T₀.symm '' s) = ENNReal.ofReal d₀ * volume s := fun s =>
      Measure.addHaar_image_affineEquiv volume T₀.symm s
    have hcancel : ENNReal.ofReal d₀⁻¹ * ENNReal.ofReal d₀ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hd₀_pos.ne', ENNReal.ofReal_one]
    constructor
    · refine Measure.le_iff.2 fun s hs => ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs,
        hMA_w₀_global (hs.inter hUo.measurableSet)]
      have hm : MeasurableSet (T₀.symm '' (s ∩ U)) := by
        rw [show T₀.symm '' (s ∩ U) = T₀ ⁻¹' (s ∩ U) from T₀.symm.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter hUo.measurableSet).preimage T₀.continuous_of_finiteDimensional.measurable
      have hle : ENNReal.ofReal (1 - ε₀) * volume (T₀.symm '' (s ∩ U)) ≤
          ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hm ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Ω₀ z (hUsub hz.2)).1
      calc ENNReal.ofReal (1 - ε₀) * volume (s ∩ U)
          = (ENNReal.ofReal d₀⁻¹ * ENNReal.ofReal d₀) * (ENNReal.ofReal (1 - ε₀) * volume (s ∩ U)) := by
            rw [hcancel, one_mul]
        _ = ENNReal.ofReal d₀⁻¹ * (ENNReal.ofReal (1 - ε₀) * volume (T₀.symm '' (s ∩ U))) := by
            rw [hvol_T]; ring
        _ ≤ ENNReal.ofReal d₀⁻¹ * ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume := by gcongr
    · refine Measure.le_iff.2 fun s hs => ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs,
        hMA_w₀_global (hs.inter hUo.measurableSet)]
      have hm : MeasurableSet (T₀.symm '' (s ∩ U)) := by
        rw [show T₀.symm '' (s ∩ U) = T₀ ⁻¹' (s ∩ U) from T₀.symm.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter hUo.measurableSet).preimage T₀.continuous_of_finiteDimensional.measurable
      have hle : ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume ≤
          ENNReal.ofReal (1 + ε₀) * volume (T₀.symm '' (s ∩ U)) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hm ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Ω₀ z (hUsub hz.2)).2
      calc ENNReal.ofReal d₀⁻¹ * ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume
          ≤ ENNReal.ofReal d₀⁻¹ * (ENNReal.ofReal (1 + ε₀) * volume (T₀.symm '' (s ∩ U))) := by gcongr
        _ = (ENNReal.ofReal d₀⁻¹ * ENNReal.ofReal d₀) * (ENNReal.ofReal (1 + ε₀) * volume (s ∩ U)) := by
            rw [hvol_T]; ring
        _ = ENNReal.ofReal (1 + ε₀) * volume (s ∩ U) := by rw [hcancel, one_mul]
  -- Step B: Depth lower bound `c_m ≤ -w₀ z₀`, boundary distance `d_m ≤ infDist z₀ Ω₀ᶜ`,
  -- and Aleksandrov collar bound on `w₀` near `frontier Ω₀`.
  obtain ⟨hMA_Ω_lo, hMA_Ω_hi⟩ := hMA_w₀_ite hΩ₀_open hΩ₀_conv Subset.rfl
  have hw₀_z₀_le : w₀ z₀ ≤ -c_m := by
    have hlam_half : ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure Ed).restrict Ω₀ ≤
        TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => if z ∈ Ω₀ then (w₀ z : EReal) else ⊤) := by
      refine le_trans ?_ hMA_Ω_lo
      gcongr
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by norm_num; linarith)
    have hcv := hC_vol Ω₀ w₀ (1 / 2 : ℝ≥0) (-w₀ z₀) hΩ₀_open hΩ₀_bdd (hw₀_conv.subset (subset_univ _) hΩ₀_conv)
      hw₀_cont.continuousOn (fun z hz => (hw₀_fr z hz).le)
      (fun z _ => by linarith [hw₀_ge_z₀ z]) hlam_half
    rw [finrank_euclideanSpace_fin] at hcv
    have hvol_lo : ENNReal.ofReal (r_m ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) ≤ volume Ω₀ := by
      have := Measure.addHaar_ball (volume : Measure Ed) (0 : Ed) hr_m_pos.le
      rw [finrank_euclideanSpace_fin] at this
      exact this.symm.trans_le (measure_mono hΩ₀_in)
    have h1 : ENNReal.ofReal ((1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2) ≤
        ENNReal.ofReal (C_vol_pos * (-w₀ z₀) ^ (d + 1)) := by
      have hsq : ENNReal.ofReal ((r_m ^ (d + 1) * Bvol) ^ 2) ≤ volume Ω₀ ^ 2 := by
        have hB : ENNReal.ofReal Bvol = volume (Metric.ball (0 : Ed) 1) :=
          ENNReal.ofReal_toReal measure_ball_lt_top.ne
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), hB]
        exact pow_le_pow_left hvol_lo 2
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]; norm_num
      have hC_le : (C_vol_nn : ℝ≥0∞) ≤ ENNReal.ofReal C_vol_pos := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      have hnn_w : 0 ≤ -w₀ z₀ := by
        have hlt : u (T₀.symm z₀) < h₀ := hz₀Ω.2
        dsimp only [w₀]; nlinarith [hα₀_pos]
      calc ENNReal.ofReal ((1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2)
          = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((r_m ^ (d + 1) * Bvol) ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num), hhalf]
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * volume Ω₀ ^ 2 := mul_le_mul_right hsq _
        _ ≤ (C_vol_nn : ℝ≥0∞) * ENNReal.ofReal (-w₀ z₀) ^ (d + 1) := hcv
        _ ≤ ENNReal.ofReal C_vol_pos * ENNReal.ofReal ((-w₀ z₀) ^ (d + 1)) := by
            rw [ENNReal.ofReal_pow hnn_w]; exact mul_le_mul_left hC_le _
        _ = ENNReal.ofReal (C_vol_pos * (-w₀ z₀) ^ (d + 1)) := (ENNReal.ofReal_mul hC_vol_pos.le).symm
    have h2 : (1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2 ≤ C_vol_pos * (-w₀ z₀) ^ (d + 1) := by
      have := (ENNReal.ofReal_le_ofReal_iff (by
        have hlt : u (T₀.symm z₀) < h₀ := hz₀Ω.2
        have : 0 ≤ -w₀ z₀ := by dsimp only [w₀]; nlinarith [hα₀_pos]
        positivity)).mp h1
      exact this
    have hcm_pow : c_m ^ (d + 1) = (1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2 / C_vol_pos := by
      dsimp only [c_m]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity),
        Real.rpow_one]
    have hpow_le : c_m ^ (d + 1) ≤ (-w₀ z₀) ^ (d + 1) := by
      rw [hcm_pow, div_le_iff₀ hC_vol_pos]; linarith
    have hnn_w : 0 ≤ -w₀ z₀ := by
      have hlt : u (T₀.symm z₀) < h₀ := hz₀Ω.2
      dsimp only [w₀]; nlinarith [hα₀_pos]
    have hle := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) hnn_w hpow_le
    linarith
  have halek_w₀ : ∀ z ∈ Ω₀, (-w₀ z) ^ (d + 1) ≤
      ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist z Ω₀ᶜ := fun z hz => by
    have hmax := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure
      (volume : Measure Ed) hΩ₀_open hΩ₀_bdd (hw₀_conv.subset (subset_univ _) hΩ₀_conv)
      hw₀_cont.continuousOn (fun y hy => (hw₀_fr y hy).ge) hz
    rw [finrank_euclideanSpace_fin] at hmax
    have hMA_le : TauCeti.mongeAmpereMeasure (volume : Measure Ed)
        (fun y => if y ∈ Ω₀ then (w₀ y : EReal) else ⊤) Ω₀ ≤
        ENNReal.ofReal (3 / 2 : ℝ) * volume (Metric.ball (0 : Ed) 1) := by
      calc _ ≤ (ENNReal.ofReal (1 + ε₀) • (volume : Measure Ed).restrict Ω₀) Ω₀ :=
            Measure.le_iff'.1 hMA_Ω_hi Ω₀
        _ = ENNReal.ofReal (1 + ε₀) * volume Ω₀ := by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_self]
        _ ≤ ENNReal.ofReal (3 / 2 : ℝ) * volume (Metric.ball (0 : Ed) 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (measure_mono hΩ₀_out)
    have hdiam : Metric.diam Ω₀ ≤ 2 :=
      (Metric.diam_mono hΩ₀_out isBounded_ball).trans ((Metric.diam_ball zero_le_one).trans_eq (mul_one 2))
    have hdiam_pow : Metric.diam Ω₀ ^ d * Metric.infDist z Ω₀ᶜ ≤ 2 ^ d * Metric.infDist z Ω₀ᶜ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Metric.diam_nonneg hdiam d) Metric.infDist_nonneg
    have h2pow : (2 : ℝ≥0∞) ^ (d + 1 + 1) = ENNReal.ofReal (2 ^ (d + 2) : ℝ) := by
      rw [show d + 1 + 1 = d + 2 by omega, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
    have hle1 : ENNReal.ofReal (-w₀ z) ^ (d + 1) * volume (Metric.ball (0 : Ed) 1) ≤
        ENNReal.ofReal (((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist z Ω₀ᶜ) *
          volume (Metric.ball (0 : Ed) 1) := by
      calc ENNReal.ofReal (-w₀ z) ^ (d + 1) * volume (Metric.ball (0 : Ed) 1)
          ≤ 2 ^ (d + 1 + 1) * ENNReal.ofReal (Metric.diam Ω₀ ^ d * Metric.infDist z Ω₀ᶜ) *
              TauCeti.mongeAmpereMeasure volume (fun y => if y ∈ Ω₀ then (w₀ y : EReal) else ⊤) Ω₀ := by
            simpa [Nat.add_sub_cancel] using hmax
        _ ≤ ENNReal.ofReal (2 ^ (d + 2) : ℝ) * ENNReal.ofReal (2 ^ d * Metric.infDist z Ω₀ᶜ) *
              (ENNReal.ofReal (3 / 2 : ℝ) * volume (Metric.ball (0 : Ed) 1)) := by
            rw [h2pow]
            exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hdiam_pow) _) hMA_le
        _ = ENNReal.ofReal (((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist z Ω₀ᶜ) *
              volume (Metric.ball (0 : Ed) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg (by positivity) Metric.infDist_nonneg))]
            congr 2; ring
    have hw₀_neg : 0 ≤ -w₀ z := by
      have hlt : u (T₀.symm z) < h₀ := hz.2
      dsimp only [w₀]; nlinarith [hα₀_pos]
    have hle2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hw₀_neg,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) Metric.infDist_nonneg)] at hle2
    exact le_of_mul_le_mul_right hle2 hBvol_pos
  have hz₀_dist : d_m ≤ Metric.infDist z₀ Ω₀ᶜ := by
    have h1 := halek_w₀ z₀ hz₀Ω
    have hpow : c_m ^ (d + 1) ≤ (-w₀ z₀) ^ (d + 1) :=
      pow_le_pow_left₀ hcm_pos.le (by linarith) (d + 1)
    dsimp only [d_m]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step C: Smooth uniformly convex inner approximation `D` of `Ω₀` and smooth unit-det solution `h`.
  obtain ⟨D, hD_uc, hD_in, hD_cl⟩ :=
    exists_uniformlyConvex_inner_approx hr_m_pos hΩ₀_open hΩ₀_conv hΩ₀_in hΩ₀_out hτ_pos hτ_lt
  have hD_sub_Ω₀ : D ⊆ Ω₀ := subset_closure.trans hD_cl
  have hD_out : D ⊆ Metric.ball (0 : Ed) 1 := hD_sub_Ω₀.trans hΩ₀_out
  have hz₀D : z₀ ∈ D := by
    refine hD_in ⟨(1 - τ)⁻¹ • z₀, ?_, by
      dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
    by_contra hnot
    have h1 : Metric.infDist z₀ Ω₀ᶜ ≤ dist z₀ ((1 - τ)⁻¹ • z₀) := Metric.infDist_le_dist_of_mem hnot
    have hdist : dist z₀ ((1 - τ)⁻¹ • z₀) < d_m := by
      have hsub_smul : z₀ - (1 - τ)⁻¹ • z₀ = (-(τ / (1 - τ))) • z₀ := by
        calc z₀ - (1 - τ)⁻¹ • z₀ = (1 : ℝ) • z₀ - (1 - τ)⁻¹ • z₀ := by rw [one_smul]
          _ = (1 - (1 - τ)⁻¹) • z₀ := (sub_smul _ _ _).symm
          _ = (-(τ / (1 - τ))) • z₀ := by congr 1; field_simp [show 1 - τ ≠ 0 by linarith]; ring
      rw [dist_eq_norm, hsub_smul, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos hτ_pos (by linarith))]
      have hz₀_lt1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hΩ₀_out hz₀Ω)
      have hfrac : τ / (1 - τ) ≤ 2 * τ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc τ / (1 - τ) * ‖z₀‖ ≤ (2 * τ) * 1 := mul_le_mul hfrac hz₀_lt1.le (norm_nonneg _) (by positivity)
        _ < d_m := by linarith [hτ_dm, hdm_pos]
    linarith
  obtain ⟨h, hh_cd, hh_cont, hh_conv, hh_fr, hh_pd, hh_det, hMA_h, hh_nonpos⟩ :=
    exists_smooth_unit_det_zero_bdry hD_uc
  obtain ⟨hh_lower, hInt_at_z₀⟩ :=
    hIntBnd hD_uc.isOpen hD_uc.convex hD_out hh_cd hh_cont hh_conv hh_fr hh_pd hh_det hMA_h hh_nonpos
  -- Step D: Compare `w₀` and `h` on `D` via Aleksandrov collar on `frontier D` + comparison principle.
  set μ_τ : ℝ := C_alg * τ ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hw₀_frD : ∀ y ∈ frontier D, -μ_τ ≤ w₀ y ∧ w₀ y ≤ 0 := fun y hy => by
    have hyΩ : y ∈ Ω₀ := hD_cl hy.1
    have hle0 : w₀ y ≤ 0 := by
      have hlt : u (T₀.symm y) < h₀ := hyΩ.2
      dsimp only [w₀]; nlinarith [hα₀_pos]
    refine ⟨?_, hle0⟩
    have hy_notD : y ∉ D := by rw [hD_uc.isOpen.frontier_eq] at hy; exact hy.2
    have hscaled_not : (1 - τ)⁻¹ • y ∉ Ω₀ := fun hm =>
      hy_notD (hD_in ⟨(1 - τ)⁻¹ • y, hm, by
        dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩)
    have hdist_le : Metric.infDist y Ω₀ᶜ ≤ 2 * τ := by
      have hsub_smul : y - (1 - τ)⁻¹ • y = (-(τ / (1 - τ))) • y := by
        calc y - (1 - τ)⁻¹ • y = (1 : ℝ) • y - (1 - τ)⁻¹ • y := by rw [one_smul]
          _ = (1 - (1 - τ)⁻¹) • y := (sub_smul _ _ _).symm
          _ = (-(τ / (1 - τ))) • y := by congr 1; field_simp [show 1 - τ ≠ 0 by linarith]; ring
      calc Metric.infDist y Ω₀ᶜ ≤ dist y ((1 - τ)⁻¹ • y) := Metric.infDist_le_dist_of_mem hscaled_not
        _ = (τ / (1 - τ)) * ‖y‖ := by
            rw [dist_eq_norm, hsub_smul, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (div_pos hτ_pos (by linarith))]
        _ ≤ (2 * τ) * 1 := by
            have hfrac : τ / (1 - τ) ≤ 2 * τ := by rw [div_le_iff₀ (by linarith)]; nlinarith
            exact mul_le_mul hfrac (mem_ball_zero_iff.mp (hΩ₀_out hyΩ)).le (norm_nonneg _) (by positivity)
        _ = 2 * τ := mul_one _
    have hpow : (-w₀ y) ^ (d + 1) ≤ μ_τ ^ (d + 1) := by
      have h1 := halek_w₀ y hyΩ
      have hμ_pow : μ_τ ^ (d + 1) = ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2) * τ := by
        have hC_pow : C_alg ^ (d + 1) = (3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2 := by
          dsimp only [C_alg]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
        have hτ_pow : (τ ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^ (d + 1) = τ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
        dsimp only [μ_τ]; rw [mul_pow, hC_pow, hτ_pow]
      rw [hμ_pow]
      calc (-w₀ y) ^ (d + 1) ≤ ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist y Ω₀ᶜ := h1
        _ ≤ ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * (2 * τ) :=
            mul_le_mul_of_nonneg_left hdist_le (by positivity)
        _ = ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2) * τ := by ring
    have hle := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by dsimp only [μ_τ]; positivity) hpow
    linarith
  obtain ⟨hMA_D_lo, hMA_D_hi⟩ := hMA_w₀_ite hD_uc.isOpen hD_uc.convex hD_sub_Ω₀
  have hw₀_h_close : ∀ z ∈ D, |w₀ z - h z| ≤ E_star := fun z hz => by
    set a_lo : ℝ := (1 - ε₀) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
    set a_hi : ℝ := (1 + ε₀) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
    have ha_lo_pos : 0 < a_lo := Real.rpow_pos_of_pos (by linarith) _
    have ha_hi_pos : 0 < a_hi := Real.rpow_pos_of_pos (by linarith) _
    have ha_lo_pow : a_lo ^ (d + 1) = 1 - ε₀ := by
      dsimp only [a_lo]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
    have ha_hi_pow : a_hi ^ (d + 1) = 1 + ε₀ := by
      dsimp only [a_hi]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
    -- Upper comparison: `w₀ ≤ a_lo * h` on `D`.
    have hup : w₀ z ≤ a_lo * h z := by
      refine TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure Ed)
        hD_uc.isOpen hD_uc.isBounded (convexOn_const_mul ha_lo_pos.le hh_conv)
        (hw₀_conv.subset (subset_univ _) hD_uc.convex) (continuousOn_const.mul hh_cont)
        hw₀_cont.continuousOn ?_ (fun y hy => by rw [hh_fr y hy, mul_zero]; exact (hw₀_frD y hy).2) hz
      rw [TauCeti.mongeAmpereMeasure_ite_mul_of_pos volume ha_lo_pos, finrank_euclideanSpace_fin,
        ha_lo_pow, hMA_h]
      exact hMA_D_lo
    -- Lower comparison: `a_hi * h - μ_τ ≤ w₀` on `D`.
    have hlo : a_hi * h z - μ_τ ≤ w₀ z := by
      have hconv_hi : ConvexOn ℝ D (fun y => a_hi * h y + (-μ_τ)) :=
        (convexOn_const_mul ha_hi_pos.le hh_conv).add (convexOn_const (-μ_τ) hD_uc.convex)
      have h1 := TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure Ed)
        hD_uc.isOpen hD_uc.isBounded (hw₀_conv.subset (subset_univ _) hD_uc.convex) hconv_hi
        hw₀_cont.continuousOn ((continuousOn_const.mul hh_cont).add continuousOn_const) ?_
        (fun y hy => by simp [hh_fr y hy]; exact (hw₀_frD y hy).1) hz
      · linarith
      · rw [Measure.mongeAmpereMeasure_ite_mul_add_of_pos volume ha_hi_pos (-μ_τ),
          finrank_euclideanSpace_fin, ha_hi_pow, hMA_h]
        exact hMA_D_hi
    -- Elementary bounds `1 - a_lo ≤ 2 * ε₀` and `a_hi - 1 ≤ ε₀` (since `0 ≤ ε₀ ≤ 1/2`).
    have h1_alo : 1 - a_lo ≤ 2 * ε₀ := by
      have ha_le1 : a_lo ≤ 1 := by
        have h1 : a_lo ^ (d + 1) ≤ 1 ^ (d + 1) := by rw [ha_lo_pow, one_pow]; linarith
        exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) zero_le_one h1
      have h1 : 1 - ε₀ ≤ 1 - (1 - a_lo) := by
        have hgeo : (1 - a_lo) ≤ 1 - a_lo ^ (d + 1) := by
          have : a_lo ^ (d + 1) ≤ a_lo := by
            calc a_lo ^ (d + 1) = a_lo * a_lo ^ d := pow_succ' a_lo d
              _ ≤ a_lo * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha_lo_pos.le ha_le1) ha_lo_pos.le
              _ = a_lo := mul_one _
          linarith
        rw [ha_lo_pow] at hgeo; linarith
      linarith
    have hahi_1 : a_hi - 1 ≤ ε₀ := by
      have ha_ge1 : 1 ≤ a_hi := by
        have h1 : 1 ^ (d + 1) ≤ a_hi ^ (d + 1) := by rw [ha_hi_pow, one_pow]; linarith
        exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) ha_hi_pos.le h1
      have : a_hi ≤ a_hi ^ (d + 1) := by
        calc a_hi = a_hi * 1 := (mul_one _).symm
          _ ≤ a_hi * a_hi ^ d := mul_le_mul_of_nonneg_left (one_le_pow₀ ha_ge1) ha_hi_pos.le
          _ = a_hi ^ (d + 1) := (pow_succ' a_hi d).symm
      rw [ha_hi_pow] at this; linarith
    have h2Chε : 2 * C_h * ε₀ ≤ E_star / 2 := hδs_comp
    have hhz_lo : -C_h ≤ h z := hh_lower z hz
    have hhz_hi : h z ≤ 0 := hh_nonpos z hz
    rw [abs_le]
    constructor
    · have : (a_hi - 1) * h z ≥ -(ε₀ * C_h) := by nlinarith
      linarith [hμτ_le]
    · have : (a_lo - 1) * h z ≤ 2 * ε₀ * C_h := by nlinarith
      linarith [hμτ_le]
  -- Steps E–F: Delegate to `quad_upper_from_compare_unit_det`.
  have hh_z₀_le : h z₀ ≤ -(3 / 4 : ℝ) * c_m := by
    have h1 := (abs_le.mp (hw₀_h_close z₀ hz₀D)).1
    have hE_cm : E_star ≤ c_m / 4 := min_le_left _ _
    linarith
  obtain ⟨hball_rh_D, hHess_h, hC3_h⟩ := hInt_at_z₀ hz₀D hh_z₀_le
  exact GaussFlow.Holder.quad_upper_from_compare_unit_det d ha hKg hδ_star hs_star hCq_pos hr_m_pos hrh_pos
    hlam_pos hlam_le1 hLam_ge1 hC3_nn hρ_pos hρ_ball hρ_tay hE_pos
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hδs_pos hr_low hδs_aff
    hIter hu_conv hu_cd hu0 hu_nn hMA hg_mod hT₀symm_norm hT₀_norm
    rfl hd₀_pos hd₀_le rfl hα₀_pos hα₀_pow (fun z (hz : z ∈ Ω₀) => hz.1)
    hD_uc.isOpen hD_sub_Ω₀ hz₀D hh_cd hh_det hball_rh_D hHess_h hC3_h hw₀_h_close hw₀_ge_z₀

end GaussFlow.Holder
