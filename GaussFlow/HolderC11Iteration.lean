/-
Adapted from M. N. Ivaki's formalization of Iterations of curvature images,
CurvatureImageIterations/PDE/CaffarelliC11.lean.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/CaffarelliC11.lean
-/
module

public import CurvatureImageIterations.PDE.CaffarelliC11
import all CurvatureImageIterations.PDE.CaffarelliC11

/-! # The affine iteration for Hölder densities -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

theorem exists_quad_upper_of_near_quadratic_mongeAmpere (d : ℕ) {α : ℝ} (ha : 0 < α) :
    ∃ (δ_star η_star s_star C_q : ℝ),
      0 < δ_star ∧ 0 < η_star ∧ 0 < s_star ∧ s_star ≤ 1 / 4 ∧ 0 < C_q ∧
      ∀ {v g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
        ConvexOn ℝ Set.univ v →
        ContDiff ℝ 1 v →
        v 0 = 0 →
        ∇ v 0 = 0 →
        TauCeti.mongeAmpereMeasure volume (fun y => (v y : EReal)) =
          volume.withDensity (fun y => ENNReal.ofReal (g y)) →
        (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          |v z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ δ_star) →
        (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g z - 1| ≤ η_star * ‖z‖ ^ α) →
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (s_star / 2),
          v y ≤ C_q * ‖y‖ ^ 2 := by
  obtain ⟨ρ₀, δ_pog, Lam₂, C_hess, C_sch, hρ₀_pos, hρ₀_le, hδ_pog_pos, hLam₂_ge1, hC_hess_nn,
    hC_sch_nn, hSchTay⟩ := exists_const_det_ball_schauder_taylor d
  -- Comparison constant from `exists_smooth_const_det_approx` with `L = 2, c = 1, c_hi = 1, R = 1, K_ratio = 1`.
  set C_comp : ℝ := (2 / 2 + 1 + (1 : ℝ) ^ (((d + 1 : ℕ) : ℝ)⁻¹) / 2 + 1) * 1 + 1
  have hC_comp_pos : 0 < C_comp := by dsimp only [C_comp]; positivity
  -- Shrinking the scale also makes the density error decrease by a factor of four.
  set s_star : ℝ := min (ρ₀ / 4) (min (1 / 4)
    (min ((1 / (64 * (C_sch + 1))) ^ 2) ((1 / 4 : ℝ) ^ α⁻¹)))
  have hs_pos : 0 < s_star := by unfold s_star; positivity
  have hs_le_ρ : s_star ≤ ρ₀ / 4 := min_le_left _ _
  have hs_le_q : s_star ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hs_mod : s_star ^ α ≤ 1 / 4 := by
    have h1 : s_star ≤ (1 / 4 : ℝ) ^ α⁻¹ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (Real.rpow_le_rpow hs_pos.le h1 ha.le).trans_eq
      (Real.rpow_inv_rpow (by norm_num) ha.ne')
  have hs_sch : 16 * C_sch * Real.sqrt s_star ≤ 1 / 4 := by
    have h1 : s_star ≤ (1 / (64 * (C_sch + 1))) ^ 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.sqrt s_star ≤ 1 / (64 * (C_sch + 1)) := by
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
    calc 16 * C_sch * Real.sqrt s_star
        ≤ 16 * C_sch * (1 / (64 * (C_sch + 1))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 16 * (C_sch + 1) * (1 / (64 * (C_sch + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp; ring
  -- Choose initial quadratic proximity `δ_star` so `‖B_k‖, ‖B_k⁻¹‖ ≤ 2` for all `k`.
  set δ_star : ℝ := min (δ_pog / 4) (min (1 / 32) (1 / (16 * (C_hess + 1))))
  have hδ_pos : 0 < δ_star := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδ_pog : 2 * δ_star ≤ δ_pog := by linarith [min_le_left (δ_pog / 4) (min (1 / 32) (1 / (16 * (C_hess + 1))))]
  have hδ_32 : δ_star ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_hess : 4 * C_hess * δ_star ≤ 1 / 4 := by
    have h1 : δ_star ≤ 1 / (16 * (C_hess + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * C_hess * δ_star
        ≤ 4 * C_hess * (1 / (16 * (C_hess + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 4 * (C_hess + 1) * (1 / (16 * (C_hess + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp; ring
  -- The factor 2^α accounts for the distortion of each normalized chart.
  set η_0 : ℝ := min (1 / 4) (min (δ_star * s_star ^ 2 / (16 * C_comp))
    ((δ_star * s_star) ^ 2 / (1024 * Lam₂ * C_comp)))
  have hη₀_pos : 0 < η_0 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set η_star : ℝ := η_0 / (2 : ℝ) ^ α
  have hη_pos : 0 < η_star := by unfold η_star; positivity
  set C_q : ℝ := 4 / s_star ^ 2
  refine ⟨δ_star, η_star, s_star, C_q, hδ_pos, hη_pos, hs_pos, hs_le_q, by positivity, ?_⟩
  intro v g hv_conv hv_cd hv0 hgrad0 hMA hv_init hg_mod
  -- Helper: given `B : Ed ≃L[ℝ] Ed` with `det B = 1`, `‖B‖ ≤ 2`, `‖B.symm‖ ≤ 2`, `s^k ‖B‖ ≤ 1`,
  -- produce the next step `M` so `B ∘ M` improves the quadratic error from `δ_star / 2^k` to `δ_star / 2^{k+1}`.
  have hstep : ∀ (k : ℕ) (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))),
      LinearMap.det (B.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))) = 1 →
      ‖(B : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 →
      ‖(B.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 →
      (s_star ^ k) * ‖(B : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 1 →
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |v ((s_star ^ k) • B z) / (s_star ^ k) ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤
          δ_star * (1 / 2 : ℝ) ^ k) →
      ∃ M : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
        LinearMap.det (M.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1))) = 1 ∧
        ‖(M : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) -
          ContinuousLinearMap.id ℝ _‖ ≤ 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ∧
        ‖(M.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) -
          ContinuousLinearMap.id ℝ _‖ ≤ 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          |v ((s_star ^ (k + 1)) • (M.trans B) z) / (s_star ^ (k + 1)) ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤
            δ_star * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k B hdetB hB_le hBi_le hskB_le hvk_close
    set sk : ℝ := s_star ^ k
    have hsk_pos : 0 < sk := pow_pos hs_pos k
    set δk : ℝ := δ_star * (1 / 2 : ℝ) ^ k
    set ηk : ℝ := η_0 * (1 / 4 : ℝ) ^ k
    have hδk_pos : 0 < δk := by positivity
    have hηk_pos : 0 < ηk := by positivity
    have h14_le_12 : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hηk_le_half : ηk ≤ 1 / 2 := by
      have h1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : η_0 ≤ 1 / 4 := min_le_left _ _
      nlinarith
    have hCη_le : C_comp * ηk ≤ δk * s_star ^ 2 / 16 := by
      have h1 : η_0 ≤ δ_star * s_star ^ 2 / (16 * C_comp) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : C_comp * η_0 ≤ δ_star * s_star ^ 2 / 16 := by
        have := mul_le_mul_of_nonneg_left h1 hC_comp_pos.le
        rwa [show C_comp * (δ_star * s_star ^ 2 / (16 * C_comp)) = δ_star * s_star ^ 2 / 16 by
          field_simp [hC_comp_pos.ne']] at this
      calc C_comp * ηk = (C_comp * η_0) * (1 / 4 : ℝ) ^ k := by dsimp only [ηk]; ring
        _ ≤ (δ_star * s_star ^ 2 / 16) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul h2 h14_le_12 (by positivity) (by positivity)
        _ = δk * s_star ^ 2 / 16 := by dsimp only [δk]; ring
    have hCη_le_δk : C_comp * ηk ≤ δk := by
      have hs2 : s_star ^ 2 ≤ 1 := by nlinarith
      nlinarith
    let vk : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z => v (sk • B z) / sk ^ 2
    have hvk_conv : ConvexOn ℝ Set.univ vk := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have h1 := hv_conv.2 (mem_univ (sk • B x)) (mem_univ (sk • B y)) ha hb hab
      have hlin : sk • B (a • x + b • y) = a • (sk • B x) + b • (sk • B y) := by
        simp only [map_add, map_smul, smul_add, smul_smul]; congr 1 <;> ring_nf
      dsimp only [vk]; rw [hlin, smul_eq_mul, smul_eq_mul, div_le_iff₀ (sq_pos_of_pos hsk_pos)]
      simp only [smul_eq_mul] at h1
      have : (a * (v (sk • B x) / sk ^ 2) + b * (v (sk • B y) / sk ^ 2)) * sk ^ 2 =
          a * v (sk • B x) + b * v (sk • B y) := by field_simp [hsk_pos.ne']
      linarith
    have hvk_cont : Continuous vk :=
      (hv_cd.continuous.comp ((B.continuous).const_smul sk)).div_const (sk ^ 2)
    have hvk_nn : ∀ z, 0 ≤ vk z := fun z => by
      have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hv_conv
        (hv_cd.differentiable one_ne_zero 0) (y := sk • B z)
      rw [hgrad0, inner_zero_left, hv0, sub_zero] at h1
      exact div_nonneg h1 (sq_nonneg sk)
    have hvk0 : vk 0 = 0 := by simp [vk, hv0]
    have hvk_bnd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        0 ≤ vk z ∧ vk z ≤ 2 / 2 := fun z hz => by
      refine ⟨hvk_nn z, ?_⟩
      have hcl := (abs_le.mp (hvk_close z hz)).2
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    -- Compute Monge–Ampère bounds for `vk` on `ball 0 1`: `(1 - ηk) ≤ MA_{vk} ≤ (1 + ηk)`.
    let Taff : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      ((LinearEquiv.smulOfNeZero ℝ _ sk hsk_pos.ne').trans B.toLinearEquiv).toAffineEquiv
    have hTaff_apply : ∀ z, Taff z = sk • B z := fun z => by
      simp [Taff, map_smul]
    have hTaff_det : LinearMap.det (Taff.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))) = sk ^ (d + 1) := by
      have hlin : (Taff.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1))) =
          (B.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (d + 1))).comp (sk • LinearMap.id) := by
        refine LinearMap.ext fun z => ?_
        change B (sk • z) = B (sk • z)
        rfl
      rw [hlin, LinearMap.det_comp, hdetB, one_mul, LinearMap.det_smul, LinearMap.det_id,
        mul_one, finrank_euclideanSpace_fin]
    have hTaff_abs_det : |LinearMap.det (Taff.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1)))| = sk ^ (d + 1) := by
      rw [hTaff_det, abs_of_pos (pow_pos hsk_pos _)]
    have hg_Taff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        1 - ηk ≤ g (Taff z) ∧ g (Taff z) ≤ 1 + ηk := fun z hz => by
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hTz_norm : ‖Taff z‖ < 2 * sk := by
        rw [hTaff_apply, norm_smul, Real.norm_of_nonneg hsk_pos.le]
        calc sk * ‖B z‖ ≤ sk * (2 * ‖z‖) :=
              mul_le_mul_of_nonneg_left ((B.toContinuousLinearMap.le_opNorm z).trans
                (mul_le_mul_of_nonneg_right hB_le (norm_nonneg z))) hsk_pos.le
          _ < sk * 2 := by nlinarith
          _ = 2 * sk := by ring
      have hTz_ball : Taff z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
        rw [mem_ball_zero_iff, hTaff_apply, norm_smul, Real.norm_of_nonneg hsk_pos.le]
        calc sk * ‖B z‖ ≤ sk * (‖B.toContinuousLinearMap‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left (B.toContinuousLinearMap.le_opNorm z) hsk_pos.le
          _ = (sk * ‖B.toContinuousLinearMap‖) * ‖z‖ := by ring
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hskB_le (norm_nonneg z)
          _ < 1 := by linarith
      have h1 := hg_mod (Taff z) hTz_ball
      have hsk_mod : sk ^ α ≤ (1 / 4 : ℝ) ^ k := by
        rw [show sk = s_star ^ k from rfl, ← Real.rpow_natCast_mul hs_pos.le, mul_comm,
          Real.rpow_mul_natCast hs_pos.le]
        exact pow_le_pow_left₀ (by positivity) hs_mod k
      have h2 : η_star * ‖Taff z‖ ^ α ≤ ηk := by
        calc η_star * ‖Taff z‖ ^ α ≤ η_star * (2 * sk) ^ α :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hTz_norm.le ha.le) hη_pos.le
          _ = η_0 * sk ^ α := by
              rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hsk_pos.le, ← mul_assoc,
                show η_star * (2 : ℝ) ^ α = η_0 from div_mul_cancel₀ _ (by positivity)]
          _ ≤ ηk := mul_le_mul_of_nonneg_left hsk_mod hη₀_pos.le
      have h3 := abs_le.mp (h1.trans h2)
      exact ⟨by linarith, by linarith⟩
    have hMA_vk_apply : ∀ {s : Set (EuclideanSpace ℝ (Fin (d + 1)))}, MeasurableSet s →
        TauCeti.mongeAmpereMeasure volume (fun y => (vk y : EReal)) s =
        ENNReal.ofReal ((sk ^ (d + 1))⁻¹) * ∫⁻ w in Taff '' s, ENNReal.ofReal (g w) ∂volume := by
      intro s hs
      have hvk_eq : (fun y : EuclideanSpace ℝ (Fin (d + 1)) => (vk y : EReal)) =
          fun y => (((sk ^ 2)⁻¹ : ℝ) : EReal) * ((fun w => (v w : EReal)) ∘ Taff) y := funext fun y => by
        simp [vk, hTaff_apply, div_eq_inv_mul, EReal.coe_mul]
      rw [hvk_eq, TauCeti.mongeAmpereMeasure_mul_of_pos volume ((fun w => (v w : EReal)) ∘ Taff)
        (inv_pos.mpr (sq_pos_of_pos hsk_pos)),
        smul_apply, smul_eq_mul, TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ Taff hs,
        hTaff_abs_det, finrank_euclideanSpace_fin, hMA]
      have hTs_meas : MeasurableSet (Taff '' s) := by
        rw [show Taff '' s = Taff.symm ⁻¹' s from Taff.toEquiv.image_eq_preimage_symm s]
        exact hs.preimage (Taff.symm.continuous_of_finiteDimensional.measurable)
      rw [withDensity_apply _ hTs_meas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hpow : ((sk ^ 2)⁻¹) ^ (d + 1) * sk ^ (d + 1) = (sk ^ (d + 1))⁻¹ := by
        rw [inv_pow, ← pow_mul, show 2 * (d + 1) = (d + 1) + (d + 1) by omega, pow_add]
        field_simp [hsk_pos.ne']
      exact hpow
    have hvol_Taff : ∀ (s : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        volume (Taff '' s) = ENNReal.ofReal (sk ^ (d + 1)) * volume s := fun s => by
      rw [Measure.addHaar_image_affineEquiv volume Taff s, hTaff_abs_det]
    have hMA_low : (volume.restrict (Metric.ball 0 1)).withDensity
        (fun _ => ENNReal.ofReal ((1 - 1 * ηk) * 1)) ≤
        (TauCeti.mongeAmpereMeasure volume (fun y => (vk y : EReal))).restrict (Metric.ball 0 1) := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [withDensity_apply _ hs, Measure.restrict_apply hs, Measure.restrict_restrict hs,
        setLIntegral_const, hMA_vk_apply (hs.inter measurableSet_ball)]
      have hmeas_img : MeasurableSet (Taff '' (s ∩ Metric.ball 0 1)) := by
        rw [show Taff '' (s ∩ Metric.ball 0 1) = Taff.symm ⁻¹' (s ∩ Metric.ball 0 1) from
          Taff.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter measurableSet_ball).preimage (Taff.symm.continuous_of_finiteDimensional.measurable)
      have hint_ge : ENNReal.ofReal (1 - ηk) * volume (Taff '' (s ∩ Metric.ball 0 1)) ≤
          ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hmeas_img ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Taff z hz.2).1
      have hcancel : ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_pos hsk_pos _).ne', ENNReal.ofReal_one]
      calc ENNReal.ofReal ((1 - 1 * ηk) * 1) * volume (s ∩ Metric.ball 0 1)
          = ENNReal.ofReal (sk ^ (d + 1))⁻¹ * (ENNReal.ofReal (1 - ηk) *
              (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1))) := by
            simp only [one_mul, mul_one]
            calc ENNReal.ofReal (1 - ηk) * volume (s ∩ Metric.ball 0 1)
                = (ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1))) *
                    (ENNReal.ofReal (1 - ηk) * volume (s ∩ Metric.ball 0 1)) := by
                  rw [hcancel, one_mul]
              _ = ENNReal.ofReal (sk ^ (d + 1))⁻¹ * (ENNReal.ofReal (1 - ηk) *
                    (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1))) := by ring
        _ = ENNReal.ofReal (sk ^ (d + 1))⁻¹ * (ENNReal.ofReal (1 - ηk) *
              volume (Taff '' (s ∩ Metric.ball 0 1))) := by rw [hvol_Taff]
        _ ≤ ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
              ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume := by gcongr
    have hMA_high : (TauCeti.mongeAmpereMeasure volume (fun y => (vk y : EReal))).restrict
        (Metric.ball 0 1) ≤
        (volume.restrict (Metric.ball 0 1)).withDensity
          (fun _ => ENNReal.ofReal ((1 + 1 * ηk) * 1)) := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [withDensity_apply _ hs, Measure.restrict_apply hs, Measure.restrict_restrict hs,
        setLIntegral_const, hMA_vk_apply (hs.inter measurableSet_ball)]
      have hmeas_img : MeasurableSet (Taff '' (s ∩ Metric.ball 0 1)) := by
        rw [show Taff '' (s ∩ Metric.ball 0 1) = Taff.symm ⁻¹' (s ∩ Metric.ball 0 1) from
          Taff.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter measurableSet_ball).preimage (Taff.symm.continuous_of_finiteDimensional.measurable)
      have hint_le : ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume ≤
          ENNReal.ofReal (1 + ηk) * volume (Taff '' (s ∩ Metric.ball 0 1)) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hmeas_img ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Taff z hz.2).2
      have hcancel : ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_pos hsk_pos _).ne', ENNReal.ofReal_one]
      calc ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
            ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume
          ≤ ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
              (ENNReal.ofReal (1 + ηk) * volume (Taff '' (s ∩ Metric.ball 0 1))) := by gcongr
        _ = ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
              (ENNReal.ofReal (1 + ηk) * (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1))) := by
            rw [hvol_Taff]
        _ = ENNReal.ofReal ((1 + 1 * ηk) * 1) * volume (s ∩ Metric.ball 0 1) := by
            simp only [one_mul, mul_one]
            calc ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
                  (ENNReal.ofReal (1 + ηk) * (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1)))
                = (ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1))) *
                    (ENNReal.ofReal (1 + ηk) * volume (s ∩ Metric.ball 0 1)) := by ring
              _ = ENNReal.ofReal (1 + ηk) * volume (s ∩ Metric.ball 0 1) := by
                  rw [hcancel, one_mul]
    -- Construct smooth `h` solving `det D² h = 1` on `ball 0 1` within `C_comp * ηk` of `vk`.
    obtain ⟨h, hh_cd, hh_conv, hh_pd, hh_det, hh_close_raw⟩ :=
      PaperLib.MongeAmpere.exists_smooth_const_det_approx (m := d) (L := 2) (c := 1) (c_hi := 1)
        (R := 1) (r := ηk) (K_ratio := 1) (by norm_num) one_pos le_rfl hηk_pos
        (hηk_le_half.trans (by norm_num)) zero_le_one (by linarith) hvk_conv hvk_cont hvk_bnd
        hMA_low hMA_high
    have hh_close : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |h z - vk z| ≤ C_comp * ηk := hh_close_raw
    have hh_cd2 : ContDiffOn ℝ 2 h (Metric.ball 0 1) := hh_cd.of_le (by simp)
    have hh_quad_close : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |h z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ 2 * δk := fun z hz => by
      have h1 := hh_close z hz
      have h2 := hvk_close z (Metric.ball_subset_closedBall hz)
      have htri := abs_add_le (h z - vk z) (vk z - (1 / 2 : ℝ) * ‖z‖ ^ 2)
      rw [sub_add_sub_cancel] at htri
      linarith
    have h2δk_le_pog : 2 * δk ≤ δ_pog := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    obtain ⟨hh_hess_up, hA_close, hh_tay⟩ :=
      hSchTay (by positivity) h2δk_le_pog hh_cd hh_conv hh_pd hh_det hh_quad_close
    -- Bound `|h 0|` and `‖∇ h 0‖`.
    have hh0_abs : |h 0| ≤ C_comp * ηk := by
      simpa [hvk0] using hh_close 0 (mem_ball_self one_pos)
    have hgrad_h0 : ‖∇ h 0‖ ≤ δk * s_star / 16 := by
      by_cases hg0 : ∇ h 0 = 0
      · rw [hg0, norm_zero]; positivity
      · have hgn : 0 < ‖∇ h 0‖ := norm_pos_iff.mpr hg0
        set t : ℝ := Real.sqrt (4 * C_comp * ηk / Lam₂)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
        have ht_sq : t ^ 2 = 4 * C_comp * ηk / Lam₂ := Real.sq_sqrt (by positivity)
        have h4LC_le : 4 * Lam₂ * C_comp * ηk ≤ (δk * s_star / 16) ^ 2 := by
          have h1 : η_0 ≤ (δ_star * s_star) ^ 2 / (1024 * Lam₂ * C_comp) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have h2 : 4 * Lam₂ * C_comp * η_0 ≤ (δ_star * s_star / 16) ^ 2 := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * Lam₂ * C_comp)
            have heq : 4 * Lam₂ * C_comp * ((δ_star * s_star) ^ 2 / (1024 * Lam₂ * C_comp)) =
                (δ_star * s_star / 16) ^ 2 := by field_simp [hC_comp_pos.ne']; ring
            linarith
          calc 4 * Lam₂ * C_comp * ηk
              = (4 * Lam₂ * C_comp * η_0) * (1 / 4 : ℝ) ^ k := by dsimp only [ηk]; ring
            _ ≤ (δ_star * s_star / 16) ^ 2 * ((1 / 2 : ℝ) ^ k) ^ 2 := by
                have hsq14 : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                rw [hsq14]
                exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
            _ = (δk * s_star / 16) ^ 2 := by dsimp only [δk]; ring
        have ht_lt_ρ₀ : t < ρ₀ := by
          have hsq : t ^ 2 < ρ₀ ^ 2 := by
            rw [ht_sq]
            have h1 : 4 * C_comp * ηk / Lam₂ ≤ (δk * s_star / 16) ^ 2 / Lam₂ ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [h4LC_le]
            have h2 : (δk * s_star / 16) ^ 2 / Lam₂ ^ 2 ≤ (δk * s_star / 16) ^ 2 :=
              div_le_self (sq_nonneg _) (by nlinarith)
            have h3 : δk * s_star / 16 < ρ₀ := by
              have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have : δk ≤ 1 / 32 := by nlinarith
              nlinarith
            have hnn : 0 ≤ δk * s_star / 16 := by positivity
            nlinarith [h1, h2, h3, hnn]
          nlinarith
        set w : EuclideanSpace ℝ (Fin (d + 1)) := (-(t / ‖∇ h 0‖)) • ∇ h 0
        have hw_norm : ‖w‖ = t := by
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hgn.ne']
        have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀ := by
          rw [mem_ball_zero_iff, hw_norm]; exact ht_lt_ρ₀
        -- Second-order upper bound `h w ≤ h 0 + ⟪∇ h 0, w⟫ + (Lam₂ / 2) * ‖w‖²` along `[0, w]`.
        have hh_up : h w ≤ h 0 + ⟪∇ h 0, w⟫ + (Lam₂ / 2) * t ^ 2 := by
          let φ : ℝ → ℝ := fun τ =>
            (Lam₂ / 2) * τ ^ 2 * t ^ 2 - (h (τ • w) - h 0 - τ * ⟪∇ h 0, w⟫)
          have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, τ • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀ :=
            fun τ hτ => by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hτ.1, hw_norm]
              exact (mul_le_of_le_one_left ht_pos.le hτ.2).trans_lt ht_lt_ρ₀
          have hseg1 : ∀ τ ∈ Icc (0 : ℝ) 1, τ • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
            fun τ hτ => Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) (hseg τ hτ)
          have hφ_d1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ
              (Lam₂ * τ * t ^ 2 - (⟪∇ h (τ • w), w⟫ - ⟪∇ h 0, w⟫)) τ := fun τ hτ => by
            have hline : HasDerivAt (fun s : ℝ => s • w) w τ := by
              simpa using (hasDerivAt_id τ).smul_const w
            have hh_at := ((hh_cd.contDiffAt (isOpen_ball.mem_nhds (hseg1 τ hτ))).differentiableAt
              (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt τ hline
            rw [toDual_apply_apply] at hh_at
            have h1 : HasDerivAt (fun s : ℝ => (Lam₂ / 2) * s ^ 2 * t ^ 2) (Lam₂ * τ * t ^ 2) τ :=
              (((hasDerivAt_pow 2 τ).const_mul (Lam₂ / 2)).mul_const (t ^ 2)).congr_deriv (by ring)
            have h2 : HasDerivAt (fun s : ℝ => s * ⟪∇ h 0, w⟫) ⟪∇ h 0, w⟫ τ := by
              simpa using (hasDerivAt_id τ).mul_const ⟪∇ h 0, w⟫
            exact h1.sub ((hh_at.sub_const (h 0)).sub h2)
          have hφ_d1_nn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ Lam₂ * τ * t ^ 2 - (⟪∇ h (τ • w), w⟫ - ⟪∇ h 0, w⟫) := by
            intro τ hτ
            let ψ : ℝ → ℝ := fun s => Lam₂ * s * t ^ 2 - (⟪∇ h (s • w), w⟫ - ⟪∇ h 0, w⟫)
            have hψ_d : ∀ s ∈ Icc (0 : ℝ) τ, HasDerivAt ψ
                (Lam₂ * t ^ 2 - ⟪fderiv ℝ (∇ h) (s • w) w, w⟫) s := fun s hs => by
              have hs1 := hseg1 s ⟨hs.1, hs.2.trans hτ.2⟩
              have hline : HasDerivAt (fun r : ℝ => r • w) w s := by
                simpa using (hasDerivAt_id s).smul_const w
              have hg_diff : DifferentiableAt ℝ (∇ h) (s • w) :=
                ((toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.contDiffAt.comp (s • w)
                  ((hh_cd2.contDiffAt (isOpen_ball.mem_nhds hs1)).fderiv_right
                    (m := 1) (by norm_num))).differentiableAt one_ne_zero
              have hinner_d : HasDerivAt (fun r : ℝ => ⟪∇ h (r • w), w⟫)
                  ⟪fderiv ℝ (∇ h) (s • w) w, w⟫ s := by
                simpa using (hg_diff.hasFDerivAt.comp_hasDerivAt s hline).inner ℝ (hasDerivAt_const s w)
              have hlin_d : HasDerivAt (fun r : ℝ => Lam₂ * r * t ^ 2) (Lam₂ * t ^ 2) s := by
                have := ((hasDerivAt_id s).const_mul Lam₂).mul_const (t ^ 2)
                simpa using this
              exact hlin_d.sub (hinner_d.sub_const _)
            have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
              (fun s hs => (hψ_d s hs).continuousAt.continuousWithinAt)
              (fun s hs => (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
              fun s hs => by
                have hsI := interior_subset hs
                rw [(hψ_d s hsI).deriv]
                have := hh_hess_up (s • w) (hseg s ⟨hsI.1, hsI.2.trans hτ.2⟩) w
                rw [hw_norm] at this; linarith
            have h0τ := hmono (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1) hτ.1
            simpa [ψ] using h0τ
          have hφ_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun τ hτ => (hφ_d1 τ hτ).continuousAt.continuousWithinAt)
            (fun τ hτ => (hφ_d1 τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
            fun τ hτ => by rw [(hφ_d1 τ (interior_subset hτ)).deriv]; exact hφ_d1_nn τ (interior_subset hτ)
          have h01 := hφ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
          simp only [φ, zero_pow two_ne_zero, mul_zero, zero_mul, zero_smul, sub_self,
            one_pow, mul_one, one_smul] at h01
          linarith
        have hh_w_low : -C_comp * ηk ≤ h w := by
          have hw1 : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
            Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hw_ball
          have hcl := (abs_le.mp (hh_close w hw1)).1
          linarith [hvk_nn w]
        have hh_0_up : h 0 ≤ C_comp * ηk := (abs_le.mp hh0_abs).2
        have hinner_w : ⟪∇ h 0, w⟫ = -(t * ‖∇ h 0‖) := by
          dsimp only [w]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hgn.ne']
        have hmul_le : t * ‖∇ h 0‖ ≤ 4 * C_comp * ηk := by
          rw [hinner_w, ht_sq] at hh_up
          have : (Lam₂ / 2) * (4 * C_comp * ηk / Lam₂) = 2 * C_comp * ηk := by
            field_simp [(lt_of_lt_of_le zero_lt_one hLam₂_ge1).ne']; ring
          linarith
        have hsq_gn : ‖∇ h 0‖ ^ 2 ≤ 4 * Lam₂ * C_comp * ηk := by
          have h1 : (t * ‖∇ h 0‖) ^ 2 ≤ (4 * C_comp * ηk) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul_le 2
          rw [mul_pow, ht_sq] at h1
          have h2 : (4 * C_comp * ηk) * ‖∇ h 0‖ ^ 2 ≤ (4 * C_comp * ηk) * (4 * Lam₂ * C_comp * ηk) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Lam₂)
            have hL : Lam₂ * (4 * C_comp * ηk / Lam₂ * ‖∇ h 0‖ ^ 2) = (4 * C_comp * ηk) * ‖∇ h 0‖ ^ 2 := by
              field_simp [(lt_of_lt_of_le zero_lt_one hLam₂_ge1).ne']
            have hR : Lam₂ * (4 * C_comp * ηk) ^ 2 = (4 * C_comp * ηk) * (4 * Lam₂ * C_comp * ηk) := by ring
            linarith
          exact le_of_mul_le_mul_left h2 (by positivity)
        have hsq_final : ‖∇ h 0‖ ^ 2 ≤ (δk * s_star / 16) ^ 2 := hsq_gn.trans h4LC_le
        have hnn_rhs : 0 ≤ δk * s_star / 16 := by positivity
        nlinarith [norm_nonneg (∇ h 0), hnn_rhs]
    -- Build `M = (fderiv ℝ (∇ h) 0)⁻¹/²` via `exists_invSqrt_of_symm_posDef`.
    let A : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := fderiv ℝ (∇ h) 0
    have hA_symm : ∀ u w : EuclideanSpace ℝ (Fin (d + 1)), ⟪A u, w⟫ = ⟪u, A w⟫ := by
      have hcd2 : ContDiffAt ℝ 2 h 0 := hh_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hgrad1 : ContDiffAt ℝ 1 (∇ h) 0 :=
        (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.contDiffAt.comp 0
          (hcd2.fderiv_right (m := 1) (by norm_num))
      exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
        ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
        (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
    have hA_close_half : ‖A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : 2 * C_hess * δk ≤ 2 * C_hess * δ_star := by
        dsimp only [δk]
        have hnn : 0 ≤ 2 * C_hess * δ_star := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hnn]
      have h3 : ‖A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 * C_hess * δk := by
        linarith [hA_close]
      linarith
    have hA_quad : ∀ u : EuclideanSpace ℝ (Fin (d + 1)),
        (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪A u, u⟫ ∧ ⟪A u, u⟫ ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 := fun u => by
      let D_op : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
        A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))
      have hdiff : |⟪D_op u, u⟫| ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        calc |⟪D_op u, u⟫|
            ≤ ‖D_op u‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖D_op‖ * ‖u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (D_op.le_opNorm u) (norm_nonneg u)
          _ ≤ ((1 / 2 : ℝ) * ‖u‖) * ‖u‖ := by gcongr
          _ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by ring
      have heq : ⟪D_op u, u⟫ = ⟪A u, u⟫ - ‖u‖ ^ 2 := by
        simp [D_op, inner_sub_left]
      rw [heq, abs_le] at hdiff
      constructor <;> linarith
    obtain ⟨M, _, hAM, hdetM, _, _, hM_pert⟩ :=
      exists_invSqrt_of_symm_posDef (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
        hA_symm hA_quad (hh_det 0 (mem_ball_self one_pos))
    obtain ⟨hM_close, hMi_close⟩ := hM_pert hA_close_half
    have hM_le2 : ‖M.toContinuousLinearMap‖ ≤ 2 := by
      have h1 := norm_add_le (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
      rw [sub_add_cancel] at h1
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
    have hA_close' : ‖A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
        2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) := by
      dsimp only [A, δk] at hA_close ⊢; linarith
    refine ⟨M, hdetM, hM_close.trans hA_close', hMi_close.trans hA_close', fun z hz => ?_⟩
    set y : EuclideanSpace ℝ (Fin (d + 1)) := s_star • M z
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hy_norm : ‖y‖ ≤ 2 * s_star := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s_star * ‖M z‖ ≤ s_star * (2 * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((M.toContinuousLinearMap.le_opNorm z).trans
              (mul_le_mul_of_nonneg_right hM_le2 (norm_nonneg z))) hs_pos.le
        _ ≤ s_star * 2 := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        _ = 2 * s_star := by ring
    have hy_ρ : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (ρ₀ / 2) := by
      rw [mem_closedBall_zero_iff]; linarith [hs_le_ρ]
    have hy_1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.closedBall_subset_ball (by linarith [hρ₀_le]) hy_ρ
    have hnext_eq : v ((s_star ^ (k + 1)) • (M.trans B) z) / (s_star ^ (k + 1)) ^ 2 =
        vk y / s_star ^ 2 := by
      dsimp only [vk, y, sk]
      rw [pow_succ, mul_pow, ← div_div]
      congr 2
      rw [ContinuousLinearEquiv.trans_apply, map_smul, smul_smul, mul_comm]
    rw [hnext_eq]
    have hquad_y : (1 / 2 : ℝ) * ⟪A y, y⟫ = (1 / 2 : ℝ) * s_star ^ 2 * ‖z‖ ^ 2 := by
      dsimp only [y]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, hAM z]; ring
    have hsplit : vk y / s_star ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 =
        ((vk y - h y) + (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)) +
          h 0 + ⟪∇ h 0, y⟫) / s_star ^ 2 := by
      rw [hquad_y]; field_simp [hs_pos.ne']; ring
    rw [hsplit, abs_div, abs_of_pos (sq_pos_of_pos hs_pos), div_le_iff₀ (sq_pos_of_pos hs_pos)]
    have ht1 : |vk y - h y| ≤ δk * s_star ^ 2 / 16 := by
      rw [abs_sub_comm]; exact (hh_close y hy_1).trans hCη_le
    have ht2 : |h 0| ≤ δk * s_star ^ 2 / 16 := hh0_abs.trans hCη_le
    have ht3 : |⟪∇ h 0, y⟫| ≤ δk * s_star ^ 2 / 8 := by
      calc |⟪∇ h 0, y⟫| ≤ ‖∇ h 0‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ ≤ (δk * s_star / 16) * (2 * s_star) :=
            mul_le_mul hgrad_h0 hy_norm (norm_nonneg y) (by positivity)
        _ = δk * s_star ^ 2 / 8 := by ring
    have ht4 : |h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)| ≤ δk * s_star ^ 2 / 4 := by
      have h1 := hh_tay y hy_ρ
      have hpow : ‖y‖ ^ (5 / 2 : ℝ) ≤ (2 * s_star) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg y) hy_norm (by norm_num)
      have h25 : (2 * s_star) ^ (5 / 2 : ℝ) = (4 * Real.sqrt 2 * Real.sqrt s_star) * s_star ^ 2 := by
        rw [Real.mul_rpow (by norm_num) hs_pos.le]
        have h2a : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos,
            Real.rpow_two, ← Real.sqrt_eq_rpow]; norm_num
        have h2b : s_star ^ (5 / 2 : ℝ) = s_star ^ 2 * Real.sqrt s_star := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hs_pos,
            Real.rpow_two, ← Real.sqrt_eq_rpow]
        rw [h2a, h2b]; ring
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at this
      calc |h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)|
          ≤ C_sch * (2 * δk) * ‖y‖ ^ (5 / 2 : ℝ) := h1
        _ ≤ C_sch * (2 * δk) * ((4 * Real.sqrt 2 * Real.sqrt s_star) * s_star ^ 2) := by
            rw [← h25]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C_sch * (2 * δk) * ((4 * 2 * Real.sqrt s_star) * s_star ^ 2) := by
            gcongr
        _ = (16 * C_sch * Real.sqrt s_star) * (δk * s_star ^ 2) := by ring
        _ ≤ (1 / 4 : ℝ) * (δk * s_star ^ 2) :=
            mul_le_mul_of_nonneg_right hs_sch (by positivity)
        _ = δk * s_star ^ 2 / 4 := by ring
    have htri1 := abs_add_le ((vk y - h y) + (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)) + h 0) ⟪∇ h 0, y⟫
    have htri2 := abs_add_le ((vk y - h y) + (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫))) (h 0)
    have htri3 := abs_add_le (vk y - h y) (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫))
    have hδk1 : δ_star * (1 / 2 : ℝ) ^ (k + 1) * s_star ^ 2 = (1 / 2 : ℝ) * δk * s_star ^ 2 := by
      dsimp only [δk]; rw [pow_succ]; ring
    linarith
  -- Construct the sequence `(B_k)` inductively maintaining `‖B_k‖, ‖B_k⁻¹‖ ≤ 2 - (1/2)^k`!
  have hseq : ∀ k : ℕ, ∃ B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      LinearMap.det (B.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))) = 1 ∧
      ‖(B : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
        2 - (1 / 2 : ℝ) ^ k ∧
      ‖(B.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
        2 - (1 / 2 : ℝ) ^ k ∧
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |v ((s_star ^ k) • B z) / (s_star ^ k) ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤
          δ_star * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1))),
        by change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1))) = 1; exact LinearMap.det_id, ?_, ?_, fun z hz => ?_⟩
      · simp only [pow_zero, ContinuousLinearEquiv.coe_refl]
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      · simp only [pow_zero, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      · simpa using hv_init z hz
    | succ k ih =>
      obtain ⟨B, hdetB, hB_le, hBi_le, hvk_close⟩ := ih
      have hB_le2 : ‖B.toContinuousLinearMap‖ ≤ 2 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      have hBi_le2 : ‖B.symm.toContinuousLinearMap‖ ≤ 2 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      have hskB_le : (s_star ^ k) * ‖B.toContinuousLinearMap‖ ≤ 1 := by
        cases k with
        | zero => simp only [pow_zero, one_mul] at hB_le ⊢; linarith
        | succ k' =>
          have h1 : s_star ^ (k' + 1) ≤ 1 / 4 := by
            rw [pow_succ]
            have hle1 : s_star ^ k' ≤ 1 := pow_le_one₀ hs_pos.le (hs_le_q.trans (by norm_num))
            exact (mul_le_mul_of_nonneg_right hle1 hs_pos.le).trans (by rw [one_mul]; exact hs_le_q)
          calc s_star ^ (k' + 1) * ‖B.toContinuousLinearMap‖
              ≤ (1 / 4 : ℝ) * 2 := mul_le_mul h1 hB_le2 (norm_nonneg _) (by norm_num)
            _ ≤ 1 := by norm_num
      obtain ⟨M, hdetM, hM_close, hMi_close, hnext⟩ :=
        hstep k B hdetB hB_le2 hBi_le2 hskB_le hvk_close
      have hM_norm : ‖M.toContinuousLinearMap‖ ≤ 1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have htri := norm_add_le
          (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
        rw [sub_add_cancel] at htri
        have h1 : 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) k)
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      have hMi_norm : ‖M.symm.toContinuousLinearMap‖ ≤ 1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have htri := norm_add_le
          (M.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
        rw [sub_add_cancel] at htri
        have h1 : 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) k)
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      have hprod_step : (2 - (1 / 2 : ℝ) ^ k) * (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) ≤
          2 - (1 / 2 : ℝ) ^ (k + 1) := by
        have hnn : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
        have hring : (2 - (1 / 2 : ℝ) ^ k) * (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) =
            2 - (1 / 2 : ℝ) ^ (k + 1) - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k - (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [pow_succ]; ring
        rw [hring]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      refine ⟨M.trans B, ?_, ?_, ?_, hnext⟩
      · change LinearMap.det (B.toLinearEquiv.toLinearMap.comp M.toLinearEquiv.toLinearMap) = 1
        rw [LinearMap.det_comp, hdetB, hdetM, mul_one]
      · have hcomp : (M.trans B).toContinuousLinearMap =
            B.toContinuousLinearMap.comp M.toContinuousLinearMap := by
          ext x; simp
        rw [hcomp]
        calc ‖B.toContinuousLinearMap.comp M.toContinuousLinearMap‖
            ≤ ‖B.toContinuousLinearMap‖ * ‖M.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ k) * (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul hB_le hM_norm (norm_nonneg _)
                (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)])
          _ ≤ 2 - (1 / 2 : ℝ) ^ (k + 1) := hprod_step
      · have hsym : (M.trans B).symm.toContinuousLinearMap =
            M.symm.toContinuousLinearMap.comp B.symm.toContinuousLinearMap := by
          ext x; simp
        rw [hsym]
        calc ‖M.symm.toContinuousLinearMap.comp B.symm.toContinuousLinearMap‖
            ≤ ‖M.symm.toContinuousLinearMap‖ * ‖B.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) * (2 - (1 / 2 : ℝ) ^ k) :=
              mul_le_mul hMi_norm hBi_le (norm_nonneg _) (by positivity)
          _ ≤ 2 - (1 / 2 : ℝ) ^ (k + 1) := by linarith
  -- Extract the quadratic upper bound `v y ≤ C_q * ‖y‖²` for every `y ∈ closedBall 0 (s_star / 2)`.
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0; simp [hv0]
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_le : ‖y‖ ≤ s_star / 2 := mem_closedBall_zero_iff.mp hy
    have htend0 : Tendsto (fun k : ℕ => s_star ^ k / 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs_pos.le (hs_le_q.trans_lt (by norm_num))).div_const 2
    have hex : ∃ N : ℕ, s_star ^ N / 2 < ‖y‖ := (htend0.eventually (gt_mem_nhds hyn)).exists
    let N := Nat.find hex
    have hN_lt : s_star ^ N / 2 < ‖y‖ := Nat.find_spec hex
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, pow_zero] at hN_lt; linarith
    set k : ℕ := N - 1
    have hle_k : ‖y‖ ≤ s_star ^ k / 2 := not_lt.1 (Nat.find_min hex (Nat.sub_lt hN_pos one_pos))
    have hgt_k1 : s_star ^ (k + 1) / 2 < ‖y‖ := by rwa [show k + 1 = N from Nat.sub_add_cancel hN_pos]
    obtain ⟨B, _, _, hBi_le, hvk_close⟩ := hseq k
    have hBi_le2 : ‖B.symm.toContinuousLinearMap‖ ≤ 2 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    set z : EuclideanSpace ℝ (Fin (d + 1)) := (s_star ^ k)⁻¹ • B.symm y
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_closedBall_zero_iff]
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs_pos.le k))]
      calc (s_star ^ k)⁻¹ * ‖B.symm y‖
          ≤ (s_star ^ k)⁻¹ * (2 * ‖y‖) :=
            mul_le_mul_of_nonneg_left ((B.symm.toContinuousLinearMap.le_opNorm y).trans
              (mul_le_mul_of_nonneg_right hBi_le2 (norm_nonneg y)))
              (inv_nonneg.mpr (pow_nonneg hs_pos.le k))
        _ ≤ (s_star ^ k)⁻¹ * (2 * (s_star ^ k / 2)) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (pow_nonneg hs_pos.le k))
        _ = 1 := by field_simp [(pow_pos hs_pos k).ne']
    have hBy : (s_star ^ k) • B z = y := by
      dsimp only [z]
      rw [map_smul, smul_smul, mul_inv_cancel₀ (pow_pos hs_pos k).ne', one_smul,
        ContinuousLinearEquiv.apply_symm_apply]
    have hcl := (abs_le.mp (hvk_close z hz_ball)).2
    rw [hBy] at hcl
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_ball
    have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hvy_le : v y / (s_star ^ k) ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hvy_le2 : v y ≤ (s_star ^ k) ^ 2 := by
      simpa using (div_le_iff₀ (sq_pos_of_pos (pow_pos hs_pos k))).mp hvy_le
    have hsk_le_y : s_star ^ k ≤ 2 / s_star * ‖y‖ := by
      rw [pow_succ] at hgt_k1
      have : s_star ^ k * s_star < 2 * ‖y‖ := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]; linarith
    have hsk_sq : (s_star ^ k) ^ 2 ≤ (2 / s_star * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hs_pos.le k) hsk_le_y 2
    have hC_eq : (2 / s_star * ‖y‖) ^ 2 = C_q * ‖y‖ ^ 2 := by dsimp only [C_q]; ring
    linarith

end GaussFlow.Holder
