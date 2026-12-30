/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images.
https://github.com/mohammadivaki/curvature-image-iterations/blob/1b98da54faa2e9d545f0d114d457b7cb0e9ab8da/CurvatureImageIterations/ConvexGeometry/BusemannAndDivergence.lean
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import CurvatureImageIterations.ConvexGeometry.BusemannAndDivergence

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxSynthPendingDepth 3

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-- Supporting unit normal at a point `x₀ ∉ interior M` of a convex body `M` with nonempty
interior: there exists `u₀ ∈ 𝕊ⁿ⁻¹` with `∀ y ∈ M, ⟪y - x₀, u₀⟫ ≤ 0` and
`∀ y ∈ interior M, ⟪y - x₀, u₀⟫ < 0`. -/
theorem exists_supportingNormal_of_not_mem_interior {n : ℕ} {M : ConvexBody (E n)}
    (hMint : (interior (M : Set (E n))).Nonempty) {x₀ : E n}
    (hx₀_not : x₀ ∉ interior (M : Set (E n))) :
    ∃ u₀ : Sphere n,
      (∀ y ∈ M, ⟪y - x₀, u₀.1⟫ ≤ 0) ∧
      (∀ y ∈ interior (M : Set (E n)), ⟪y - x₀, u₀.1⟫ < 0) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point M.convex.interior isOpen_interior hx₀_not
  let v : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
  have hv_apply : ∀ y : E n, ⟪v, y⟫ = f y := fun y => by simp [v]
  have hv_lt : ∀ y ∈ interior (M : Set (E n)), ⟪y - x₀, v⟫ < 0 := by
    intro y hy
    rw [inner_sub_left, real_inner_comm v y, real_inner_comm v x₀, hv_apply, hv_apply]
    linarith [hf y hy]
  obtain ⟨q, hq⟩ := hMint
  have hv_ne : v ≠ 0 := by
    intro h0
    have := hv_lt q hq
    simp [h0] at this
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u₀ : Sphere n := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
  have hu₀_lt : ∀ y ∈ interior (M : Set (E n)), ⟪y - x₀, u₀.1⟫ < 0 := by
    intro y hy
    change ⟪y - x₀, ‖v‖⁻¹ • v⟫ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) (hv_lt y hy)
  have hu₀_le : ∀ y ∈ M, ⟪y - x₀, u₀.1⟫ ≤ 0 := by
    intro y hy
    have hcl : (M : Set (E n)) = closure (interior (M : Set (E n))) := by
      rw [M.convex.closure_interior_eq_closure_of_nonempty_interior ⟨q, hq⟩, M.isClosed.closure_eq]
    change y ∈ (M : Set (E n)) at hy
    rw [hcl] at hy
    have hclosed : IsClosed {z : E n | ⟪z - x₀, u₀.1⟫ ≤ 0} :=
      isClosed_le (Continuous.inner (𝕜 := ℝ) (continuous_id.sub continuous_const) continuous_const)
        continuous_const
    exact closure_minimal (fun z hz => (hu₀_lt z hz).le) hclosed hy
  exact ⟨u₀, hu₀_le, hu₀_lt⟩

/-! ### Divergence of the critical singular spherical integral (`2 ≤ n`) -/

private lemma lintegral_inv_Ioo_eq_top :
    ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ∂volume = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  let a : ℝ := (1 / 8 : ℝ) * Real.exp (-((M : ℝ) + 1))
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.exp_pos _)
  have ha_lt : a < 1 / 8 := by
    have hexp : Real.exp (-((M : ℝ) + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [M.coe_nonneg])
    dsimp [a]; nlinarith
  have hsub : Set.Ioc a (1 / 8) ⊆ Set.Ioo (0 : ℝ) (1 / 4) := fun x hx =>
    ⟨ha_pos.trans hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hlog : ∫ x in a..(1 / 8 : ℝ), x⁻¹ = (M : ℝ) + 1 := by
    rw [integral_inv_of_pos ha_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hdiv : (1 / 8 : ℝ) / a = Real.exp ((M : ℝ) + 1) := by
      dsimp [a]
      rw [div_mul_eq_div_div, div_self (by norm_num : (1 / 8 : ℝ) ≠ 0),
        one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp]
  have hint_eq : ∫ x in Set.Ioc a (1 / 8), x⁻¹ ∂volume = (M : ℝ) + 1 := by
    rw [← intervalIntegral.integral_of_le ha_lt.le, hlog]
  have hint_int : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc a (1 / 8)) volume :=
    (ContinuousOn.inv₀ continuousOn_id fun x (hx : x ∈ Set.Icc a (1 / 8)) =>
      (ha_pos.trans_le hx.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hofReal : ENNReal.ofReal ((M : ℝ) + 1) =
      ∫⁻ x in Set.Ioc a (1 / 8), ENNReal.ofReal x⁻¹ ∂volume := by
    rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr (ha_pos.trans hx.1).le
  calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((M : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ x in Set.Ioc a (1 / 8), ENNReal.ofReal x⁻¹ ∂volume := hofReal
    _ ≤ ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ∂volume :=
        lintegral_mono_set hsub

/-- For `2 ≤ n` and any `u₀ ∈ 𝕊ⁿ⁻¹`,
`∫⁻ u : 𝕊ⁿ⁻¹, (ENNReal.ofReal ‖u - u₀‖) ^ (-(n - 1 : ℝ)) ∂(sphereMeasure n) = ⊤`. -/
theorem lintegral_norm_sub_rpow_eq_top {n : ℕ} (hn2 : 2 ≤ n) (u₀ : Sphere n) :
    ∫⁻ u : Sphere n,
      (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) = ⊤ := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have : Nontrivial (E n) := nontrivial_E_of_pos hn0
  have hu₀_norm : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  -- Step 1: On `W = (ℝ ∙ u₀.1)ᗮ` (dimension `d = n - 1 ≥ 1`),
  -- `∫⁻ w in ball 0 (1/4), (ofReal ‖w‖)^{-d} = ⊤`.
  let W := (ℝ ∙ u₀.1)ᗮ
  have hfin_span : Module.finrank ℝ (ℝ ∙ u₀.1) = 1 := by
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu₀_norm]; norm_num))]
  have hfin_W : Module.finrank ℝ W = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀.1)
    rw [hfin_span, finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (ℝ ∙ u₀.1)ᗮ = n - 1
    omega
  have hW_nontriv : Nontrivial W := by
    rw [← Module.finrank_pos_iff (R := ℝ), hfin_W]; omega
  have hW_inf : ∫⁻ w in Metric.ball (0 : W) (1 / 4),
      (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(volume : Measure W) = ⊤ := by
    let eW := homeomorphUnitSphereProd W
    let hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure W)
    let F : Metric.sphere (0 : W) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
      fun p => Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
        (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) p.2
    have hF_meas : Measurable F :=
      (((ENNReal.measurable_ofReal.comp continuous_subtypeVal.measurable).pow_const _).indicator
        (isOpen_lt continuous_subtypeVal continuous_const).measurableSet).comp measurable_snd
    -- Step 1a: Rewrite `∫⁻ w in ball 0 (1/4)` as `∫⁻ p, F p` via `homeomorphUnitSphereProd W`.
    have hball_eq : ∫⁻ w in Metric.ball (0 : W) (1 / 4),
        (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(volume : Measure W) =
        ∫⁻ p, F p ∂((Measure.toSphere (volume : Measure W)).prod
          (Measure.volumeIoiPow (Module.finrank ℝ W - 1))) := by
      rw [← hmp.lintegral_comp_emb eW.measurableEmbedding F]
      have hcomp_eq : ∀ w : ({(0 : W)}ᶜ : Set W),
          F (eW w) = Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w.1 := by
        intro w
        dsimp only [F]
        have h2 : (eW w).2.1 = ‖w.1‖ := homeomorphUnitSphereProd_apply_snd_coe W w
        by_cases hlt : ‖w.1‖ < 1 / 4
        · have hm1 : (eW w).2 ∈ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := by
            change (eW w).2.1 < 1 / 4; rwa [h2]
          have hm2 : w.1 ∈ Metric.ball (0 : W) (1 / 4) := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, h2]
        · have hm1 : (eW w).2 ∉ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := by
            change ¬ ((eW w).2.1 < 1 / 4); rwa [h2]
          have hm2 : w.1 ∉ Metric.ball (0 : W) (1 / 4) := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      have hcongr_w : ∫⁻ w : ({(0 : W)}ᶜ : Set W), F (eW w) ∂(Measure.comap Subtype.val (volume : Measure W)) =
          ∫⁻ w : ({(0 : W)}ᶜ : Set W), Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w.1
            ∂(Measure.comap Subtype.val (volume : Measure W)) := lintegral_congr hcomp_eq
      rw [hcongr_w, lintegral_subtype_comap (measurableSet_singleton (0 : W)).compl]
      have hdiff : ∫⁻ w in ({(0 : W)}ᶜ : Set W),
          Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w ∂(volume : Measure W) =
          ∫⁻ w : W, Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w ∂(volume : Measure W) := by
        have hae : (({(0 : W)}ᶜ : Set W) : Set W) =ᵐ[volume] Set.univ :=
          ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
        rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
      rw [hdiff, lintegral_indicator Metric.isOpen_ball.measurableSet]
    rw [hball_eq, lintegral_prod F hF_meas.aemeasurable]
    simp only [F, lintegral_const]
    -- Step 1b: Evaluate the radial integral `= ∫⁻ x in Ioo 0 (1/4), ofReal x⁻¹ = ⊤`.
    have hrad : ∫⁻ r : Set.Ioi (0 : ℝ),
        Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
          (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) r
        ∂(Measure.volumeIoiPow (Module.finrank ℝ W - 1)) = ⊤ := by
      have hdens_meas : Measurable (fun r : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal (r.1 ^ (Module.finrank ℝ W - 1))) :=
        (continuous_subtypeVal.pow _).measurable.ennreal_ofReal
      have hfn_meas : Measurable (Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
          (fun r : Set.Ioi (0 : ℝ) => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ)))) :=
        (continuous_subtypeVal.measurable.ennreal_ofReal.pow_const _).indicator
          (isOpen_lt continuous_subtypeVal continuous_const).measurableSet
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hfn_meas]
      have hintegrand : ∀ r : Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r.1 ^ (Module.finrank ℝ W - 1)) *
            Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
              (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) r =
          Set.indicator (Set.Ioo (0 : ℝ) (1 / 4)) (fun x : ℝ => ENNReal.ofReal x⁻¹) r.1 := by
        intro r
        have hr : 0 < r.1 := r.2
        by_cases hlt : r.1 < 1 / 4
        · have hmem1 : r ∈ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := hlt
          have hmem2 : r.1 ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hr, hlt⟩
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2,
            ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
          congr 1
          rw [← Real.rpow_natCast r.1 (Module.finrank ℝ W - 1), ← Real.rpow_add hr, hfin_W]
          have hexp : ((n - 1 - 1 : ℕ) : ℝ) + -((n - 1 : ℕ) : ℝ) = -1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub hn1]
            push_cast; ring
          rw [hexp, Real.rpow_neg_one]
        · have hmem1 : r ∉ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := hlt
          have hmem2 : r.1 ∉ Set.Ioo (0 : ℝ) (1 / 4) := fun h => hlt h.2
          rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, mul_zero]
      have hcongr_r : ∫⁻ r : Set.Ioi (0 : ℝ),
            (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (Module.finrank ℝ W - 1))) r *
            Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
              (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) r
            ∂(Measure.comap Subtype.val volume) =
          ∫⁻ r : Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioo (0 : ℝ) (1 / 4)) (fun x : ℝ => ENNReal.ofReal x⁻¹) r.1
            ∂(Measure.comap Subtype.val volume) := lintegral_congr hintegrand
      simp only [Pi.mul_apply]
      rw [hcongr_r, lintegral_subtype_comap measurableSet_Ioi, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
      exact lintegral_inv_Ioo_eq_top
    rw [hrad]
    have hsph_pos : (Measure.toSphere (volume : Measure W)) Set.univ ≠ 0 := by
      have hball : 0 < (volume : Measure W) (Metric.ball (0 : W) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      rw [Measure.toSphere_apply_univ]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hball.ne'
    exact ENNReal.top_mul hsph_pos
  -- Step 2: Integrate `H(y) = ‖‖y‖⁻¹ • y - u₀‖^{-(n-1)}` on the annulus `1/2 < ‖y‖ < 1`.
  let annE : Set (E n) := {y : E n | 1 / 2 < ‖y‖} ∩ {y : E n | ‖y‖ < 1}
  let H : E n → ℝ≥0∞ := fun y =>
    Set.indicator annE
      (fun y => (ENNReal.ofReal ‖‖y‖⁻¹ • y - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) y
  have hH_meas : Measurable H := by
    have hset : MeasurableSet annE :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    refine Measurable.indicator ?_ hset
    exact ((((continuous_norm.measurable.inv.smul measurable_id).sub measurable_const).norm).ennreal_ofReal).pow_const _
  -- Step 2a: Lower bound `∫⁻ y, H y ∂volume = ⊤` via `TauCeti.lintegral_eq_lintegral_lintegral_line`.
  have hH_top : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) = ⊤ := by
    rw [TauCeti.lintegral_eq_lintegral_lintegral_line u₀.1 hu₀_norm hH_meas.aemeasurable]
    -- Restrict to `w ∈ ball 0 (1/4)` and `t ∈ Ioo (1/2) (3/4)`.
    let c₄ : ℝ≥0∞ := (ENNReal.ofReal 4) ^ (-((n - 1 : ℕ) : ℝ))
    have hc₄_pos : c₄ ≠ 0 := by
      dsimp [c₄]
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    have hpt : ∀ w : W,
        Set.indicator (Metric.ball (0 : W) (1 / 4))
          (fun w : W => ENNReal.ofReal (1 / 4) * c₄ *
            (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))) w ≤
        ∫⁻ t : ℝ, H ((w : E n) + t • u₀.1) ∂volume := by
      intro w
      by_cases hw : w ∈ Metric.ball (0 : W) (1 / 4)
      · rw [Set.indicator_of_mem hw]
        have hw_norm : ‖(w : E n)‖ < 1 / 4 := by
          simpa [Metric.mem_ball, dist_zero_right] using hw
        have hworth : ⟪(w : E n), u₀.1⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
        have hstep : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
            c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ≤ H ((w : E n) + t • u₀.1) := by
          intro t ht
          set y : E n := (w : E n) + t • u₀.1
          have hy_sq : ‖y‖ ^ 2 = ‖(w : E n)‖ ^ 2 + t ^ 2 := by
            rw [norm_add_sq_real, real_inner_smul_right, hworth, mul_zero, mul_zero, add_zero,
              norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hu₀_norm, mul_one]
          have hy_ge_t : t ≤ ‖y‖ := by
            have h1 : t ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖(w : E n)‖]
            nlinarith [norm_nonneg y, ht.1]
          have hy_gt_half : 1 / 2 < ‖y‖ := ht.1.trans_le hy_ge_t
          have hy_lt_one : ‖y‖ < 1 := by
            have h1 : ‖y‖ ^ 2 < 1 ^ 2 := by nlinarith [ht.1, ht.2, hw_norm, norm_nonneg (w : E n)]
            nlinarith [norm_nonneg y]
          have hy_le_add : ‖y‖ ≤ t + ‖(w : E n)‖ := by
            calc ‖y‖ ≤ ‖(w : E n)‖ + ‖t • u₀.1‖ := norm_add_le _ _
              _ = ‖(w : E n)‖ + t := by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hu₀_norm, mul_one]
              _ = t + ‖(w : E n)‖ := add_comm _ _
          have hdir : ‖‖y‖⁻¹ • y - u₀.1‖ ≤ 4 * ‖(w : E n)‖ := by
            have hy_pos : 0 < ‖y‖ := by linarith
            have hrew : ‖y‖⁻¹ • y - u₀.1 = ‖y‖⁻¹ • (y - ‖y‖ • u₀.1) := by
              rw [smul_sub, smul_smul, inv_mul_cancel₀ hy_pos.ne', one_smul]
            rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
            have hnum : ‖y - ‖y‖ • u₀.1‖ ≤ 2 * ‖(w : E n)‖ := by
              have hsub : y - ‖y‖ • u₀.1 = (w : E n) + (t - ‖y‖) • u₀.1 := by
                dsimp [y]; rw [sub_smul]; abel
              rw [hsub]
              calc ‖(w : E n) + (t - ‖y‖) • u₀.1‖
                  ≤ ‖(w : E n)‖ + ‖(t - ‖y‖) • u₀.1‖ := norm_add_le _ _
                _ = ‖(w : E n)‖ + |t - ‖y‖| := by
                    rw [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one]
                _ ≤ ‖(w : E n)‖ + ‖(w : E n)‖ := by
                    have habs : |t - ‖y‖| ≤ ‖(w : E n)‖ := abs_le.mpr ⟨by linarith, by linarith⟩
                    linarith
                _ = 2 * ‖(w : E n)‖ := by ring
            have hinv : ‖y‖⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ hy_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            calc ‖y‖⁻¹ * ‖y - ‖y‖ • u₀.1‖
                ≤ 2 * (2 * ‖(w : E n)‖) :=
                  mul_le_mul hinv hnum (norm_nonneg _) (by norm_num)
              _ = 4 * ‖(w : E n)‖ := by ring
          have hy_mem : y ∈ annE := ⟨hy_gt_half, hy_lt_one⟩
          dsimp only [H]
          rw [Set.indicator_of_mem hy_mem]
          have hmul : ENNReal.ofReal (4 * ‖(w : E n)‖) = ENNReal.ofReal 4 * ENNReal.ofReal ‖w‖ :=
            ENNReal.ofReal_mul (by norm_num)
          calc c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))
              = (ENNReal.ofReal 4 * ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) := by
                rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
            _ = (ENNReal.ofReal (4 * ‖(w : E n)‖)) ^ (-((n - 1 : ℕ) : ℝ)) := by rw [← hmul]
            _ ≤ (ENNReal.ofReal ‖‖y‖⁻¹ • y - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) :=
                ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hdir)
                  (neg_nonpos.mpr (Nat.cast_nonneg _))
        calc ENNReal.ofReal (1 / 4) * c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))
            = (c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))) *
                volume (Set.Ioo (1 / 2 : ℝ) (3 / 4)) := by
              rw [Real.volume_Ioo, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num]; ring
          _ = ∫⁻ _ in Set.Ioo (1 / 2 : ℝ) (3 / 4),
                c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂volume :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ t in Set.Ioo (1 / 2 : ℝ) (3 / 4), H ((w : E n) + t • u₀.1) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo hstep
          _ ≤ ∫⁻ t : ℝ, H ((w : E n) + t • u₀.1) ∂volume :=
              setLIntegral_le_lintegral _ _
      · rw [Set.indicator_of_notMem hw]; exact bot_le
    have hlow : ∫⁻ w : W, Set.indicator (Metric.ball (0 : W) (1 / 4))
          (fun w : W => ENNReal.ofReal (1 / 4) * c₄ *
            (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))) w ∂(volume : Measure W) = ⊤ := by
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
        lintegral_const_mul _ (continuous_norm.measurable.ennreal_ofReal.pow_const _), hW_inf]
      exact ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hc₄_pos)
    exact top_unique (hlow ▸ lintegral_mono hpt)
  -- Step 2b: Factor `∫⁻ y, H y ∂volume = (∫⁻ u, ‖u - u₀‖^{-(n-1)} dσ) * (finite radial mass)`.
  let eE := homeomorphUnitSphereProd (E n)
  let hmpE := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E n))
  let annI : Set (Set.Ioi (0 : ℝ)) :=
    {r : Set.Ioi (0 : ℝ) | 1 / 2 < r.1} ∩ {r : Set.Ioi (0 : ℝ) | r.1 < 1}
  have hannI_meas : MeasurableSet annI :=
    (isOpen_lt continuous_const continuous_subtypeVal).measurableSet.inter
      (isOpen_lt continuous_subtypeVal continuous_const).measurableSet
  let G : Sphere n × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal ‖p.1.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) *
      Set.indicator annI (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞) p.2
  have hG1_meas : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) :=
    ((continuous_subtypeVal.sub continuous_const).norm.measurable.ennreal_ofReal).pow_const _
  have hG_meas : Measurable G :=
    (hG1_meas.comp measurable_fst).mul ((measurable_const.indicator hannI_meas).comp measurable_snd)
  have hH_factor : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) =
      (∫⁻ u : Sphere n, (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)) *
      Measure.volumeIoiPow (n - 1) annI := by
    have hcomp_eq : ∀ y : ({(0 : E n)}ᶜ : Set (E n)), G (eE y) = H y.1 := by
      intro y
      have h1 : (eE y).2.1 = ‖y.1‖ := homeomorphUnitSphereProd_apply_snd_coe (E n) y
      have h2 : ((eE y).1 : E n) = ‖y.1‖⁻¹ • y.1 := by
        simp [eE, homeomorphUnitSphereProd]
      dsimp only [G, H]
      by_cases hy : y.1 ∈ annE
      · have hr : (eE y).2 ∈ annI := by
          refine ⟨?_, ?_⟩
          · change 1 / 2 < (eE y).2.1; rw [h1]; exact hy.1
          · change (eE y).2.1 < 1; rw [h1]; exact hy.2
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem hy, Pi.one_apply, mul_one, h2]
      · have hr : (eE y).2 ∉ annI := fun h => hy ⟨by
          change 1 / 2 < ‖y.1‖; rw [← h1]; exact h.1, by
          change ‖y.1‖ < 1; rw [← h1]; exact h.2⟩
        rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hy, mul_zero]
    have hcompl : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) =
        ∫⁻ y : ({(0 : E n)}ᶜ : Set (E n)), H y.1
          ∂(Measure.comap Subtype.val (volume : Measure (E n))) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E n)).compl]
      have hae : (({(0 : E n)}ᶜ : Set (E n)) : Set (E n)) =ᵐ[volume] Set.univ :=
        ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
      rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
    rw [hcompl]
    simp_rw [← hcomp_eq]
    rw [hmpE.lintegral_comp_emb eE.measurableEmbedding G, finrank_euclideanSpace_fin,
      lintegral_prod G hG_meas.aemeasurable]
    have hinner : ∀ u : Sphere n,
        ∫⁻ r : Set.Ioi (0 : ℝ), G (u, r) ∂(Measure.volumeIoiPow (n - 1)) =
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) *
            Measure.volumeIoiPow (n - 1) annI := by
      intro u
      dsimp only [G]
      rw [lintegral_const_mul _ (measurable_one.indicator hannI_meas),
        lintegral_indicator_one hannI_meas]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hG1_meas]
    rfl
  rw [hH_factor] at hH_top
  have hrad_ne_top : Measure.volumeIoiPow (n - 1) annI ≠ ⊤ := by
    have hsub : annI ⊆ Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) :=
      fun _ hr => hr.2
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  rcases (ENNReal.mul_eq_top.mp hH_top) with ⟨_, h⟩ | ⟨h, _⟩
  · exact (hrad_ne_top h).elim
  · exact h

end

end CurvatureImageIterations
