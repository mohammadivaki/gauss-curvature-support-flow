import UnifiedFlow.WeakRegularity
import UnifiedFlow.ImageBody

/-!
# The classification in §8.2

The weak equation is first regularized as in Fact 8.1. The proof of
the result of De Philippis and Marini is adapted from
CurvatureImageIterations/PDE/MPFixedPointEllipsoid.lean.
The Monge–Ampère measure of h²/2 is constant even at the origin.
Twice differentiability there and homogeneity give a quadratic form.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

noncomputable section
namespace GaussFlow.Classification

set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 240000

private lemma supportFn_linearImage_eq {n : ℕ} (A : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) (u : E n) :
    supportFn (linearImage A K) u = supportFn K (LinearMap.adjoint A u) := by
  rw [supportFn, supportFn]
  congr 1; ext t
  simp only [Set.mem_image, coe_linearImage]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, LinearMap.adjoint_inner_right A x u⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, (LinearMap.adjoint_inner_right A x u).symm⟩

private lemma eq_of_supportFn_eq {n : ℕ} {K M : ConvexBody (E n)}
    (h : ∀ u : E n, supportFn K u = supportFn M u) : K = M := by
  apply ConvexBody.ext
  have hinner : ∀ u : E n, K.innerSupportFun u = M.innerSupportFun u := fun u => by
    rw [← supportFn_eq_innerSupportFun, ← supportFn_eq_innerSupportFun, h u]
  rw [ConvexBody.coe_eq_halfspaces K, ConvexBody.coe_eq_halfspaces M]
  ext x; simp [hinner]

/-- Classification of a positive smooth solution of the critical equation. -/
theorem critical_smooth {d : ℕ} (_hd : 0 < d) {L : ConvexBody (E (d + 1))}
    (hL : HasOriginInInterior L) {c : ℝ} (hc_pos : 0 < c)
    (hL_sm : L.IsSmoothStrictlyConvex)
    (hK_eq : ∀ x : Sphere (d+1), L.gaussCurvature x =
      c⁻¹ * (L.innerSupportFun x.val) ^ (1 - (-((d+1:ℕ):ℝ)))) :
    ∃ A : E (d+1) ≃ₗ[ℝ] E (d+1), L = linearImage A.toLinearMap (unitBall (d+1)) := by
  have hn1 : 1 ≤ d+1 := Nat.succ_pos _
  have hh_cd : ContDiffOn ℝ ∞ L.innerSupportFun ({0}ᶜ : Set (E (d + 1))) := hL_sm.contDiffOn
  have hh_cd2 : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E (d + 1))) := hh_cd.of_le (by simp)
  have hh_hom : ∀ z (t : ℝ), 0 ≤ t → L.innerSupportFun (t • z) = t * L.innerSupportFun z :=
    fun z _ ht => L.innerSupportFun_smul_of_nonneg z ht
  have hh_nn : ∀ z : E (d + 1), 0 ≤ L.innerSupportFun z := fun z => by
    have h0L : (0 : E (d + 1)) ∈ (L : Set (E (d + 1))) := interior_subset hL
    have := L.inner_le_innerSupportFun z h0L
    simpa using this
  have hdet_sph : ∀ x : Sphere (d + 1),
      LinearMap.det (fderiv ℝ (fun z => L.innerSupportFun z • ∇ L.innerSupportFun z) x.1).toLinearMap = c := by
    intro x
    rw [hL_sm.isC2Plus.det_fderiv_innerSupportFun_smul_gradient x, finrank_euclideanSpace_fin, hK_eq x]
    have hpow_eq : (L.innerSupportFun x.1) ^ (1 - (-((d + 1 : ℕ) : ℝ))) =
        (L.innerSupportFun x.1) ^ (d + 1 + 1) := by
      rw [show (1 - (-((d + 1 : ℕ) : ℝ))) = ((d + 1 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hpos : 0 < L.innerSupportFun x.1 := by
      rw [← supportFn_eq_innerSupportFun]; exact supportOnSphere_pos_of_hasOriginInInterior hL x
    rw [hpow_eq, div_eq_mul_inv, mul_inv, inv_inv]
    have hne : (L.innerSupportFun x.1) ^ (d + 1 + 1) ≠ 0 := pow_ne_zero _ hpos.ne'
    field_simp [hne]
  -- Step 3: Define `F(x) = (1/2) h_L(x)²` and `G(x) = h_L(x) ∇ h_L(x)` (with `G 0 = 0`).
  let F : E (d + 1) → ℝ := fun x => (1 / 2 : ℝ) * (L.innerSupportFun x) ^ 2
  let G : E (d + 1) → E (d + 1) := fun x =>
    if x = 0 then 0 else L.innerSupportFun x • ∇ L.innerSupportFun x
  have hF_conv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    dsimp only [F]; simp only [smul_eq_mul]
    have hsub : L.innerSupportFun (a • x + b • y) ≤
        a * L.innerSupportFun x + b * L.innerSupportFun y := by
      calc L.innerSupportFun (a • x + b • y)
          ≤ L.innerSupportFun (a • x) + L.innerSupportFun (b • y) := L.innerSupportFun_add_le _ _
        _ = a * L.innerSupportFun x + b * L.innerSupportFun y := by
            rw [hh_hom x a ha, hh_hom y b hb]
    have hsq1 : (L.innerSupportFun (a • x + b • y)) ^ 2 ≤
        (a * L.innerSupportFun x + b * L.innerSupportFun y) ^ 2 :=
      pow_le_pow_left₀ (hh_nn _) hsub 2
    have hsq2 : (a * L.innerSupportFun x + b * L.innerSupportFun y) ^ 2 ≤
        a * (L.innerSupportFun x) ^ 2 + b * (L.innerSupportFun y) ^ 2 := by
      have hdiff : a * (L.innerSupportFun x) ^ 2 + b * (L.innerSupportFun y) ^ 2 -
          (a * L.innerSupportFun x + b * L.innerSupportFun y) ^ 2 =
          a * b * (L.innerSupportFun x - L.innerSupportFun y) ^ 2 := by
        have ha1 : a * (1 - a) = a * b := by nlinarith
        have hb1 : b * (1 - b) = a * b := by nlinarith
        nlinarith
      have hnn : 0 ≤ a * b * (L.innerSupportFun x - L.innerSupportFun y) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    linarith
  have hG_hom : ∀ x (t : ℝ), 0 ≤ t → G (t • x) = t • G x := fun x t ht => by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [G]
    · by_cases hx : x = 0
      · subst hx; simp [G]
      · have htx : t • x ≠ 0 := smul_ne_zero ht_pos.ne' hx
        simp only [G, htx, hx, ↓reduceIte]
        rw [hh_hom x t ht, ConvexBody.gradient_smul_of_pos hh_cd2 hh_hom hx ht_pos, mul_smul]
  -- `G` is smooth on `{0}ᶜ` with `0`-homogeneous derivative.
  have hG_cd_compl : ContDiffOn ℝ ∞ G ({0}ᶜ : Set (E (d + 1))) := by
    have hraw : ContDiffOn ℝ ∞ (fun z => L.innerSupportFun z • ∇ L.innerSupportFun z)
        ({0}ᶜ : Set (E (d + 1))) :=
      hh_cd.smul ((toDual ℝ (E (d + 1))).symm.contDiff.comp_contDiffOn
        (hh_cd.fderiv_of_isOpen isClosed_singleton.isOpen_compl (by simp)))
    exact hraw.congr fun z hz => by simp [G, show z ≠ 0 from hz]
  have hG_fderiv_eq : ∀ {z : E (d + 1)}, z ≠ 0 →
      fderiv ℝ G z = fderiv ℝ (fun w => L.innerSupportFun w • ∇ L.innerSupportFun w) z := fun {z} hz =>
    Filter.EventuallyEq.fderiv_eq <|
      Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz) fun w hw => by
        simp [G, show w ≠ 0 from hw]
  have hG_fderiv_hom : ∀ {z : E (d + 1)} {t : ℝ}, z ≠ 0 → 0 < t →
      fderiv ℝ G (t • z) = fderiv ℝ G z := fun {z t} hz ht => by
    have hL_d : HasFDerivAt (fun w => G (t • w))
        ((fderiv ℝ G (t • z)).comp (t • ContinuousLinearMap.id ℝ (E (d + 1)))) z :=
      ((hG_cd_compl.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
        (smul_ne_zero ht.ne' hz))).differentiableAt (by simp)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul t)
    have hR_d : HasFDerivAt (fun w => t • G w) (t • fderiv ℝ G z) z :=
      ((hG_cd_compl.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt.const_smul t
    have heq : (fun w => G (t • w)) = fun w => t • G w := funext fun w => hG_hom w t ht.le
    have hfd := (heq ▸ hL_d).unique hR_d
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := DFunLike.congr_fun hfd v
    change fderiv ℝ G (t • z) (t • v) = t • fderiv ℝ G z v at hv
    rw [map_smul] at hv
    exact smul_right_injective (E (d + 1)) ht.ne' hv
  -- `HasGradientAt F (G x) x` for all `x ∈ E (d + 1)`.
  obtain ⟨R_L, hR_L_pos, hR_L⟩ := L.isBounded.exists_pos_norm_le
  have hh_le_R : ∀ z : E (d + 1), L.innerSupportFun z ≤ R_L * ‖z‖ := fun z => by
    refine L.innerSupportFun_le_iff.mpr fun p hp => ?_
    exact (real_inner_le_norm p z).trans (mul_le_mul_of_nonneg_right (hR_L p hp) (norm_nonneg z))
  have hF_hasGrad : ∀ x : E (d + 1), HasGradientAt F (G x) x := fun x => by
    by_cases hx : x = 0
    · subst hx
      simp only [G, ↓reduceIte, hasGradientAt_iff_hasFDerivAt, map_zero]
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hF0 : F 0 = 0 := by simp [F, L.innerSupportFun_zero]
      refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E (d + 1))
        (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos hR_L_pos)))] with y hy
      rw [mem_ball_zero_iff] at hy
      rw [zero_add, hF0, sub_zero]
      change ‖F y - (0 : ℝ)‖ ≤ ε * ‖y‖
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
      have h1 : F y ≤ ((1 / 2 : ℝ) * R_L ^ 2) * ‖y‖ ^ 2 := by
        dsimp only [F]
        have := pow_le_pow_left₀ (hh_nn y) (hh_le_R y) 2
        rw [mul_pow] at this; linarith
      calc F y ≤ ((1 / 2 : ℝ) * R_L ^ 2) * ‖y‖ ^ 2 := h1
        _ = (((1 / 2 : ℝ) * R_L ^ 2) * ‖y‖) * ‖y‖ := by ring
        _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right
            (by have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos hR_L_pos))).mp hy
                linarith) (norm_nonneg y)
    · simp only [G, hx, ↓reduceIte, hasGradientAt_iff_hasFDerivAt]
      have hdiff : DifferentiableAt ℝ L.innerSupportFun x :=
        (hh_cd2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by norm_num)
      have hsq_d : HasFDerivAt F ((1 / 2 : ℝ) • ((2 * L.innerSupportFun x) •
          toDual ℝ (E (d + 1)) (∇ L.innerSupportFun x))) x := by
        have h1 := (hdiff.hasGradientAt.hasFDerivAt).pow 2
        have h2 := h1.const_mul (1 / 2 : ℝ)
        convert h2 using 1
        ext v; simp [pow_one]
      convert hsq_d using 1
      ext v; simp; ring
  have hgrad_F_eq : ∇ F = G := funext fun x => (hF_hasGrad x).gradient
  -- Step 4: Global Lipschitz bound on `∇ F = G` and `ContDiff ℝ 1 F`.
  have hS_sub : Metric.sphere (0 : E (d + 1)) 1 ⊆ ({0}ᶜ : Set (E (d + 1))) := fun u hu h0 => by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu; norm_num at hu
  obtain ⟨M₁_raw, hM₁_raw⟩ := (isCompact_sphere (0 : E (d + 1)) 1).exists_bound_of_continuousOn
    ((hG_cd_compl.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl (by simp)).mono hS_sub)
  set M₁ : ℝ := max 1 M₁_raw
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_fderiv_le : ∀ z : E (d + 1), z ≠ 0 → ‖fderiv ℝ G z‖ ≤ M₁ := fun z hz => by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set e : E (d + 1) := ‖z‖⁻¹ • z
    have he_sph : e ∈ Metric.sphere (0 : E (d + 1)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
        inv_mul_cancel₀ hzn.ne']
    have he_ne : e ≠ 0 := hS_sub he_sph
    have hz_eq : z = ‖z‖ • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
    rw [hz_eq, hG_fderiv_hom he_ne hzn]
    exact (hM₁_raw e he_sph).trans (le_max_right _ _)
  have hG_seg_lip : ∀ x y : E (d + 1), (0 : E (d + 1)) ∉ segment ℝ x y →
      ‖G x - G y‖ ≤ M₁ * ‖x - y‖ := by
    intro x y h0seg
    have hsub : segment ℝ x y ⊆ ({0}ᶜ : Set (E (d + 1))) := fun z hz h0 => h0seg (h0 ▸ hz)
    have hlip : LipschitzOnWith M₁.toNNReal G (segment ℝ x y) := by
      refine (convex_segment x y).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun z hz => ((hG_cd_compl.contDiffAt
          (isClosed_singleton.isOpen_compl.mem_nhds (hsub hz))).differentiableAt (by simp)))
        fun z hz => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM₁_pos.le]
      exact hG_fderiv_le z (hsub hz)
    have h := hlip.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM₁_pos.le] at h
  have hG_norm_le : ∀ z : E (d + 1), ‖G z‖ ≤ M₁ * ‖z‖ := fun z => by
    by_cases hz : z = 0
    · subst hz; simp [G]
    · have hstep : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * ‖G z‖ ≤ M₁ * ((1 - t) * ‖z‖) := fun t ht0 ht1 => by
        have h0seg : (0 : E (d + 1)) ∉ segment ℝ z (t • z) := by
          rintro ⟨a, b, ha, hb, hab, h0⟩
          have hcomb : (a + b * t) • z = 0 := by
            simpa [smul_smul, add_smul] using h0
          have hpos : 0 < a + b * t := by nlinarith
          exact hz ((smul_eq_zero.mp hcomb).resolve_left hpos.ne')
        have h1 := hG_seg_lip z (t • z) h0seg
        rw [hG_hom z t ht0.le, show G z - t • G z = (1 - t) • G z by module,
          show z - t • z = (1 - t) • z by module, norm_smul, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr ht1.le)] at h1
        exact h1
      have h1 := hstep (1 / 2) (by norm_num) (by norm_num)
      linarith
  have hG_lip : ∀ x y : E (d + 1), ‖∇ F x - ∇ F y‖ ≤ M₁ * ‖x - y‖ := fun x y => by
    rw [hgrad_F_eq]
    by_cases h0seg : (0 : E (d + 1)) ∈ segment ℝ x y
    · obtain ⟨a, b, ha, hb, hab, h0⟩ := h0seg
      have hnorm_sum : ‖x‖ + ‖y‖ = ‖x - y‖ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simp at h0; subst h0; simp
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; simp at h0; subst h0; simp
          · have hy_eq : y = (-(a / b)) • x := by
              have h1 : b • y = (-a) • x := by
                have := eq_neg_of_add_eq_zero_right h0; simpa [neg_smul] using this
              calc y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
                _ = b⁻¹ • ((-a) • x) := by rw [h1]
                _ = (-(a / b)) • x := by rw [smul_smul]; congr 1; ring
            rw [hy_eq, show x - (-(a / b)) • x = (1 + a / b) • x by module,
              norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (div_pos ha_pos hb_pos), Real.norm_of_nonneg (by positivity)]
            ring
      calc ‖G x - G y‖ ≤ ‖G x‖ + ‖G y‖ := norm_sub_le _ _
        _ ≤ M₁ * ‖x‖ + M₁ * ‖y‖ := add_le_add (hG_norm_le x) (hG_norm_le y)
        _ = M₁ * (‖x‖ + ‖y‖) := by ring
        _ = M₁ * ‖x - y‖ := by rw [hnorm_sum]
    · exact hG_seg_lip x y h0seg
  have hF_cd1 : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hF_hasGrad x).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ F = fun x => toDual ℝ (E (d + 1)) (∇ F x) := funext fun x => by
      rw [← hgrad_F_eq] at hF_hasGrad
      exact (hF_hasGrad x).hasFDerivAt.fderiv
    rw [hfd_eq]
    have hG_cont : Continuous (∇ F) :=
      (LipschitzWith.of_dist_le_mul (K := M₁.toNNReal) fun x y => by
        simpa [dist_eq_norm, Real.coe_toNNReal _ hM₁_pos.le] using hG_lip x y).continuous
    exact (toDual ℝ (E (d + 1))).continuous.comp hG_cont
  -- Step 5: Compute the global Aleksandrov Monge–Ampère measure `MA_F = c • volume`.
  have hdet_compl : ∀ x : E (d + 1), x ≠ 0 → (fderiv ℝ (∇ F) x).det = c := fun x hx => by
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set e : Sphere (d + 1) := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']⟩
    have he_ne : e.1 ≠ 0 := hS_sub e.2
    have hx_eq : x = ‖x‖ • e.1 := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    rw [hgrad_F_eq, hx_eq, hG_fderiv_hom he_ne hxn, hG_fderiv_eq he_ne]
    exact hdet_sph e
  have hMA_F : TauCeti.mongeAmpereMeasure (volume : Measure (E (d + 1))) (fun x => (F x : EReal)) =
      (volume : Measure (E (d + 1))).withDensity (fun _ => ENNReal.ofReal c) := by
    -- Measure agrees with `c • volume` on every open convex half-space `H ⊆ {0}ᶜ`.
    have hMA_half : ∀ {H : Set (E (d + 1))}, IsOpen H → Convex ℝ H → H ⊆ ({0}ᶜ : Set (E (d + 1))) →
        (TauCeti.mongeAmpereMeasure (volume : Measure (E (d + 1))) (fun x => (F x : EReal))).restrict H =
          ((volume : Measure (E (d + 1))).withDensity (fun _ => ENNReal.ofReal c)).restrict H := by
      intro H hHo hHc hH0
      have h1 := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure (E (d + 1))))
        hHo hHc (subset_univ H) hF_conv
      simp only [mem_univ, ↓reduceIte] at h1
      rw [← h1]
      have hd1 : DifferentiableOn ℝ F H := (hF_cd1.differentiable one_ne_zero).differentiableOn
      have hd2 : DifferentiableOn ℝ (∇ F) H := by
        rw [hgrad_F_eq]
        exact (hG_cd_compl.differentiableOn (by simp)).mono hH0
      rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hHo
        (hF_conv.subset (subset_univ _) hHc) hd1 hd2, restrict_withDensity hHo.measurableSet]
      exact withDensity_congr_ae <| (ae_restrict_mem hHo.measurableSet).mono fun x hx => by
        dsimp only; rw [hdet_compl x (hH0 hx)]
    -- At `{0}`, `MA_F {0} = 0`.
    have hMA_zero : TauCeti.mongeAmpereMeasure (volume : Measure (E (d + 1)))
        (fun x => (F x : EReal)) ({0} : Set (E (d + 1))) = 0 := by
      have hconv_epi : Convex ℝ {p : E (d + 1) × ℝ | (F p.1 : EReal) ≤ p.2} := by
        simpa [Set.ofPred_and] using hF_conv.convex_epigraph
      rw [TauCeti.mongeAmpereMeasure_apply volume hconv_epi (fun _ => EReal.coe_ne_bot _)
        Measure.AbsolutelyContinuous.rfl (measurableSet_singleton 0)]
      refine measure_mono_null (fun y hy => ?_) (measure_singleton (0 : E (d + 1)))
      obtain ⟨x, hx, hxy⟩ := (TauCeti.mem_subgradientImage_iff _).1 hy
      have hx0 : x = 0 := mem_singleton_iff.mp hx.1
      subst hx0
      have hgrad0 : HasGradientAt (fun z => ((F z : EReal)).toReal) 0 0 := by
        simpa [G] using hF_hasGrad 0
      exact (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hxy
        (Eventually.of_forall fun _ => EReal.coe_ne_top _) hgrad0.differentiableAt).unique hgrad0
    -- Cover `{0}ᶜ` by the `2 * (d + 1)` open convex coordinate half-spaces.
    let Hset : Fin (d + 1) × Bool → Set (E (d + 1)) := fun p =>
      if p.2 then {x | 0 < x p.1} else {x | x p.1 < 0}
    have hH_open : ∀ p, IsOpen (Hset p) := fun ⟨i, b⟩ => by
      cases b
      · exact isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const
      · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    have hH_conv : ∀ p, Convex ℝ (Hset p) := fun ⟨i, b⟩ => by
      cases b
      · intro x hx y hy a b' ha hb' hab
        change (a • x + b' • y) i < 0
        change x i < 0 at hx; change y i < 0 at hy
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b' = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      · intro x hx y hy a b' ha hb' hab
        change 0 < (a • x + b' • y) i
        change 0 < x i at hx; change 0 < y i at hy
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b' = 1 := by linarith
          subst hb1; linarith
        · nlinarith
    have hH_sub0 : ∀ p, Hset p ⊆ ({0}ᶜ : Set (E (d + 1))) := fun ⟨i, b⟩ x hx h0 => by
      subst h0; cases b <;> simp [Hset] at hx
    have hH_cov : ({0}ᶜ : Set (E (d + 1))) ⊆ ⋃ p, Hset p := fun x hx => by
      have hne : ∃ i : Fin (d + 1), x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (by ext i; exact hall i)
      obtain ⟨i, hi⟩ := hne
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact mem_iUnion.mpr ⟨(i, false), hlt⟩
      · exact mem_iUnion.mpr ⟨(i, true), hgt⟩
    -- Prove equality on any measurable `s` by decomposing into `s ∩ {0}` and `s \ {0}`, then induction on a finset cover.
    let μ₁ := TauCeti.mongeAmpereMeasure (volume : Measure (E (d + 1))) (fun x => (F x : EReal))
    let μ₂ := (volume : Measure (E (d + 1))).withDensity (fun _ => ENNReal.ofReal c)
    have h_eq_sub : ∀ (p : Fin (d + 1) × Bool) {t : Set (E (d + 1))},
        MeasurableSet t → t ⊆ Hset p → μ₁ t = μ₂ t := fun p t ht hsub => by
      have h := congrArg (fun m : Measure (E (d + 1)) => m t) (hMA_half (hH_open p) (hH_conv p) (hH_sub0 p))
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht, inter_eq_left.mpr hsub] at h
      exact h
    have h_eq_finset : ∀ (S : Finset (Fin (d + 1) × Bool)) {t : Set (E (d + 1))},
        MeasurableSet t → t ⊆ ⋃ p ∈ S, Hset p → μ₁ t = μ₂ t := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro t _ ht; simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, subset_empty_iff] at ht
        rw [ht, measure_empty, measure_empty]
      | insert a s ha ih =>
        intro t ht hsub
        have h1 : t = (t ∩ Hset a) ∪ (t \ Hset a) := (inter_union_sdiff t (Hset a)).symm
        have hdisj : Disjoint (t ∩ Hset a) (t \ Hset a) := disjoint_sdiff_self_right.mono_left inter_subset_right
        have hm1 : MeasurableSet (t ∩ Hset a) := ht.inter (hH_open a).measurableSet
        have hm2 : MeasurableSet (t \ Hset a) := ht.diff (hH_open a).measurableSet
        have hsub2 : t \ Hset a ⊆ ⋃ p ∈ s, Hset p := fun x hx => by
          have := hsub hx.1
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at this
          exact this.resolve_left hx.2
        rw [h1, measure_union hdisj hm2, measure_union hdisj hm2,
          h_eq_sub a hm1 inter_subset_right, ih hm2 hsub2]
    ext s hs
    have hsplit : s = (s ∩ {0}) ∪ (s \ {0}) := (inter_union_sdiff s {0}).symm
    have hdisj : Disjoint (s ∩ {0}) (s \ {0}) := disjoint_sdiff_self_right.mono_left inter_subset_right
    have hm2 : MeasurableSet (s \ {0}) := hs.diff (measurableSet_singleton 0)
    have h0_1 : μ₁ (s ∩ {0}) = 0 := measure_mono_null inter_subset_right hMA_zero
    have h0_2 : μ₂ (s ∩ {0}) = 0 := by
      refine measure_mono_null inter_subset_right ?_
      rw [withDensity_apply _ (measurableSet_singleton 0)]
      simp [measure_singleton]
    have hsub_all : s \ {0} ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin (d + 1) × Bool)), Hset p := fun x hx => by
      simpa using hH_cov hx.2
    rw [hsplit, measure_union hdisj hm2, measure_union hdisj hm2, h0_1, h0_2, zero_add, zero_add]
    exact h_eq_finset Finset.univ hm2 hsub_all
  -- Step 6: Apply Caffarelli `C^{1,1} → C^{2,1/4}` on `Ω = Set.univ` to get `C²` at `0` and `D² F(0) ≻ 0`!
  obtain ⟨_, _, _, hF_cd2, _, hF_pd, _⟩ :=
    PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere hn1 isOpen_univ hM₁_pos
      hF_conv hF_cd1 hG_lip (fun _ _ => hc_pos)
      (fun x _ => ⟨1, one_pos, subset_univ _, 0, fun _ _ _ _ => by simp⟩) hMA_F
  -- Step 7: Since `∇ F = G` is 1-homogeneous and differentiable at `0`, `∇ F x = B x` globally!
  let B : E (d + 1) →L[ℝ] E (d + 1) := fderiv ℝ (∇ F) 0
  have hgradF_diff0 : DifferentiableAt ℝ (∇ F) 0 :=
    ((toDual ℝ (E (d + 1))).symm.contDiff.contDiffAt.comp 0
      ((hF_cd2.contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).fderiv_right
        (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hG_eq_B : ∀ x : E (d + 1), G x = B x := fun x => by
    have hline : HasDerivAt (fun t : ℝ => ∇ F (t • x)) (B x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
      have h2 : HasFDerivAt (∇ F) B ((0 : ℝ) • x) := by simpa using hgradF_diff0.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hline).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht => ne_of_gt ht)
    simp only [zero_add, zero_smul] at hslope
    have hconst : Tendsto (fun t : ℝ => t⁻¹ • (∇ F (t • x) - ∇ F 0)) (𝓝[>] 0) (𝓝 (G x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hgrad_F_eq, hG_hom x t (le_of_lt ht), show G 0 = 0 by simp [G], sub_zero,
        smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
    exact tendsto_nhds_unique hconst hslope
  have hh_sq_eq : ∀ x : E (d + 1), (L.innerSupportFun x) ^ 2 = ⟪B x, x⟫ := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [L.innerSupportFun_zero]
    · rw [← hG_eq_B x]
      simp only [G, hx, ↓reduceIte, real_inner_smul_left]
      rw [ConvexBody.inner_gradient_self_eq hh_cd2 hh_hom hx, sq]
  -- Step 8: Build the symmetric positive-definite square root `A : E (d+1) ≃ₗ[ℝ] E (d+1)` of `B`!
  have hB_symm : ∀ v w : E (d + 1), ⟪B v, w⟫ = ⟪v, B w⟫ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Eventually.of_forall fun y => (hF_hasGrad y).differentiableAt) hgradF_diff0.hasFDerivAt
  have hB_pd : ∀ v : E (d + 1), v ≠ 0 → 0 < ⟪B v, v⟫ := fun v hv => hF_pd 0 (mem_univ 0) v hv
  -- Extract eigenvalues `μ i > 0` via `exists_invSqrt_of_symm_posDef` after det-1 normalization!
  let b0 := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let matB : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toMatrix b0.toBasis b0.toBasis B.toLinearMap
  have hmatB_apply : ∀ i j, matB i j = ⟪b0 i, B (b0 j)⟫ := fun i j => by
    simp only [matB, LinearMap.toMatrix_apply, b0, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe]
    rw [PiLp.inner_apply]; simp [Finset.sum_ite_eq']
  have hmatB_herm : matB.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hmatB_apply]
    rw [← hB_symm, real_inner_comm]
  let eb : OrthonormalBasis (Fin (d + 1)) ℝ (E (d + 1)) := hmatB_herm.eigenvectorBasis
  let μ : Fin (d + 1) → ℝ := hmatB_herm.eigenvalues
  have hB_eb : ∀ i : Fin (d + 1), B (eb i) = μ i • eb i := fun i => by
    have hmv := hmatB_herm.mulVec_eigenvectorBasis i
    ext j
    have hj := congrFun hmv j
    have hBx : (B (eb i)) j = (matB *ᵥ (eb i).ofLp) j := by
      rw [Matrix.mulVec, dotProduct]
      have hcoord : (B (eb i)) j = ⟪b0 j, B (eb i)⟫ := by
        rw [PiLp.inner_apply]; simp [b0, Finset.sum_ite_eq']
      rw [hcoord]
      conv_lhs => rw [← b0.sum_repr' (eb i)]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_inner_smul_right, hmatB_apply]
      have hk : ⟪b0 k, eb i⟫ = (eb i).ofLp k := by
        rw [PiLp.inner_apply]; simp [b0, Finset.sum_ite_eq']
      rw [hk]; ring
    simpa [hBx, μ, eb, Pi.smul_apply, smul_eq_mul] using hj
  have hμ_pos : ∀ i, 0 < μ i := fun i => by
    have hne : eb i ≠ 0 := fun h0 => by
      have := eb.orthonormal.1 i; rw [h0, norm_zero] at this; norm_num at this
    have h := hB_pd (eb i) hne
    rw [hB_eb i, real_inner_smul_left, real_inner_self_eq_norm_sq, eb.orthonormal.1 i,
      one_pow, mul_one] at h
    exact h
  let fA : E (d + 1) →ₗ[ℝ] E (d + 1) :=
    { toFun := fun v => ∑ i : Fin (d + 1), (Real.sqrt (μ i) * ⟪eb i, v⟫) • eb i
      map_add' := fun v w => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_; congr 1; ring }
  let gA : E (d + 1) →ₗ[ℝ] E (d + 1) :=
    { toFun := fun v => ∑ i : Fin (d + 1), ((Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫) • eb i
      map_add' := fun v w => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_; congr 1; ring }
  have heb1 : ∀ i, ⟪eb i, eb i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
  have heb0 : ∀ {i j}, i ≠ j → ⟪eb i, eb j⟫ = 0 := fun h => eb.orthonormal.2 h
  have hfg : ∀ v, fA (gA v) = v := fun v => by
    have hin : ∀ i, ⟪eb i, gA v⟫ = (Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫ := fun i => by
      simp only [gA, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [heb1, mul_one]
      · intro j _ hji; rw [heb0 hji.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [fA, LinearMap.coe_mk, AddHom.coe_mk, hin]
    have hc : ∀ i, (Real.sqrt (μ i) * ((Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫)) • eb i =
        ⟪eb i, v⟫ • eb i := fun i => by
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne', one_mul]
    simp_rw [hc]; exact eb.sum_repr' v
  have hgf : ∀ v, gA (fA v) = v := fun v => by
    have hin : ∀ i, ⟪eb i, fA v⟫ = Real.sqrt (μ i) * ⟪eb i, v⟫ := fun i => by
      simp only [fA, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [heb1, mul_one]
      · intro j _ hji; rw [heb0 hji.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [gA, LinearMap.coe_mk, AddHom.coe_mk, hin]
    have hc : ∀ i, ((Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i) * ⟪eb i, v⟫)) • eb i =
        ⟪eb i, v⟫ • eb i := fun i => by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne', one_mul]
    simp_rw [hc]; exact eb.sum_repr' v
  let A : E (d + 1) ≃ₗ[ℝ] E (d + 1) :=
    LinearEquiv.ofLinearMap fA gA (LinearMap.ext hfg) (LinearMap.ext hgf)
  have hA_symm : ∀ v w : E (d + 1), ⟪(A : E (d + 1) →ₗ[ℝ] E (d + 1)) v, w⟫ =
      ⟪v, (A : E (d + 1) →ₗ[ℝ] E (d + 1)) w⟫ := fun v w => by
    change ⟪fA v, w⟫ = ⟪v, fA w⟫
    simp only [fA, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (eb i) v]; ring
  have hA_adj : LinearMap.adjoint (A : E (d + 1) →ₗ[ℝ] E (d + 1)) = (A : E (d + 1) →ₗ[ℝ] E (d + 1)) := by
    refine LinearMap.ext fun u => ?_
    apply ext_inner_left ℝ; intro v
    rw [LinearMap.adjoint_inner_right, hA_symm]
  have hA_norm_sq : ∀ x : E (d + 1), ‖(A : E (d + 1) →ₗ[ℝ] E (d + 1)) x‖ ^ 2 = ⟪B x, x⟫ := fun x => by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪fA x, fA x⟫ = ⟪B x, x⟫
    have hL_in : ⟪fA x, fA x⟫ = ∑ i : Fin (d + 1), μ i * ⟪eb i, x⟫ ^ 2 := by
      simp only [fA, LinearMap.coe_mk, AddHom.coe_mk, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, heb1, mul_one]
        have hsq : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ_pos i).le
        calc Real.sqrt (μ i) * ⟪eb i, x⟫ * (Real.sqrt (μ i) * ⟪eb i, x⟫)
            = (Real.sqrt (μ i) * Real.sqrt (μ i)) * ⟪eb i, x⟫ ^ 2 := by ring
          _ = μ i * ⟪eb i, x⟫ ^ 2 := by rw [hsq]
      · intro j _ hji; rw [real_inner_smul_left, real_inner_smul_right, heb0 hji.symm]; ring
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hR_in : ⟪B x, x⟫ = ∑ i : Fin (d + 1), μ i * ⟪eb i, x⟫ ^ 2 := by
      conv_lhs => rw [← eb.sum_repr' x]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hB_eb i, smul_smul, real_inner_smul_left, inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, heb1]; ring
      · intro j _ hji; rw [real_inner_smul_right, heb0 hji.symm]; ring
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hL_in, hR_in]
  refine ⟨A, eq_of_supportFn_eq fun u => ?_⟩
  rw [supportFn_eq_innerSupportFun, supportFn_linearImage_eq, hA_adj, supportFn_unitBall]
  have hsq : (L.innerSupportFun u) ^ 2 = ‖(A : E (d + 1) →ₗ[ℝ] E (d + 1)) u‖ ^ 2 := by
    rw [hh_sq_eq u, hA_norm_sq u]
  nlinarith [hh_nn u, norm_nonneg ((A : E (d + 1) →ₗ[ℝ] E (d + 1)) u)]
end GaussFlow.Classification

namespace GaussFlow
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

def IsEllipsoid {n : ℕ} (K : ConvexBody (Ambient n)) : Prop :=
  ∃ A : Ambient n ≃ₗ[ℝ] Ambient n, K = linearImage A.toLinearMap (unitBall (n+1))

/-- The weak equation on p. 2156 determines an origin-centered ellipsoid. -/
theorem critical_equation {n : ℕ} (hn : 0 < n) {K : ConvexBody (Ambient n)}
    (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) {c : ℝ} (hc : 0 < c)
    (ha : ConvexBody.areaMeasure n K = (dω n).withDensity
      (fun u => ENNReal.ofReal (c * K.innerSupportFun u.val ^ (-((n+1:ℕ):ℝ)-1)))) :
    IsEllipsoid K := by
  obtain ⟨hsm,hg⟩ := UnifiedFlow.WeakRegularity.regular (p := -((n+1:ℕ):ℝ))
    (φ := fun _ => 1) hn hi hc (fun _ => contDiffAt_const) (fun _ => one_pos)
    (by simpa only [div_one] using ha)
  exact Classification.critical_smooth hn hi hc hsm (by simpa only [div_one] using hg)

theorem critical_fixed {n : ℕ} (hn : 0 < n) {K : ConvexBody (Ambient n)}
    (h : UnifiedFlow.Image.IsImage (-((n+1:ℕ):ℝ)) (fun _ => 1) K K) :
    IsEllipsoid K := by
  refine critical_equation hn h.inside (UnifiedFlow.Image.coeff_pos (g := fun _ => 1)
    continuous_const (fun _ => one_pos) h.inside) ?_
  simpa only [UnifiedFlow.WeakMeasure.rhs,div_one] using h.area

end GaussFlow
