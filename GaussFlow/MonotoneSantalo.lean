/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images.
https://github.com/mohammadivaki/curvature-image-iterations/blob/1b98da54faa2e9d545f0d114d457b7cb0e9ab8da/CurvatureImageIterations/ConvexGeometry/BlaschkeSantalo.lean
-/
module

public import GaussFlow.MonotonePolarMinimum
public import GaussVendor.DenseRounding
public import GaussVendor.VolumeProduct
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxSynthPendingDepth 3

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Polar body bridge to `PaperLib` and basic symmetries -/

lemma polarBody_eq_paperLib {n : ℕ} (K : ConvexBody (E n)) (hK : HasOriginInInterior K) :
    polarBody K hK = K.polarBody hK :=
  ConvexBody.ext ((Set.ext fun _ => InnerProductSpace.mem_oneSidedPolar.symm).trans
    (ConvexBody.coe_polarBody K hK).symm)

lemma zero_mem_interior_steinerSymmetral {n : ℕ} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) (u : E n) :
    HasOriginInInterior (K.steinerSymmetral u) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hcb : ConvexBody.closedBall (0 : E n) (r / 2) (half_pos hr_pos).le ≤ K := by
    intro x hx
    rw [← SetLike.mem_coe, ConvexBody.coe_closedBall] at hx
    exact hr_sub ((Metric.closedBall_subset_ball (half_lt_self hr_pos)) hx)
  have hst := ConvexBody.steinerSymmetral_mono u hcb
  rw [ConvexBody.steinerSymmetral_closedBall u (half_pos hr_pos).le] at hst
  exact interior_mono hst
    (mem_interior_iff_mem_nhds.mpr (by
      rw [ConvexBody.coe_closedBall]
      exact Metric.closedBall_mem_nhds 0 (half_pos hr_pos)))

lemma orthReflection_image_polarBody {n : ℕ} {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    {u : E n} (hR : EuclideanGeometry.orthReflection u '' (K : Set (E n)) = (K : Set (E n))) :
    EuclideanGeometry.orthReflection u '' (polarBody K hK : Set (E n)) = (polarBody K hK : Set (E n)) := by
  have hmem : ∀ y ∈ polarBody K hK, EuclideanGeometry.orthReflection u y ∈ polarBody K hK := by
    intro y hy x hx
    rw [EuclideanGeometry.inner_orthReflection_right]
    have hrx : EuclideanGeometry.orthReflection u x ∈ K := by
      rw [← SetLike.mem_coe, ← hR]; exact ⟨x, hx, rfl⟩
    exact hy _ hrx
  ext y
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ hmem x hx,
    fun hy => ⟨EuclideanGeometry.orthReflection u y, hmem y hy,
      EuclideanGeometry.orthReflection_orthReflection u y⟩⟩

lemma steinerSymmetral_translate_orth_add_smul {n : ℕ} {K : ConvexBody (E n)}
    {e : E n} (he : ‖e‖ = 1) {z₀ : E n} (hz₀ : ⟪e, z₀⟫ = 0) (c : ℝ) :
    (translate K (-(z₀ + c • e))).steinerSymmetral e =
      translate (K.steinerSymmetral e) (-z₀) := by
  have he_ne : e ≠ 0 := by intro h; simp [h] at he
  have hproj_z₀ : EuclideanGeometry.orthComplProj e z₀ = z₀ :=
    (EuclideanGeometry.orthComplProj_eq_self_iff e z₀).mpr hz₀
  have hrefl_z₀ : EuclideanGeometry.orthReflection e z₀ = z₀ :=
    EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero hz₀
  apply ConvexBody.ext
  ext x
  rw [ConvexBody.coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint he_ne
      (translate K (-(z₀ + c • e))).isCompact (translate K (-(z₀ + c • e))).convex,
    SetLike.mem_coe, mem_translate, sub_neg_eq_add, ← SetLike.mem_coe,
    ConvexBody.coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint he_ne K.isCompact K.convex]
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, hp, rfl⟩
    rw [SetLike.mem_coe, mem_translate, sub_neg_eq_add] at ha₁ ha₂
    refine ⟨a₁ + (z₀ + c • e), ha₁, a₂ + (z₀ + c • e), ha₂, ?_, ?_⟩
    · simp only [map_add, map_smul, EuclideanGeometry.orthComplProj_self, smul_zero, add_zero, hp]
    · simp only [map_add, map_smul, hrefl_z₀, EuclideanGeometry.orthReflection_self, smul_neg]
      module
  · rintro ⟨x₁, hx₁, x₂, hx₂, hp, hx_eq⟩
    refine ⟨x₁ - (z₀ + c • e), by rw [SetLike.mem_coe, mem_translate, sub_neg_eq_add, sub_add_cancel]; exact hx₁,
      x₂ - (z₀ + c • e), by rw [SetLike.mem_coe, mem_translate, sub_neg_eq_add, sub_add_cancel]; exact hx₂, ?_, ?_⟩
    · simp only [map_sub, map_add, map_smul, EuclideanGeometry.orthComplProj_self, smul_zero, add_zero, hp]
    · have hx : x = (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection e x₂) - z₀ := by
        rw [← hx_eq]; abel
      rw [hx]
      simp only [map_sub, map_add, map_smul, hrefl_z₀, EuclideanGeometry.orthReflection_self, smul_neg]
      module

/-! ### Hyperplane section volumes of origin-interior convex bodies -/

private def sectionSet {n : ℕ} (P : ConvexBody (E n)) (e : E n) (t : ℝ) : Set (ℝ ∙ e)ᗮ :=
  {y : (ℝ ∙ e)ᗮ | (y : E n) + t • e ∈ P}

private def sectionVol {n : ℕ} (P : ConvexBody (E n)) (e : E n) (t : ℝ) : ℝ :=
  volume.real (sectionSet P e t)

private lemma sectionSet_isClosed {n : ℕ} (P : ConvexBody (E n)) (e : E n) (t : ℝ) :
    IsClosed (sectionSet P e t) :=
  P.isClosed.preimage (continuous_subtypeVal.add continuous_const)

private lemma sectionVol_nonneg {n : ℕ} (P : ConvexBody (E n)) (e : E n) (t : ℝ) :
    0 ≤ sectionVol P e t := ENNReal.toReal_nonneg

private lemma sectionVol_eq_zero_of_gt {n : ℕ} (P : ConvexBody (E n)) {e : E n} (he : ‖e‖ = 1)
    {t : ℝ} (ht : supportFn P e < t) : sectionVol P e t = 0 := by
  have hempty : sectionSet P e t = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
    have hle : ⟪(y : E n) + t • e, e⟫ ≤ supportFn P e := inner_le_supportFn hy e
    have hin : ⟪(y : E n) + t • e, e⟫ = t := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, zero_add]
    linarith
  rw [sectionVol, hempty, measureReal_empty]

private lemma sectionVol_eq_zero_of_lt {n : ℕ} (P : ConvexBody (E n)) {e : E n} (he : ‖e‖ = 1)
    {t : ℝ} (ht : t < -supportFn P (-e)) : sectionVol P e t = 0 := by
  have hempty : sectionSet P e t = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
    have hle : ⟪(y : E n) + t • e, -e⟫ ≤ supportFn P (-e) := inner_le_supportFn hy (-e)
    have hin : ⟪(y : E n) + t • e, -e⟫ = -t := by
      rw [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, zero_add]
    linarith
  rw [sectionVol, hempty, measureReal_empty]

private lemma exists_bdd_sectionVol {n : ℕ} (P : ConvexBody (E n)) (e : E n) :
    ∃ C : ℝ, ∀ t : ℝ, sectionVol P e t ≤ C := by
  obtain ⟨R, hR_pos, hR⟩ := P.isBounded.exists_pos_norm_le
  refine ⟨volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) R), fun t => ?_⟩
  have hsub : sectionSet P e t ⊆ Metric.closedBall (0 : (ℝ ∙ e)ᗮ) R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have horth : ⟪(y : E n), t • e⟫ = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, mul_zero]
    have hsq : ‖(y : E n)‖ ^ 2 ≤ ‖(y : E n) + t • e‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; nlinarith [sq_nonneg ‖t • e‖]
    have hyn : ‖y‖ ≤ ‖(y : E n) + t • e‖ := by
      have : ‖(y : E n)‖ ≤ ‖(y : E n) + t • e‖ := by nlinarith [norm_nonneg (y : E n), norm_nonneg ((y : E n) + t • e)]
      simpa using this
    exact hyn.trans (hR _ hy)
  exact measureReal_mono hsub (Metric.isBounded_closedBall.measure_lt_top.ne)

private lemma intervalIntegrable_sectionVol {n : ℕ} (P : ConvexBody (E n)) (e : E n) (a b : ℝ) :
    IntervalIntegrable (sectionVol P e) volume a b := by
  obtain ⟨C, hC⟩ := exists_bdd_sectionVol P e
  have h1 : ∀ x y : ℝ, IntegrableOn (sectionVol P e) (Set.Ioc x y) volume := fun x y => by
    have hmeas : AEStronglyMeasurable (sectionVol P e) (volume.restrict (Set.Ioc x y)) :=
      (TauCeti.aemeasurable_volume_hyperplaneSection e
        P.isClosed.measurableSet.nullMeasurableSet).ennreal_toReal.aestronglyMeasurable.restrict
    have : IsFiniteMeasure (volume.restrict (Set.Ioc x y)) := ⟨by simp⟩
    have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioc x y) volume := integrable_const C
    exact hconst.mono' hmeas (by
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (sectionVol_nonneg P e t)]
      exact hC t)
  exact ⟨h1 a b, h1 b a⟩

private lemma sectionVol_pos_of_mem_Ioo {n : ℕ} {P : ConvexBody (E n)} (hP : HasOriginInInterior P)
    {e : E n} (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ Set.Ioo (-supportFn P (-e)) (supportFn P e)) :
    0 < sectionVol P e t := by
  have hlt_top : volume (sectionSet P e t) < ⊤ :=
    P.isBounded.volume_hyperplaneSection_lt_top e t
  suffices hpos : 0 < volume (sectionSet P e t) by
    exact ENNReal.toReal_pos hpos.ne' hlt_top.ne
  refine TauCeti.volume_hyperplaneSection_pos e he ?_
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · obtain ⟨x, hxP, hx_eq⟩ := exists_mem_supportFn_eq P (-e)
    have hTpos : 0 < supportFn P (-e) := by
      have h0 : 0 < supportOnSphere P ⟨-e, by simp [he]⟩ :=
        supportOnSphere_pos_of_hasOriginInInterior hP _
      exact h0
    let α : ℝ := (-t) / supportFn P (-e)
    have hα0 : 0 < α := div_pos (neg_pos.mpr ht_neg) hTpos
    have hα1 : α < 1 := (div_lt_one hTpos).mpr (by linarith [ht.1])
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP)
    have hmem_int : α • x ∈ interior (P : Set (E n)) := by
      refine mem_interior.mpr ⟨Metric.ball (α • x) ((1 - α) * r), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos (sub_pos.mpr hα1) hr_pos)⟩
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let z : E n := (1 - α)⁻¹ • (y - α • x)
      have hz_ball : z ∈ Metric.ball (0 : E n) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hα1).le),
          inv_mul_lt_iff₀ (sub_pos.mpr hα1)]
        exact hy
      have hy_eq : y = (1 - α) • z + α • x := by
        dsimp [z]; rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hα1).ne', one_smul]; abel
      rw [hy_eq]
      exact P.convex (hr_sub hz_ball) hxP (sub_pos.mpr hα1).le hα0.le (by ring)
    refine ⟨α • x, hmem_int, ?_⟩
    dsimp only
    rw [real_inner_smul_right, real_inner_comm]
    have hxe : ⟪x, e⟫ = -supportFn P (-e) := by
      have : ⟪x, -e⟫ = supportFn P (-e) := hx_eq
      rw [inner_neg_right] at this; linarith
    rw [hxe]; dsimp [α]; field_simp [hTpos.ne']
  · exact ⟨0, hP, by simp⟩
  · obtain ⟨x, hxP, hx_eq⟩ := exists_mem_supportFn_eq P e
    have hTpos : 0 < supportFn P e := by
      have h0 : 0 < supportOnSphere P ⟨e, by simp [he]⟩ :=
        supportOnSphere_pos_of_hasOriginInInterior hP _
      exact h0
    let α : ℝ := t / supportFn P e
    have hα0 : 0 < α := div_pos ht_pos hTpos
    have hα1 : α < 1 := (div_lt_one hTpos).mpr ht.2
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP)
    have hmem_int : α • x ∈ interior (P : Set (E n)) := by
      refine mem_interior.mpr ⟨Metric.ball (α • x) ((1 - α) * r), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos (sub_pos.mpr hα1) hr_pos)⟩
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let z : E n := (1 - α)⁻¹ • (y - α • x)
      have hz_ball : z ∈ Metric.ball (0 : E n) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hα1).le),
          inv_mul_lt_iff₀ (sub_pos.mpr hα1)]
        exact hy
      have hy_eq : y = (1 - α) • z + α • x := by
        dsimp [z]; rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hα1).ne', one_smul]; abel
      rw [hy_eq]
      exact P.convex (hr_sub hz_ball) hxP (sub_pos.mpr hα1).le hα0.le (by ring)
    refine ⟨α • x, hmem_int, ?_⟩
    dsimp only
    rw [real_inner_smul_right, real_inner_comm, hx_eq]; dsimp [α]; field_simp [hTpos.ne']

private lemma continuousOn_sectionVol {n : ℕ} {P : ConvexBody (E n)} (hP : HasOriginInInterior P)
    {e : E n} (he : ‖e‖ = 1) :
    ContinuousOn (sectionVol P e) (Set.Ioo (-supportFn P (-e)) (supportFn P e)) := by
  set I : Set ℝ := Set.Ioo (-supportFn P (-e)) (supportFn P e)
  have hconv : ConvexOn ℝ I (fun t => -Real.log (sectionVol P e t)) := by
    refine ⟨convex_Ioo _ _, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have ha_eq : a = 1 - b := by linarith
    have hb1 : b < 1 := by linarith
    have hsub : (1 - b) • sectionSet P e t₁ + b • sectionSet P e t₂ ⊆
        sectionSet P e ((1 - b) * t₁ + b * t₂) := by
      rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
      change (((1 - b) • y₁ + b • y₂ : (ℝ ∙ e)ᗮ) : E n) + ((1 - b) * t₁ + b * t₂) • e ∈ P
      have heq : (((1 - b) • y₁ + b • y₂ : (ℝ ∙ e)ᗮ) : E n) + ((1 - b) * t₁ + b * t₂) • e =
          (1 - b) • ((y₁ : E n) + t₁ • e) + b • ((y₂ : E n) + t₂ • e) := by
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]; module
      rw [heq]
      exact P.convex hy₁ hy₂ (sub_pos.mpr hb1).le hb_pos.le (by ring)
    have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := sectionSet P e t₁)
      (B := sectionSet P e t₂) (sectionSet_isClosed P e t₂).measurableSet.nullMeasurableSet
      hb_pos hb1
    have hle_enn := hBM.trans (measure_mono hsub)
    have hpos1 : 0 < sectionVol P e t₁ := sectionVol_pos_of_mem_Ioo hP he ht₁
    have hpos2 : 0 < sectionVol P e t₂ := sectionVol_pos_of_mem_Ioo hP he ht₂
    have hposm : 0 < sectionVol P e ((1 - b) * t₁ + b * t₂) :=
      sectionVol_pos_of_mem_Ioo hP he (convex_Ioo _ _ ht₁ ht₂ (sub_pos.mpr hb1).le hb_pos.le (by ring))
    have hle_real : sectionVol P e t₁ ^ (1 - b) * sectionVol P e t₂ ^ b ≤
        sectionVol P e ((1 - b) * t₁ + b * t₂) := by
      have h1 := ENNReal.toReal_mono (P.isBounded.volume_hyperplaneSection_lt_top e _).ne hle_enn
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1
      exact h1
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hpos1 _) (Real.rpow_pos_of_pos hpos2 _))
      hle_real
    rw [Real.log_mul (Real.rpow_pos_of_pos hpos1 _).ne' (Real.rpow_pos_of_pos hpos2 _).ne',
      Real.log_rpow hpos1, Real.log_rpow hpos2] at hlog
    rw [ha_eq]
    simp only [smul_eq_mul]
    linarith
  have hcont_neglog : ContinuousOn (fun t => -Real.log (sectionVol P e t)) I :=
    hconv.continuousOn isOpen_Ioo
  refine (Real.continuous_exp.comp_continuousOn hcont_neglog.neg).congr fun t ht => ?_
  simp only [Function.comp_apply, Pi.neg_apply, neg_neg]
  exact (Real.exp_log (sectionVol_pos_of_mem_Ioo hP he ht)).symm

private lemma volume_halfPos_eq_intervalIntegral {n : ℕ} (P : ConvexBody (E n))
    {e : E n} (he : ‖e‖ = 1) {B : ℝ} (hB0 : 0 ≤ B) (hB : supportFn P e ≤ B) :
    volume.real {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} = ∫ t in (0 : ℝ)..B, sectionVol P e t := by
  have hsep : {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} = {y ∈ (P : Set (E n)) | ⟪e, y⟫ ∈ Set.Ioc 0 B} := by
    ext y
    refine and_congr_right fun hy => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rw [real_inner_comm]; exact (inner_le_supportFn hy e).trans hB
  rw [hsep, measureReal_def, TauCeti.volume_sep_inner_mem_eq_setLIntegral e he
      P.isClosed.measurableSet.nullMeasurableSet measurableSet_Ioc,
    ← integral_toReal (TauCeti.aemeasurable_volume_hyperplaneSection e
        P.isClosed.measurableSet.nullMeasurableSet).restrict
      (Eventually.of_forall fun t => P.isBounded.volume_hyperplaneSection_lt_top e t),
    intervalIntegral.integral_of_le hB0]
  rfl

private lemma sectionVol_neg_dir {n : ℕ} (P : ConvexBody (E n)) (e : E n) (s : ℝ) :
    sectionVol P e (-s) = sectionVol P (-e) s := by
  have hsub_eq : (ℝ ∙ (-e))ᗮ = (ℝ ∙ e)ᗮ := by
    ext x; simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_left]
  let equiv : (ℝ ∙ (-e))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ := LinearIsometryEquiv.ofEq _ _ hsub_eq
  have hmp : MeasurePreserving equiv volume volume := equiv.measurePreserving
  have hpre : equiv ⁻¹' sectionSet P e (-s) = sectionSet P (-e) s := by
    ext y
    change ((y : E n) + (-s) • e ∈ P) ↔ ((y : E n) + s • (-e) ∈ P)
    rw [neg_smul, smul_neg]
  rw [sectionVol, sectionVol, measureReal_def, measureReal_def, ← hpre,
    hmp.measure_preimage (sectionSet_isClosed P e (-s)).measurableSet.nullMeasurableSet]

private lemma volume_halfNeg_eq_intervalIntegral {n : ℕ} (P : ConvexBody (E n))
    {e : E n} (he : ‖e‖ = 1) {B : ℝ} (hB0 : 0 ≤ B) (hB : supportFn P (-e) ≤ B) :
    volume.real {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0} = ∫ s in (0 : ℝ)..B, sectionVol P e (-s) := by
  have hneg_norm : ‖-e‖ = 1 := by simpa using he
  have h1 := volume_halfPos_eq_intervalIntegral P hneg_norm hB0 hB
  have hset : {y ∈ (P : Set (E n)) | 0 < ⟪-e, y⟫} = {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0} := by
    ext y; simp [inner_neg_left]
  rw [hset] at h1
  rw [h1]
  refine intervalIntegral.integral_congr fun s _ => (sectionVol_neg_dir P e s).symm

private lemma vol_eq_halfPos_add_halfNeg {n : ℕ} (P : ConvexBody (E n)) {e : E n} (he : ‖e‖ = 1) :
    vol P = volume.real {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} +
      volume.real {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0} := by
  have hPos_m : MeasurableSet {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} := by
    show MeasurableSet ((P : Set (E n)) ∩ {y : E n | 0 < ⟪e, y⟫})
    exact P.isClosed.measurableSet.inter (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)).measurableSet
  have hNeg_m : MeasurableSet {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0} := by
    show MeasurableSet ((P : Set (E n)) ∩ {y : E n | ⟪e, y⟫ < 0})
    exact P.isClosed.measurableSet.inter (isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const).measurableSet
  have hZero_m : MeasurableSet {y ∈ (P : Set (E n)) | ⟪e, y⟫ = 0} := by
    show MeasurableSet ((P : Set (E n)) ∩ {y : E n | ⟪e, y⟫ = 0})
    exact P.isClosed.measurableSet.inter (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const).measurableSet
  have hZero_null : volume {y ∈ (P : Set (E n)) | ⟪e, y⟫ = 0} = 0 := by
    have h1 := TauCeti.volume_sep_inner_mem_eq_setLIntegral e he
      P.isClosed.measurableSet.nullMeasurableSet (measurableSet_singleton (0 : ℝ))
    have hset : {y ∈ (P : Set (E n)) | ⟪e, y⟫ = 0} = {y ∈ (P : Set (E n)) | ⟪e, y⟫ ∈ ({0} : Set ℝ)} := by
      ext y; simp
    rw [hset, h1, Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  have hunion : (P : Set (E n)) = ({y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} ∪
      {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0}) ∪ {y ∈ (P : Set (E n)) | ⟪e, y⟫ = 0} := by
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hy
      rcases lt_trichotomy ⟪e, y⟫ 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hy, h⟩)
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl (Or.inl ⟨hy, h⟩)
    · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
  have hdisj1 : Disjoint {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2 h2.2
  have hdisj2 : Disjoint ({y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} ∪ {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0})
      {y ∈ (P : Set (E n)) | ⟪e, y⟫ = 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with h | h <;> linarith [h.2, h2.2]
  have hfin1 : volume {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} ≠ ⊤ :=
    ne_top_of_le_ne_top P.isCompact.measure_lt_top.ne (measure_mono fun _ h => h.1)
  have hfin2 : volume {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0} ≠ ⊤ :=
    ne_top_of_le_ne_top P.isCompact.measure_lt_top.ne (measure_mono fun _ h => h.1)
  rw [vol]
  conv_lhs => rw [hunion]
  rw [measureReal_def, measure_union hdisj2 hZero_m, hZero_null, add_zero,
    measure_union hdisj1 hNeg_m, ENNReal.toReal_add hfin1 hfin2, measureReal_def, measureReal_def]

/-! ### Meyer–Pajor Steiner inequality for bisected polars -/

private lemma meyer_pajor_scalar_ineq {θ q : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hq : 0 < q) :
    q ^ θ ≤ 2 * ((1 - θ) ^ 2 + θ ^ 2 * q) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  -- Step 1: `1 / 2 ≤ (1 - θ)^(1 - θ) * θ^θ`, via weighted AM–GM on `(2*(1-θ))⁻¹` and `(2*θ)⁻¹`.
  have hhalf : (1 / 2 : ℝ) ≤ (1 - θ) ^ (1 - θ) * θ ^ θ := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
      (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * (1 - θ)))
      (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * θ)) (by ring)
    have hrhs : (1 - θ) * (2 * (1 - θ))⁻¹ + θ * (2 * θ)⁻¹ = 1 := by
      field_simp [h1θ.ne', hθ0.ne']; ring
    rw [hrhs] at hgm
    have hlhs : ((2 * (1 - θ))⁻¹) ^ (1 - θ) * ((2 * θ)⁻¹) ^ θ =
        (2 * ((1 - θ) ^ (1 - θ) * θ ^ θ))⁻¹ := by
      rw [Real.inv_rpow (by linarith), Real.inv_rpow (by linarith),
        Real.mul_rpow (by norm_num) h1θ.le, Real.mul_rpow (by norm_num) hθ0.le,
        ← mul_inv, mul_mul_mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        sub_add_cancel, Real.rpow_one]
    rw [hlhs, inv_le_one₀ (mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos h1θ _)
      (Real.rpow_pos_of_pos hθ0 _)))] at hgm
    linarith
  -- Step 2: weighted AM–GM on `(1 - θ)` and `θ * q` with weights `1 - θ` and `θ`.
  have hgm2 := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le h1θ.le (mul_pos hθ0 hq).le (by ring)
  rw [Real.mul_rpow hθ0.le hq.le] at hgm2
  have hcalc : (1 - θ) ^ (1 - θ) * (θ ^ θ * q ^ θ) = ((1 - θ) ^ (1 - θ) * θ ^ θ) * q ^ θ := by ring
  rw [hcalc] at hgm2
  have hrhs2 : (1 - θ) * (1 - θ) + θ * (θ * q) = (1 - θ) ^ 2 + θ ^ 2 * q := by ring
  rw [hrhs2] at hgm2
  have hlow : (1 / 2 : ℝ) * q ^ θ ≤ ((1 - θ) ^ (1 - θ) * θ ^ θ) * q ^ θ :=
    mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hq.le _)
  linarith

private lemma sectionSet_polar_steiner_subset {n : ℕ} {L : ConvexBody (E n)}
    (hL : HasOriginInInterior L) {e : E n} (he : ‖e‖ = 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    let S := L.steinerSymmetral e
    let hS := zero_mem_interior_steinerSymmetral hL e
    let θ : ℝ := t / (t + s)
    let r : ℝ := 2 * t * s / (t + s)
    (1 - θ) • sectionSet (polarBody L hL) e t + θ • sectionSet (polarBody L hL) e (-s) ⊆
      sectionSet (polarBody S hS) e r := by
  intro S hS θ r
  have he_ne : e ≠ 0 := by intro h; simp [h] at he
  have hts : 0 < t + s := add_pos ht hs
  have h1θt : (1 - θ) * t = r / 2 := by dsimp [θ, r]; field_simp [hts.ne']; ring
  have hθs : θ * s = r / 2 := by dsimp [θ, r]; field_simp [hts.ne']
  rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩ x hxS
  rw [← SetLike.mem_coe, ConvexBody.coe_steinerSymmetral,
    Set.mem_steinerSymmetral_iff_midpoint he_ne L.isCompact L.convex] at hxS
  obtain ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩ := hxS
  let z : E n := EuclideanGeometry.orthComplProj e x₁
  let a : ℝ := ⟪e, x₁⟫
  let b : ℝ := ⟪e, x₂⟫
  have hx1_eq : x₁ = z + a • e := by
    dsimp [z, a]; rw [EuclideanGeometry.orthComplProj_apply, he, one_pow, div_one]; abel
  have hx2_eq : x₂ = z + b • e := by
    dsimp [z, b]; rw [hproj, EuclideanGeometry.orthComplProj_apply, he, one_pow, div_one]; abel
  have hrx2_eq : EuclideanGeometry.orthReflection e x₂ = z - b • e := by
    rw [EuclideanGeometry.orthReflection_apply_of_norm_eq_one he, hx2_eq]
    have hze : ⟪e, z⟫ = 0 := by
      dsimp [z]; rw [EuclideanGeometry.orthComplProj_apply, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    rw [inner_add_right, hze, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    module
  have hmid_eq : (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection e x₂) =
      z + ((a - b) / 2) • e := by
    rw [hx1_eq, hrx2_eq]; module
  have hze : ⟪z, e⟫ = 0 := by
    dsimp [z]; rw [EuclideanGeometry.orthComplProj_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he, real_inner_comm]; ring
  have hy1e : ⟪e, (y₁ : E n)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₁.2
  have hy2e : ⟪e, (y₂ : E n)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₂.2
  have hle1 : ⟪z, (y₁ : E n)⟫ + a * t ≤ 1 := by
    have h := hy₁ x₁ hx₁
    rw [hx1_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, hze, hy1e] at h
    linarith
  have hle2 : ⟪z, (y₂ : E n)⟫ - b * s ≤ 1 := by
    have h := hy₂ x₂ hx₂
    rw [hx2_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, hze, hy2e] at h
    linarith
  have hθ0 : 0 ≤ θ := (div_pos ht hts).le
  have h1θ0 : 0 ≤ 1 - θ := by dsimp [θ]; rw [sub_nonneg, div_le_one hts]; linarith
  rw [hmid_eq]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, hze, hy1e, hy2e]
  have hkey : (1 - θ) * ⟪z, (y₁ : E n)⟫ + θ * ⟪z, (y₂ : E n)⟫ + (a - b) / 2 * (r * 1 ^ 2) =
      (1 - θ) * (⟪z, (y₁ : E n)⟫ + a * t) + θ * (⟪z, (y₂ : E n)⟫ - b * s) := by
    have hterm : (a - b) / 2 * (r * 1 ^ 2) = a * ((1 - θ) * t) - b * (θ * s) := by
      rw [h1θt, hθs]; ring
    rw [hterm]; ring
  nlinarith

/-- **Meyer–Pajor (1990) Steiner polar volume inequality**: if `eᗮ` bisects `L°` in volume,
then `V(L°) ≤ V((L.steinerSymmetral e)°)`. -/
private lemma vol_polar_le_vol_polar_steinerSymmetral_of_bisect {n : ℕ} {L : ConvexBody (E n)}
    (hL : HasOriginInInterior L) {e : E n} (he : ‖e‖ = 1)
    (hbisect : volume.real {y ∈ (polarBody L hL : Set (E n)) | 0 < ⟪e, y⟫} =
      volume.real {y ∈ (polarBody L hL : Set (E n)) | ⟪e, y⟫ < 0}) :
    vol (polarBody L hL) ≤
      vol (polarBody (L.steinerSymmetral e) (zero_mem_interior_steinerSymmetral hL e)) := by
  let P : ConvexBody (E n) := polarBody L hL
  have hP : HasOriginInInterior P := by
    rw [show P = L.polarBody hL from polarBody_eq_paperLib L hL]
    exact L.zero_mem_interior_polarBody hL
  let S : ConvexBody (E n) := L.steinerSymmetral e
  have hS : HasOriginInInterior S := zero_mem_interior_steinerSymmetral hL e
  let Q : ConvexBody (E n) := polarBody S hS
  have hQ : HasOriginInInterior Q := by
    rw [show Q = S.polarBody hS from polarBody_eq_paperLib S hS]
    exact S.zero_mem_interior_polarBody hS
  -- Since `S` is invariant under `orthReflection e`, so is `Q = S°`, hence `eᗮ` bisects `Q`!
  have hQ_bisect : volume.real {y ∈ (Q : Set (E n)) | 0 < ⟪e, y⟫} =
      volume.real {y ∈ (Q : Set (E n)) | ⟪e, y⟫ < 0} := by
    have hR := orthReflection_image_polarBody hS (ConvexBody.orthReflection_image_steinerSymmetral e L)
    have hmp := EuclideanGeometry.measurePreserving_orthReflection (E := E n) e
    have hpre : EuclideanGeometry.orthReflection e ⁻¹' {y ∈ (Q : Set (E n)) | 0 < ⟪e, y⟫} =
        {y ∈ (Q : Set (E n)) | ⟪e, y⟫ < 0} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, EuclideanGeometry.inner_orthReflection_self_right]
      refine and_congr ?_ (by constructor <;> intro h <;> linarith)
      constructor
      · intro hy
        have h1 : EuclideanGeometry.orthReflection e (EuclideanGeometry.orthReflection e y) ∈ (Q : Set (E n)) := by
          rw [← hR]; exact ⟨_, hy, rfl⟩
        simpa [EuclideanGeometry.orthReflection_orthReflection] using h1
      · intro hy; rw [← hR]; exact ⟨y, hy, rfl⟩
    have hmeas : MeasurableSet {y ∈ (Q : Set (E n)) | 0 < ⟪e, y⟫} := by
      show MeasurableSet ((Q : Set (E n)) ∩ {y : E n | 0 < ⟪e, y⟫})
      exact Q.isClosed.measurableSet.inter
        (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)).measurableSet
    rw [measureReal_def, measureReal_def, ← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  have hV_P_half : volume.real {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} = vol P / 2 := by
    linarith [vol_eq_halfPos_add_halfNeg P he, hbisect]
  have hV_Q_half : volume.real {y ∈ (Q : Set (E n)) | 0 < ⟪e, y⟫} = vol Q / 2 := by
    linarith [vol_eq_halfPos_add_halfNeg Q he, hQ_bisect]
  -- Define `gPos`, `gNeg`, `aS`, `FPos`, `FNeg`.
  let Tpos : ℝ := supportFn P e
  let Tneg : ℝ := supportFn P (-e)
  have hTpos : 0 < Tpos := supportOnSphere_pos_of_hasOriginInInterior hP ⟨e, by simp [he]⟩
  have hTneg : 0 < Tneg := supportOnSphere_pos_of_hasOriginInInterior hP ⟨-e, by simp [he]⟩
  let gPos : ℝ → ℝ := fun t => sectionVol P e t
  let gNeg : ℝ → ℝ := fun s => sectionVol P e (-s)
  let aS : ℝ → ℝ := fun r => sectionVol Q e r
  have hgPos_pos : ∀ t ∈ Set.Ioo 0 Tpos, 0 < gPos t := fun t ht =>
    sectionVol_pos_of_mem_Ioo hP he ⟨by linarith [ht.1], ht.2⟩
  have hgNeg_pos : ∀ s ∈ Set.Ioo 0 Tneg, 0 < gNeg s := fun s hs =>
    sectionVol_pos_of_mem_Ioo hP he ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hgPos_cont : ContinuousOn gPos (Set.Ioo 0 Tpos) :=
    (continuousOn_sectionVol hP he).mono fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hgNeg_cont : ContinuousOn gNeg (Set.Ioo 0 Tneg) :=
    ((continuousOn_sectionVol hP he).comp continuous_neg.continuousOn fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  let FPos : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, gPos u
  let FNeg : ℝ → ℝ := fun s => ∫ v in (0 : ℝ)..s, gNeg v
  have hgNeg_eq : gNeg = sectionVol P (-e) := funext fun s => sectionVol_neg_dir P e s
  have hFPos_int : ∀ t : ℝ, IntervalIntegrable gPos volume 0 t :=
    fun t => intervalIntegrable_sectionVol P e 0 t
  have hFNeg_int : ∀ s : ℝ, IntervalIntegrable gNeg volume 0 s := fun s => by
    rw [hgNeg_eq]; exact intervalIntegrable_sectionVol P (-e) 0 s
  have hFPos_deriv : ∀ t ∈ Set.Ioo 0 Tpos, HasDerivAt FPos (gPos t) t := fun t ht => by
    have hcontAt : ContinuousAt gPos t := hgPos_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
    exact intervalIntegral.integral_hasDerivAt_right (hFPos_int t)
      (hgPos_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hcontAt
  have hFNeg_deriv : ∀ s ∈ Set.Ioo 0 Tneg, HasDerivAt FNeg (gNeg s) s := fun s hs => by
    have hcontAt : ContinuousAt gNeg s := hgNeg_cont.continuousAt (isOpen_Ioo.mem_nhds hs)
    exact intervalIntegral.integral_hasDerivAt_right (hFNeg_int s)
      (hgNeg_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs) hcontAt
  have hFPos_cont : Continuous FPos :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_sectionVol P e a b) 0
  have hFNeg_cont : Continuous FNeg :=
    intervalIntegral.continuous_primitive (fun a b => by
      rw [hgNeg_eq]; exact intervalIntegrable_sectionVol P (-e) a b) 0
  have hFPos_strict : StrictMonoOn FPos (Set.Icc 0 Tpos) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Tpos) hFPos_cont.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      rw [(hFPos_deriv t ht).deriv]
      exact hgPos_pos t ht
  have hFNeg_strict : StrictMonoOn FNeg (Set.Icc 0 Tneg) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Tneg) hFNeg_cont.continuousOn fun s hs => by
      rw [interior_Icc] at hs
      rw [(hFNeg_deriv s hs).deriv]
      exact hgNeg_pos s hs
  have hFPos_0 : FPos 0 = 0 := intervalIntegral.integral_same
  have hFNeg_0 : FNeg 0 = 0 := intervalIntegral.integral_same
  have hFPos_T : FPos Tpos = vol P / 2 := by
    rw [← hV_P_half]; exact (volume_halfPos_eq_intervalIntegral P he hTpos.le le_rfl).symm
  have hFNeg_T : FNeg Tneg = vol P / 2 := by
    rw [← hV_P_half, hbisect]; exact (volume_halfNeg_eq_intervalIntegral P he hTneg.le le_rfl).symm
  -- Build the `C¹` transport map `φ : (0, Tpos) → (0, Tneg)` with `FNeg (φ t) = FPos t`.
  have hFNeg_surj : ∀ y ∈ Set.Ioo (0 : ℝ) (vol P / 2), ∃ s ∈ Set.Ioo 0 Tneg, FNeg s = y := by
    intro y hy
    have hmem : y ∈ Set.Icc (FNeg 0) (FNeg Tneg) := by rw [hFNeg_0, hFNeg_T]; exact ⟨hy.1.le, hy.2.le⟩
    obtain ⟨s, hsIcc, hsy⟩ := intermediate_value_Icc hTneg.le hFNeg_cont.continuousOn hmem
    refine ⟨s, ⟨lt_of_le_of_ne hsIcc.1 ?_, lt_of_le_of_ne hsIcc.2 ?_⟩, hsy⟩
    · intro h0; subst h0; linarith [hFNeg_0, hy.1]
    · intro hT; subst hT; linarith [hFNeg_T, hy.2]
  let FNegInv : ℝ → ℝ := fun y =>
    if hy : y ∈ Set.Ioo (0 : ℝ) (vol P / 2) then Classical.choose (hFNeg_surj y hy) else 0
  have hFNegInv_mem : ∀ y ∈ Set.Ioo (0 : ℝ) (vol P / 2), FNegInv y ∈ Set.Ioo 0 Tneg := fun y hy => by
    simp only [FNegInv, hy, ↓reduceDIte]; exact (Classical.choose_spec (hFNeg_surj y hy)).1
  have hFNegInv_eq : ∀ y ∈ Set.Ioo (0 : ℝ) (vol P / 2), FNeg (FNegInv y) = y := fun y hy => by
    simp only [FNegInv, hy, ↓reduceDIte]; exact (Classical.choose_spec (hFNeg_surj y hy)).2
  have hFNegInv_contAt : ∀ y ∈ Set.Ioo (0 : ℝ) (vol P / 2), ContinuousAt FNegInv y := by
    intro y hy
    set s₀ := FNegInv y
    have hs₀ : s₀ ∈ Set.Ioo 0 Tneg := hFNegInv_mem y hy
    have hFs₀ : FNeg s₀ = y := hFNegInv_eq y hy
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δs : ℝ := min (ε / 2) (min (s₀ / 2) ((Tneg - s₀) / 2))
    have hδs : 0 < δs := lt_min (half_pos hε) (lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2)))
    have hlo_mem : s₀ - δs ∈ Set.Ioo 0 Tneg :=
      ⟨by linarith [min_le_right (ε / 2) (min (s₀ / 2) ((Tneg - s₀) / 2)), min_le_left (s₀ / 2) ((Tneg - s₀) / 2), hs₀.1],
       by linarith [hs₀.2]⟩
    have hhi_mem : s₀ + δs ∈ Set.Ioo 0 Tneg :=
      ⟨by linarith [hs₀.1],
       by linarith [min_le_right (ε / 2) (min (s₀ / 2) ((Tneg - s₀) / 2)), min_le_right (s₀ / 2) ((Tneg - s₀) / 2), hs₀.2]⟩
    have hylo : FNeg (s₀ - δs) < y := by
      rw [← hFs₀]; exact hFNeg_strict (Set.Ioo_subset_Icc_self hlo_mem) (Set.Ioo_subset_Icc_self hs₀) (by linarith)
    have hyhi : y < FNeg (s₀ + δs) := by
      rw [← hFs₀]; exact hFNeg_strict (Set.Ioo_subset_Icc_self hs₀) (Set.Ioo_subset_Icc_self hhi_mem) (by linarith)
    let η : ℝ := min (min (y - FNeg (s₀ - δs)) (FNeg (s₀ + δs) - y)) (min y (vol P / 2 - y))
    have hη : 0 < η := lt_min (lt_min (sub_pos.mpr hylo) (sub_pos.mpr hyhi))
      (lt_min hy.1 (sub_pos.mpr hy.2))
    refine ⟨η, hη, fun y' hy' => ?_⟩
    rw [Real.dist_eq] at hy' ⊢
    have hη1 := min_le_left (min (y - FNeg (s₀ - δs)) (FNeg (s₀ + δs) - y)) (min y (vol P / 2 - y))
    have hη2 := min_le_right (min (y - FNeg (s₀ - δs)) (FNeg (s₀ + δs) - y)) (min y (vol P / 2 - y))
    have hy'_mem : y' ∈ Set.Ioo (0 : ℝ) (vol P / 2) :=
      ⟨by linarith [(abs_lt.mp hy').1, min_le_left y (vol P / 2 - y)],
       by linarith [(abs_lt.mp hy').2, min_le_right y (vol P / 2 - y)]⟩
    have hs'_mem := hFNegInv_mem y' hy'_mem
    have hFs' := hFNegInv_eq y' hy'_mem
    have hgt : s₀ - δs < FNegInv y' := by
      by_contra hle; push Not at hle
      have h1 : y' ≤ FNeg (s₀ - δs) := by
        rw [← hFs']
        exact hFNeg_strict.monotoneOn (Set.Ioo_subset_Icc_self hs'_mem) (Set.Ioo_subset_Icc_self hlo_mem) hle
      linarith [(abs_lt.mp hy').1, min_le_left (y - FNeg (s₀ - δs)) (FNeg (s₀ + δs) - y)]
    have hlt : FNegInv y' < s₀ + δs := by
      by_contra hge; push Not at hge
      have h1 : FNeg (s₀ + δs) ≤ y' := by
        rw [← hFs']
        exact hFNeg_strict.monotoneOn (Set.Ioo_subset_Icc_self hhi_mem) (Set.Ioo_subset_Icc_self hs'_mem) hge
      linarith [(abs_lt.mp hy').2, min_le_right (y - FNeg (s₀ - δs)) (FNeg (s₀ + δs) - y)]
    rw [abs_lt]
    have hδ_le : δs ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hFNegInv_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) (vol P / 2),
      HasDerivAt FNegInv (gNeg (FNegInv y))⁻¹ y := fun y hy => by
    have hmem := hFNegInv_mem y hy
    refine (hFNeg_deriv (FNegInv y) hmem).of_local_left_inverse (hFNegInv_contAt y hy)
      (hgNeg_pos _ hmem).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact hFNegInv_eq z hz
  let φ : ℝ → ℝ := FNegInv ∘ FPos
  have hFPos_mem : ∀ t ∈ Set.Ioo 0 Tpos, FPos t ∈ Set.Ioo (0 : ℝ) (vol P / 2) := fun t ht =>
    ⟨by rw [← hFPos_0]; exact hFPos_strict (Set.left_mem_Icc.mpr hTpos.le) (Set.Ioo_subset_Icc_self ht) ht.1,
     by rw [← hFPos_T]; exact hFPos_strict (Set.Ioo_subset_Icc_self ht) (Set.right_mem_Icc.mpr hTpos.le) ht.2⟩
  have hφ_mem : ∀ t ∈ Set.Ioo 0 Tpos, φ t ∈ Set.Ioo 0 Tneg := fun t ht =>
    hFNegInv_mem (FPos t) (hFPos_mem t ht)
  have hφ_deriv : ∀ t ∈ Set.Ioo 0 Tpos, HasDerivAt φ (gPos t / gNeg (φ t)) t := fun t ht => by
    have h1 := (hFNegInv_deriv (FPos t) (hFPos_mem t ht)).comp t (hFPos_deriv t ht)
    refine h1.congr_deriv ?_; dsimp only [φ, Function.comp_apply]; ring
  -- Define `r(t) = 2 * t * φ(t) / (t + φ(t))` and check `aS (r t) * r'(t) ≥ gPos t` on `(0, Tpos)`.
  let r : ℝ → ℝ := fun t => 2 * t * φ t / (t + φ t)
  let r' : ℝ → ℝ := fun t => 2 * ((φ t) ^ 2 + t ^ 2 * (gPos t / gNeg (φ t))) / (t + φ t) ^ 2
  have hr_deriv : ∀ t ∈ Set.Ioo 0 Tpos, HasDerivAt r (r' t) t := fun t ht => by
    have hφt := hφ_mem t ht
    have hsum_pos : 0 < t + φ t := add_pos ht.1 hφt.1
    have hnum : HasDerivAt (fun x => 2 * x * φ x) (2 * φ t + 2 * t * (gPos t / gNeg (φ t))) t := by
      have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul (hφ_deriv t ht)
      refine h1.congr_deriv ?_; simp only [id_eq, mul_one]
    have hden : HasDerivAt (fun x => x + φ x) (1 + gPos t / gNeg (φ t)) t :=
      (hasDerivAt_id t).add (hφ_deriv t ht)
    refine (hnum.div hden hsum_pos.ne').congr_deriv ?_
    dsimp only [r']; field_simp [hsum_pos.ne']; ring
  have hr'_pos : ∀ t ∈ Set.Ioo 0 Tpos, 0 < r' t := fun t ht => by
    have hφt := hφ_mem t ht
    dsimp only [r']
    exact div_pos (mul_pos (by norm_num) (add_pos (pow_pos hφt.1 2)
      (mul_pos (pow_pos ht.1 2) (div_pos (hgPos_pos t ht) (hgNeg_pos _ hφt)))))
      (pow_pos (add_pos ht.1 hφt.1) 2)
  have hpointwise : ∀ t ∈ Set.Ioo 0 Tpos, gPos t ≤ aS (r t) * r' t := by
    intro t ht
    have hφt := hφ_mem t ht
    have hts : 0 < t + φ t := add_pos ht.1 hφt.1
    let θ : ℝ := t / (t + φ t)
    have hθ0 : 0 < θ := div_pos ht.1 hts
    have hθ1 : θ < 1 := (div_lt_one hts).mpr (by linarith [hφt.1])
    have h1θ : 1 - θ = φ t / (t + φ t) := by dsimp [θ]; field_simp [hts.ne']; ring
    have hsub := sectionSet_polar_steiner_subset hL he ht.1 hφt.1
    have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := sectionSet P e t)
      (B := sectionSet P e (-φ t)) (sectionSet_isClosed P e (-φ t)).measurableSet.nullMeasurableSet
      hθ0 hθ1
    have hle_enn := hBM.trans (measure_mono hsub)
    have ha_ge : (gPos t) ^ (1 - θ) * (gNeg (φ t)) ^ θ ≤ aS (r t) := by
      have h1 := ENNReal.toReal_mono (Q.isBounded.volume_hyperplaneSection_lt_top e (r t)).ne hle_enn
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1
      exact h1
    let q : ℝ := gPos t / gNeg (φ t)
    have hq_pos : 0 < q := div_pos (hgPos_pos t ht) (hgNeg_pos _ hφt)
    have hr'_eq : r' t = 2 * ((1 - θ) ^ 2 + θ ^ 2 * q) := by
      dsimp only [r', q]; rw [h1θ]; dsimp only [θ]; field_simp [hts.ne']
    have hsc := meyer_pajor_scalar_ineq hθ0 hθ1 hq_pos
    rw [← hr'_eq] at hsc
    have hgp_pos : 0 < gPos t := hgPos_pos t ht
    have hgn_pos : 0 < gNeg (φ t) := hgNeg_pos _ hφt
    have hprod : ((gPos t) ^ (1 - θ) * (gNeg (φ t)) ^ θ) * q ^ θ = gPos t := by
      rw [mul_assoc, ← Real.mul_rpow hgn_pos.le hq_pos.le]
      have hmul : gNeg (φ t) * q = gPos t := mul_div_cancel₀ _ hgn_pos.ne'
      rw [hmul, ← Real.rpow_add hgp_pos, sub_add_cancel, Real.rpow_one]
    calc gPos t = ((gPos t) ^ (1 - θ) * (gNeg (φ t)) ^ θ) * q ^ θ := hprod.symm
      _ ≤ aS (r t) * r' t := mul_le_mul ha_ge hsc (Real.rpow_nonneg hq_pos.le _)
          (sectionVol_nonneg Q e (r t))
  -- Integrate over `[ε, Tpos - ε]` using u-substitution (`integral_comp_mul_deriv_of_deriv_nonneg`)!
  have hsub_le : ∀ ε : ℝ, 0 < ε → ε < Tpos / 2 → FPos (Tpos - ε) - FPos ε ≤ vol Q / 2 := by
    intro ε hε0 hε_half
    have hle_ab : ε ≤ Tpos - ε := by linarith
    have hsub_Ioo : Set.uIcc ε (Tpos - ε) ⊆ Set.Ioo 0 Tpos := by
      rw [Set.uIcc_of_le hle_ab]; intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hr_cont : ContinuousOn r (Set.uIcc ε (Tpos - ε)) := fun t ht =>
      (hr_deriv t (hsub_Ioo ht)).continuousAt.continuousWithinAt
    have hr_hasDeriv : ∀ t ∈ Set.Ioo (min ε (Tpos - ε)) (max ε (Tpos - ε)), HasDerivAt r (r' t) t :=
      fun t ht => hr_deriv t (hsub_Ioo (Set.Ioo_subset_Icc_self (by simpa [Set.uIcc] using ht)))
    have hr'_nn : ∀ t ∈ Set.Ioo (min ε (Tpos - ε)) (max ε (Tpos - ε)), 0 ≤ r' t :=
      fun t ht => (hr'_pos t (hsub_Ioo (Set.Ioo_subset_Icc_self (by simpa [Set.uIcc] using ht)))).le
    have hchg := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := aS)
      hr_cont hr_hasDeriv hr'_nn
    have hint_rhs : IntervalIntegrable (fun t => aS (r t) * r' t) volume ε (Tpos - ε) :=
      (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := aS)
        hr_cont hr_hasDeriv hr'_nn).mpr (intervalIntegrable_sectionVol Q e (r ε) (r (Tpos - ε)))
    have hint_lhs : IntervalIntegrable gPos volume ε (Tpos - ε) :=
      intervalIntegrable_sectionVol P e ε (Tpos - ε)
    have hmono : ∫ t in ε..(Tpos - ε), gPos t ≤ ∫ t in ε..(Tpos - ε), aS (r t) * r' t :=
      intervalIntegral.integral_mono_on hle_ab hint_lhs hint_rhs fun t ht =>
        hpointwise t (hsub_Ioo (by rwa [Set.uIcc_of_le hle_ab]))
    have hF_diff : FPos (Tpos - ε) - FPos ε = ∫ t in ε..(Tpos - ε), gPos t := by
      dsimp only [FPos]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sectionVol P e 0 ε) (intervalIntegrable_sectionVol P e ε (Tpos - ε))
      linarith
    have hr_lo : 0 ≤ r ε := by
      have hφ_e := hφ_mem ε ⟨hε0, by linarith⟩
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hφ_e.1.le) (add_pos hε0 hφ_e.1).le
    have hr_le : r ε ≤ r (Tpos - ε) := by
      have hm : MonotoneOn r (Set.Icc ε (Tpos - ε)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by rwa [Set.uIcc_of_le hle_ab] at hr_cont)
          (fun t ht => (hr_deriv t (hsub_Ioo (by rw [Set.uIcc_of_le hle_ab]; exact interior_subset ht))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hr_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv]
            exact (hr'_pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)
      exact hm (Set.left_mem_Icc.mpr hle_ab) (Set.right_mem_Icc.mpr hle_ab) hle_ab
    let B : ℝ := max (r (Tpos - ε)) (supportFn Q e)
    have hB0 : 0 ≤ B := (hr_lo.trans hr_le).trans (le_max_left _ _)
    have hBQ : supportFn Q e ≤ B := le_max_right _ _
    have hint_le_B : ∫ u in r ε..r (Tpos - ε), aS u ≤ ∫ u in (0 : ℝ)..B, aS u := by
      have h1 : ∫ u in (0 : ℝ)..r ε, aS u ≥ 0 :=
        intervalIntegral.integral_nonneg hr_lo fun u _ => sectionVol_nonneg Q e u
      have h2 : ∫ u in r (Tpos - ε)..B, aS u ≥ 0 :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun u _ => sectionVol_nonneg Q e u
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sectionVol Q e 0 (r ε))
        (intervalIntegrable_sectionVol Q e (r ε) (r (Tpos - ε)))
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sectionVol Q e 0 (r (Tpos - ε)))
        (intervalIntegrable_sectionVol Q e (r (Tpos - ε)) B)
      linarith
    have hQ_int : ∫ u in (0 : ℝ)..B, aS u = vol Q / 2 := by
      rw [← hV_Q_half]; exact (volume_halfPos_eq_intervalIntegral Q he hB0 hBQ).symm
    calc FPos (Tpos - ε) - FPos ε
        = ∫ t in ε..(Tpos - ε), gPos t := hF_diff
      _ ≤ ∫ t in ε..(Tpos - ε), aS (r t) * r' t := hmono
      _ = ∫ u in r ε..r (Tpos - ε), aS u := hchg
      _ ≤ ∫ u in (0 : ℝ)..B, aS u := hint_le_B
      _ = vol Q / 2 := hQ_int
  -- Pass to the limit `ε → 0⁺` via continuity of `FPos`.
  have hlim : Tendsto (fun k : ℕ => FPos (Tpos - Tpos / (4 * ((k : ℝ) + 1))) -
      FPos (Tpos / (4 * ((k : ℝ) + 1)))) atTop (𝓝 (FPos Tpos - FPos 0)) := by
    have hε_lim : Tendsto (fun k : ℕ => Tpos / (4 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : (fun k : ℕ => Tpos / (4 * ((k : ℝ) + 1))) = fun k : ℕ => (Tpos / 4) * ((k : ℝ) + 1)⁻¹ := by
        funext k; simp [div_eq_mul_inv]; ring
      rw [h2]; simpa using h1.const_mul (Tpos / 4)
    have h1 : Tendsto (fun k : ℕ => Tpos - Tpos / (4 * ((k : ℝ) + 1))) atTop (𝓝 Tpos) := by
      simpa using tendsto_const_nhds.sub hε_lim
    exact (hFPos_cont.continuousAt.tendsto.comp h1).sub (hFPos_cont.continuousAt.tendsto.comp hε_lim)
  have hhalf_le : vol P / 2 ≤ vol Q / 2 := by
    rw [← hFPos_T, ← sub_zero (FPos Tpos), ← hFPos_0]
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hpos : 0 < Tpos / (4 * ((k : ℝ) + 1)) := div_pos hTpos (by positivity)
    have hlt : Tpos / (4 * ((k : ℝ) + 1)) < Tpos / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hsub_le _ hpos hlt
  linarith

/-! ### Existence of a polar-bisecting translation along any direction -/

private lemma exists_translate_bisect_polar {n : ℕ} (hn2 : 2 ≤ n) {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) {e : E n} (he : ‖e‖ = 1) :
    ∃ c : ℝ, ∃ hc : c • e ∈ interior (K : Set (E n)),
      let L := translate K (-(c • e))
      let hL := hasOriginInInterior_translate_neg hc
      volume.real {y ∈ (polarBody L hL : Set (E n)) | 0 < ⟪e, y⟫} =
        volume.real {y ∈ (polarBody L hL : Set (E n)) | ⟪e, y⟫ < 0} := by
  classical
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  let b₀ : ℝ := sSup {c : ℝ | c • e ∈ interior (K : Set (E n))}
  let a₀ : ℝ := sInf {c : ℝ | c • e ∈ interior (K : Set (E n))}
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  obtain ⟨R, hR_pos, hR_sub⟩ := K.isBounded.exists_pos_norm_le
  have hbdd_above : BddAbove {c : ℝ | c • e ∈ interior (K : Set (E n))} := ⟨R, fun c hc => by
    have h1 := hR_sub (c • e) (interior_subset hc)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs] at h1
    exact (le_abs_self c).trans h1⟩
  have hbdd_below : BddBelow {c : ℝ | c • e ∈ interior (K : Set (E n))} := ⟨-R, fun c hc => by
    have h1 := hR_sub (c • e) (interior_subset hc)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs] at h1
    linarith [(abs_le.mp h1).1]⟩
  have h0_mem : (0 : ℝ) ∈ {c : ℝ | c • e ∈ interior (K : Set (E n))} := by
    change (0 : ℝ) • e ∈ interior (K : Set (E n)); rw [zero_smul]; exact hK
  have hb₀_pos : 0 < b₀ := by
    have hmem : (r / 2) • e ∈ interior (K : Set (E n)) :=
      interior_mono hr_sub (by
        rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, norm_smul, he,
          mul_one, Real.norm_of_nonneg (half_pos hr_pos).le]
        exact half_lt_self hr_pos)
    exact (half_pos hr_pos).trans_le (le_csSup hbdd_above hmem)
  have ha₀_neg : a₀ < 0 := by
    have hmem : (-(r / 2)) • e ∈ interior (K : Set (E n)) :=
      interior_mono hr_sub (by
        rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, norm_smul, he,
          mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos)]
        exact half_lt_self hr_pos)
    exact (csInf_le hbdd_below hmem).trans_lt (neg_lt_zero.mpr (half_pos hr_pos))
  have hopen_set : IsOpen {c : ℝ | c • e ∈ interior (K : Set (E n))} :=
    isOpen_interior.preimage (continuous_id.smul continuous_const)
  have hconv_set : Convex ℝ {c : ℝ | c • e ∈ interior (K : Set (E n))} := by
    intro c₁ hc₁ c₂ hc₂ s t hs ht hst
    change (s * c₁ + t * c₂) • e ∈ interior (K : Set (E n))
    rw [add_smul, mul_smul, mul_smul]
    exact K.convex.interior hc₁ hc₂ hs ht hst
  have hIoo_sub : ∀ c ∈ Set.Ioo a₀ b₀, c • e ∈ interior (K : Set (E n)) := by
    intro c hc
    obtain ⟨c₁, hc₁, hc₁_lt⟩ := exists_lt_of_csInf_lt ⟨0, h0_mem⟩ hc.1
    obtain ⟨c₂, hc₂, hc₂_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hc.2
    have hmem : c ∈ Set.Icc c₁ c₂ := ⟨hc₁_lt.le, hc₂_gt.le⟩
    exact (hconv_set.ordConnected.out hc₁ hc₂) hmem
  have hb₀_not : b₀ • e ∉ interior (K : Set (E n)) := fun hmem => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_set b₀ hmem
    have hmem' : b₀ + δ / 2 ∈ {c : ℝ | c • e ∈ interior (K : Set (E n))} :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    linarith [le_csSup hbdd_above hmem']
  have ha₀_not : a₀ • e ∉ interior (K : Set (E n)) := fun hmem => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_set a₀ hmem
    have hmem' : a₀ - δ / 2 ∈ {c : ℝ | c • e ∈ interior (K : Set (E n))} :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    linarith [csInf_le hbdd_below hmem']
  -- Define `Φ(c) = vol(P_c^+) - vol(P_c^-)` for `c ∈ (a₀, b₀)`.
  let Φ : ℝ → ℝ := fun c =>
    if hc : c • e ∈ interior (K : Set (E n)) then
      let P := polarBody (translate K (-(c • e))) (hasOriginInInterior_translate_neg hc)
      volume.real {y ∈ (P : Set (E n)) | 0 < ⟪e, y⟫} -
        volume.real {y ∈ (P : Set (E n)) | ⟪e, y⟫ < 0}
    else 0
  -- Helper: `volume.real (P_k ∩ H) → volume.real (P₀ ∩ H)` when `P_k → P₀` in `ConvexBody`.
  have htendsto_inter : ∀ {H : Set (E n)}, MeasurableSet H →
      ∀ {Pseq : ℕ → ConvexBody (E n)} {P₀ : ConvexBody (E n)},
      Tendsto Pseq atTop (𝓝 P₀) →
      Tendsto (fun k => volume.real ((Pseq k : Set (E n)) ∩ H)) atTop
        (𝓝 (volume.real ((P₀ : Set (E n)) ∩ H))) := by
    intro H hH Pseq P₀ hPlim
    have hsym := ConvexBody.tendsto_volume_real_symmDiff_of_tendsto hPlim
    rw [Metric.tendsto_atTop] at hsym ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsym ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hdist_le : |volume.real ((Pseq k : Set (E n)) ∩ H) - volume.real ((P₀ : Set (E n)) ∩ H)| ≤
        volume.real ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) := by
      have hfin_k : volume ((Pseq k : Set (E n)) ∩ H) ≠ ⊤ :=
        ne_top_of_le_ne_top (Pseq k).isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
      have hfin_0 : volume ((P₀ : Set (E n)) ∩ H) ≠ ⊤ :=
        ne_top_of_le_ne_top P₀.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
      have hfin_d : volume ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) ≠ ⊤ :=
        ne_top_of_le_ne_top
          ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
            ⟨(Pseq k).isCompact.measure_lt_top, P₀.isCompact.measure_lt_top⟩)).ne
          (measure_mono fun x hx => by
            rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact Or.inl h1
            · exact Or.inr h2)
      have hsub1 : (Pseq k : Set (E n)) ∩ H ⊆
          ((P₀ : Set (E n)) ∩ H) ∪ ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) := by
        intro x ⟨hxk, hxH⟩
        by_cases hx0 : x ∈ (P₀ : Set (E n))
        · exact Or.inl ⟨hx0, hxH⟩
        · exact Or.inr (Or.inl ⟨hxk, hx0⟩)
      have hsub2 : (P₀ : Set (E n)) ∩ H ⊆
          ((Pseq k : Set (E n)) ∩ H) ∪ ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) := by
        intro x ⟨hx0, hxH⟩
        by_cases hxk : x ∈ (Pseq k : Set (E n))
        · exact Or.inl ⟨hxk, hxH⟩
        · exact Or.inr (Or.inr ⟨hx0, hxk⟩)
      have h1 : volume.real ((Pseq k : Set (E n)) ∩ H) ≤
          volume.real ((P₀ : Set (E n)) ∩ H) + volume.real ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) := by
        have hm : volume ((Pseq k : Set (E n)) ∩ H) ≤
            volume ((P₀ : Set (E n)) ∩ H) + volume ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) :=
          (measure_mono hsub1).trans (measure_union_le _ _)
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_0, hfin_d⟩) hm
        rwa [ENNReal.toReal_add hfin_0 hfin_d] at htr
      have h2 : volume.real ((P₀ : Set (E n)) ∩ H) ≤
          volume.real ((Pseq k : Set (E n)) ∩ H) + volume.real ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) := by
        have hm : volume ((P₀ : Set (E n)) ∩ H) ≤
            volume ((Pseq k : Set (E n)) ∩ H) + volume ((Pseq k : Set (E n)) ∆ (P₀ : Set (E n))) :=
          (measure_mono hsub2).trans (measure_union_le _ _)
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_k, hfin_d⟩) hm
        rwa [ENNReal.toReal_add hfin_k hfin_d] at htr
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    have hNk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hNk
    exact hdist_le.trans_lt hNk
  -- Continuity of `Φ` on `(a₀, b₀)`.
  have hΦ_cont : ContinuousOn Φ (Set.Ioo a₀ b₀) := by
    intro c₀ hc₀
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro cseq hclim
    have hev : ∀ᶠ k in atTop, cseq k ∈ Set.Ioo a₀ b₀ := hclim.eventually (isOpen_Ioo.mem_nhds hc₀)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    rw [← tendsto_add_atTop_iff_nat N]
    let c' : ℕ → ℝ := fun k => cseq (k + N)
    have hc'_mem : ∀ k, c' k • e ∈ interior (K : Set (E n)) := fun k => hIoo_sub _ (hN (k + N) (Nat.le_add_left N k))
    have hc'_lim : Tendsto c' atTop (𝓝 c₀) := hclim.comp (tendsto_add_atTop_nat N)
    have hM_lim : Tendsto (fun k => translate K (-(c' k • e))) atTop (𝓝 (translate K (-(c₀ • e)))) := by
      have h1 : Tendsto (fun k => -(c' k • e)) atTop (𝓝 (-(c₀ • e))) :=
        (hc'_lim.smul_const e).neg
      simpa only [translate_eq_vadd, Function.comp_def] using
        (ConvexBody.continuous_vadd_left K).continuousAt.tendsto.comp h1
    let subSeq : ℕ → {M : ConvexBody (E n) // (0 : E n) ∈ interior (M : Set (E n))} :=
      fun k => ⟨translate K (-(c' k • e)), hasOriginInInterior_translate_neg (hc'_mem k)⟩
    let subLim : {M : ConvexBody (E n) // (0 : E n) ∈ interior (M : Set (E n))} :=
      ⟨translate K (-(c₀ • e)), hasOriginInInterior_translate_neg (hIoo_sub c₀ hc₀)⟩
    have hsub_lim : Tendsto subSeq atTop (𝓝 subLim) := tendsto_subtype_rng.mpr hM_lim
    have hpol_sub := ConvexBody.continuous_polarBody_subtype.continuousAt.tendsto.comp hsub_lim
    have hpol_lim : Tendsto (fun k => polarBody (translate K (-(c' k • e)))
          (hasOriginInInterior_translate_neg (hc'_mem k))) atTop
        (𝓝 (polarBody (translate K (-(c₀ • e))) (hasOriginInInterior_translate_neg (hIoo_sub c₀ hc₀)))) := by
      have h1 : Tendsto (fun k => (subSeq k).1.polarBody (subSeq k).2) atTop
          (𝓝 (subLim.1.polarBody subLim.2)) :=
        continuous_subtypeVal.continuousAt.tendsto.comp hpol_sub
      rw [← polarBody_eq_paperLib _ (hasOriginInInterior_translate_neg (hIoo_sub c₀ hc₀))] at h1
      exact h1.congr fun k => (polarBody_eq_paperLib _ (hasOriginInInterior_translate_neg (hc'_mem k))).symm
    have hHpos_m : MeasurableSet {y : E n | 0 < ⟪e, y⟫} :=
      (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)).measurableSet
    have hHneg_m : MeasurableSet {y : E n | ⟪e, y⟫ < 0} :=
      (isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const).measurableSet
    have hlim_pos := htendsto_inter hHpos_m hpol_lim
    have hlim_neg := htendsto_inter hHneg_m hpol_lim
    have hdiff := hlim_pos.sub hlim_neg
    have hΦ_eq : ∀ k, Φ (c' k) =
        volume.real ((polarBody (translate K (-(c' k • e))) (hasOriginInInterior_translate_neg (hc'_mem k)) : Set (E n)) ∩
          {y : E n | 0 < ⟪e, y⟫}) -
        volume.real ((polarBody (translate K (-(c' k • e))) (hasOriginInInterior_translate_neg (hc'_mem k)) : Set (E n)) ∩
          {y : E n | ⟪e, y⟫ < 0}) := fun k => by
      dsimp only [Φ]; simp only [hc'_mem k, ↓reduceDIte]; rfl
    have hΦ0_eq : Φ c₀ =
        volume.real ((polarBody (translate K (-(c₀ • e))) (hasOriginInInterior_translate_neg (hIoo_sub c₀ hc₀)) : Set (E n)) ∩
          {y : E n | 0 < ⟪e, y⟫}) -
        volume.real ((polarBody (translate K (-(c₀ • e))) (hasOriginInInterior_translate_neg (hIoo_sub c₀ hc₀)) : Set (E n)) ∩
          {y : E n | ⟪e, y⟫ < 0}) := by
      dsimp only [Φ]; simp only [hIoo_sub c₀ hc₀, ↓reduceDIte]; rfl
    rw [hΦ0_eq]
    exact hdiff.congr fun k => (hΦ_eq k).symm
  -- Helper: opposite half of `(K - c • e)°` is uniformly bounded by `V_ball := vol (closedBall 0 (2 / r))`.
  let V_ball : ℝ := volume.real (Metric.closedBall (0 : E n) (2 / r))
  have hneg_half_bdd : ∀ {c : ℝ} (hc : c • e ∈ interior (K : Set (E n))), 0 ≤ c →
      volume.real {y ∈ (polarBody (translate K (-(c • e))) (hasOriginInInterior_translate_neg hc) : Set (E n)) | ⟪e, y⟫ < 0} ≤
        V_ball := by
    intro c hc hc0
    refine measureReal_mono (fun y hy => ?_) Metric.isBounded_closedBall.measure_lt_top.ne
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let x : E n := (r / 2 / ‖y‖) • y
      have hxK : x ∈ K := hr_sub (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hyn.ne']
        exact half_lt_self hr_pos)
      have hx_tr : x - c • e ∈ translate K (-(c • e)) := by
        rw [mem_translate]; simpa [sub_neg_eq_add, sub_eq_add_neg] using hxK
      have hle1 : ⟪x - c • e, y⟫ ≤ 1 := hy.1 _ hx_tr
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq] at hle1
      have hxy : r / 2 / ‖y‖ * (‖y‖ * ‖y‖) = (r / 2) * ‖y‖ := by field_simp [hyn.ne']
      rw [hxy] at hle1
      have hcy : 0 ≤ -(c * ⟪e, y⟫) := by nlinarith [hy.2]
      have hr2 : (r / 2) * ‖y‖ ≤ 1 := by linarith
      rw [le_div_iff₀ hr_pos]; linarith
  have hpos_half_bdd : ∀ {c : ℝ} (hc : c • e ∈ interior (K : Set (E n))), c ≤ 0 →
      volume.real {y ∈ (polarBody (translate K (-(c • e))) (hasOriginInInterior_translate_neg hc) : Set (E n)) | 0 < ⟪e, y⟫} ≤
        V_ball := by
    intro c hc hc0
    refine measureReal_mono (fun y hy => ?_) Metric.isBounded_closedBall.measure_lt_top.ne
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let x : E n := (r / 2 / ‖y‖) • y
      have hxK : x ∈ K := hr_sub (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hyn.ne']
        exact half_lt_self hr_pos)
      have hx_tr : x - c • e ∈ translate K (-(c • e)) := by
        rw [mem_translate]; simpa [sub_neg_eq_add, sub_eq_add_neg] using hxK
      have hle1 : ⟪x - c • e, y⟫ ≤ 1 := hy.1 _ hx_tr
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq] at hle1
      have hxy : r / 2 / ‖y‖ * (‖y‖ * ‖y‖) = (r / 2) * ‖y‖ := by field_simp [hyn.ne']
      rw [hxy] at hle1
      have hcy : 0 ≤ -(c * ⟪e, y⟫) := by nlinarith [hy.2]
      have hr2 : (r / 2) * ‖y‖ ≤ 1 := by linarith
      rw [le_div_iff₀ hr_pos]; linarith
  -- Find `cPos ∈ (0, b₀)` with `Φ cPos > 0` using `lsc_negEnergy` + `negEnergy_eq_top_of_not_mem_interior`.
  have hex_pos : ∃ cPos ∈ Set.Ioo (0 : ℝ) b₀, 0 < Φ cPos := by
    let cseq : ℕ → ℝ := fun k => b₀ - b₀ / ((k : ℝ) + 2)
    have hc_Ioo : ∀ k, cseq k ∈ Set.Ioo (0 : ℝ) b₀ := fun k => by
      dsimp [cseq]
      have h2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_lt : b₀ / ((k : ℝ) + 2) < b₀ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      exact ⟨by linarith, by linarith [div_pos hb₀_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩
    have hc_lim : Tendsto cseq atTop (𝓝 b₀) := by
      have h1 : Tendsto (fun k : ℕ => b₀ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using hinv.const_mul b₀
      simpa using tendsto_const_nhds.sub h1
    have hb₀_mem : b₀ • e ∈ K :=
      K.isClosed.mem_of_tendsto (hc_lim.smul_const e)
        (Eventually.of_forall fun k => interior_subset (hIoo_sub (cseq k) ⟨ha₀_neg.trans (hc_Ioo k).1, (hc_Ioo k).2⟩))
    have hliminf_top : liminf (fun k => negEnergy (-(n : ℝ)) (PosContSphere.one n) K (cseq k • e)) atTop = ⊤ := by
      have h1 := lsc_negEnergy (p := -(n : ℝ)) (PosContSphere.one n)
        (M := fun _ => K) tendsto_const_nhds (hc_lim.smul_const e)
      rw [negEnergy_eq_top_of_not_mem_interior hn2 (p := -(n : ℝ)) (by linarith)
        (PosContSphere.one n) ⟨0, hK⟩ hb₀_mem hb₀_not] at h1
      exact top_unique h1
    let Mval : ℝ := (n : ℝ) * (2 * V_ball + 1)
    have hM_lt : ENNReal.ofReal Mval < liminf (fun k => negEnergy (-(n : ℝ)) (PosContSphere.one n) K (cseq k • e)) atTop := by
      rw [hliminf_top]; exact ENNReal.ofReal_lt_top
    obtain ⟨k, hk⟩ := (eventually_lt_of_lt_liminf hM_lt).exists
    have hck_int : cseq k • e ∈ interior (K : Set (E n)) :=
      hIoo_sub (cseq k) ⟨ha₀_neg.trans (hc_Ioo k).1, (hc_Ioo k).2⟩
    have hneg_eq := negEnergy_eq_ofReal_integral (p := -(n : ℝ)) (PosContSphere.one n) hck_int
    rw [hneg_eq] at hk
    have hvol_eq : vol (polarBody (translate K (-(cseq k • e))) (hasOriginInInterior_translate_neg hck_int)) =
        (1 / (n : ℝ)) * ∫ u : Sphere n, (supportOnSphere K u - ⟪cseq k • e, u.1⟫) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      rw [vol_polarBody hn (hasOriginInInterior_translate_neg hck_int)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; rw [← supportOnSphere_sub_inner_eq_translate]
    have hM_lt_int : Mval < ∫ u : Sphere n, (supportOnSphere K u - ⟪cseq k • e, u.1⟫) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      have hnn : 0 ≤ ∫ u : Sphere n, (supportOnSphere K u - ⟪cseq k • e, u.1⟫) ^ (-(n : ℝ)) /
          (PosContSphere.one n) u ∂(sphereMeasure n) :=
        integral_nonneg fun u => div_nonneg (Real.rpow_nonneg (supportOnSphere_sub_inner_pos hck_int u).le _)
          ((PosContSphere.one n).nonneg u)
      have h1 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ Mval)).mp hk
      simpa [PosContSphere.one_apply] using h1
    have hvol_gt : 2 * V_ball + 1 <
        vol (polarBody (translate K (-(cseq k • e))) (hasOriginInInterior_translate_neg hck_int)) := by
      rw [hvol_eq, one_div_mul_eq_div, lt_div_iff₀ (Nat.cast_pos.mpr hn)]
      dsimp only [Mval] at hM_lt_int; linarith
    refine ⟨cseq k, hc_Ioo k, ?_⟩
    dsimp only [Φ]; simp only [hck_int, ↓reduceDIte]
    have hsplit := vol_eq_halfPos_add_halfNeg
      (polarBody (translate K (-(cseq k • e))) (hasOriginInInterior_translate_neg hck_int)) he
    have hbdd := hneg_half_bdd hck_int (hc_Ioo k).1.le
    linarith
  -- Symmetrically find `cNeg ∈ (a₀, 0)` with `Φ cNeg < 0`.
  have hex_neg : ∃ cNeg ∈ Set.Ioo a₀ (0 : ℝ), Φ cNeg < 0 := by
    let dseq : ℕ → ℝ := fun k => a₀ - a₀ / ((k : ℝ) + 2)
    have hd_Ioo : ∀ k, dseq k ∈ Set.Ioo a₀ (0 : ℝ) := fun k => by
      dsimp [dseq]
      have h2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hneg_a : 0 < -a₀ := neg_pos.mpr ha₀_neg
      have hdiv_lt : (-a₀) / ((k : ℝ) + 2) < -a₀ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      have hdiv_eq : a₀ / ((k : ℝ) + 2) = -((-a₀) / ((k : ℝ) + 2)) := by ring
      exact ⟨by linarith [div_pos hneg_a (by positivity : (0 : ℝ) < (k : ℝ) + 2)], by linarith⟩
    have hd_lim : Tendsto dseq atTop (𝓝 a₀) := by
      have h1 : Tendsto (fun k : ℕ => a₀ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using hinv.const_mul a₀
      simpa using tendsto_const_nhds.sub h1
    have ha₀_mem : a₀ • e ∈ K :=
      K.isClosed.mem_of_tendsto (hd_lim.smul_const e)
        (Eventually.of_forall fun k => interior_subset (hIoo_sub (dseq k) ⟨(hd_Ioo k).1, (hd_Ioo k).2.trans hb₀_pos⟩))
    have hliminf_top : liminf (fun k => negEnergy (-(n : ℝ)) (PosContSphere.one n) K (dseq k • e)) atTop = ⊤ := by
      have h1 := lsc_negEnergy (p := -(n : ℝ)) (PosContSphere.one n)
        (M := fun _ => K) tendsto_const_nhds (hd_lim.smul_const e)
      rw [negEnergy_eq_top_of_not_mem_interior hn2 (p := -(n : ℝ)) (by linarith)
        (PosContSphere.one n) ⟨0, hK⟩ ha₀_mem ha₀_not] at h1
      exact top_unique h1
    let Mval : ℝ := (n : ℝ) * (2 * V_ball + 1)
    have hM_lt : ENNReal.ofReal Mval < liminf (fun k => negEnergy (-(n : ℝ)) (PosContSphere.one n) K (dseq k • e)) atTop := by
      rw [hliminf_top]; exact ENNReal.ofReal_lt_top
    obtain ⟨k, hk⟩ := (eventually_lt_of_lt_liminf hM_lt).exists
    have hdk_int : dseq k • e ∈ interior (K : Set (E n)) :=
      hIoo_sub (dseq k) ⟨(hd_Ioo k).1, (hd_Ioo k).2.trans hb₀_pos⟩
    have hneg_eq := negEnergy_eq_ofReal_integral (p := -(n : ℝ)) (PosContSphere.one n) hdk_int
    rw [hneg_eq] at hk
    have hvol_eq : vol (polarBody (translate K (-(dseq k • e))) (hasOriginInInterior_translate_neg hdk_int)) =
        (1 / (n : ℝ)) * ∫ u : Sphere n, (supportOnSphere K u - ⟪dseq k • e, u.1⟫) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      rw [vol_polarBody hn (hasOriginInInterior_translate_neg hdk_int)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; rw [← supportOnSphere_sub_inner_eq_translate]
    have hM_lt_int : Mval < ∫ u : Sphere n, (supportOnSphere K u - ⟪dseq k • e, u.1⟫) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      have h1 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ Mval)).mp hk
      simpa [PosContSphere.one_apply] using h1
    have hvol_gt : 2 * V_ball + 1 <
        vol (polarBody (translate K (-(dseq k • e))) (hasOriginInInterior_translate_neg hdk_int)) := by
      rw [hvol_eq, one_div_mul_eq_div, lt_div_iff₀ (Nat.cast_pos.mpr hn)]
      dsimp only [Mval] at hM_lt_int; linarith
    refine ⟨dseq k, hd_Ioo k, ?_⟩
    dsimp only [Φ]; simp only [hdk_int, ↓reduceDIte]
    have hsplit := vol_eq_halfPos_add_halfNeg
      (polarBody (translate K (-(dseq k • e))) (hasOriginInInterior_translate_neg hdk_int)) he
    have hbdd := hpos_half_bdd hdk_int (hd_Ioo k).2.le
    linarith
  obtain ⟨cPos, hcPos_Ioo, hΦPos⟩ := hex_pos
  obtain ⟨cNeg, hcNeg_Ioo, hΦNeg⟩ := hex_neg
  have hsub_Icc : Set.Icc cNeg cPos ⊆ Set.Ioo a₀ b₀ := fun c hc =>
    ⟨hcNeg_Ioo.1.trans_le hc.1, hc.2.trans_lt hcPos_Ioo.2⟩
  have h0_mem_Icc : (0 : ℝ) ∈ Set.Icc (Φ cNeg) (Φ cPos) := ⟨hΦNeg.le, hΦPos.le⟩
  obtain ⟨c, hc_Icc, hΦc⟩ := intermediate_value_Icc (hcNeg_Ioo.2.trans hcPos_Ioo.1).le
    (hΦ_cont.mono hsub_Icc) h0_mem_Icc
  have hc_int : c • e ∈ interior (K : Set (E n)) := hIoo_sub c (hsub_Icc hc_Icc)
  refine ⟨c, hc_int, ?_⟩
  dsimp only [Φ] at hΦc
  simp only [hc_int, ↓reduceDIte] at hΦc
  exact sub_eq_zero.mp hΦc

/-! ### Steiner monotonicity of the Santaló volume product and Blaschke–Santaló -/

/-- For every `K ∈ 𝒦_o` and unit vector `u`, Steiner symmetrization along `u` does not decrease
the minimal polar volume product (evaluated at the Santaló points). -/
private lemma santalo_volume_product_le_steiner {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) {u : E n} (hu : ‖u‖ = 1) :
    let S := K.steinerSymmetral u
    ∀ {sK sS : E n},
      (hsK : sK ∈ interior (K : Set (E n))) →
      (∀ y ∈ K, negEnergy (-(n : ℝ)) (PosContSphere.one n) K sK ≤
        negEnergy (-(n : ℝ)) (PosContSphere.one n) K y) →
      (hsS : sS ∈ interior (S : Set (E n))) →
      (∀ y ∈ S, negEnergy (-(n : ℝ)) (PosContSphere.one n) S sS ≤
        negEnergy (-(n : ℝ)) (PosContSphere.one n) S y) →
      vol K * vol (polarBody (translate K (-sK)) (hasOriginInInterior_translate_neg hsK)) ≤
        vol S * vol (polarBody (translate S (-sS)) (hasOriginInInterior_translate_neg hsS)) := by
  intro S sK sS hsK hsK_min hsS hsS_min
  classical
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  -- Step 1: `⟪u, sS⟫ = 0` by symmetry of `S` across `uᗮ` and uniqueness of the Santaló point `sS`.
  have hsS_orth : ⟪u, sS⟫ = 0 := by
    let R : E n ≃ₗᵢ[ℝ] E n := EuclideanGeometry.orthReflection u
    have hRS : R '' (S : Set (E n)) = (S : Set (E n)) :=
      ConvexBody.orthReflection_image_steinerSymmetral u K
    have hRsS_mem : R sS ∈ S := by
      rw [← SetLike.mem_coe, ← hRS]; exact ⟨sS, interior_subset hsS, rfl⟩
    let rS := sphereHomeomorphOfLinearIsometryEquiv R
    have hmp := measurePreserving_sphere_of_linearIsometryEquiv R
    have hsupp_R : ∀ v : Sphere n, supportOnSphere S (rS v) = supportOnSphere S v := by
      intro v
      change supportFn S (R v.1) = supportFn S v.1
      rw [supportFn, supportFn]
      congr 1; ext t
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨R x, ?_, ?_⟩
        · rw [← hRS]; exact ⟨x, hx, rfl⟩
        · exact EuclideanGeometry.inner_orthReflection_left u x v.1
      · rintro ⟨x, hx, rfl⟩
        refine ⟨R x, ?_, ?_⟩
        · rw [← hRS]; exact ⟨x, hx, rfl⟩
        · exact R.inner_map_map x v.1
    have hE_eq : negEnergy (-(n : ℝ)) (PosContSphere.one n) S (R sS) =
        negEnergy (-(n : ℝ)) (PosContSphere.one n) S sS := by
      have h1 := hmp.lintegral_comp_emb rS.measurableEmbedding
        (fun u : Sphere n => (ENNReal.ofReal ((PosContSphere.one n) u))⁻¹ *
          (ENNReal.ofReal (supportOnSphere S u - ⟪R sS, u.1⟫)) ^ (-(n : ℝ)))
      unfold negEnergy
      rw [← h1]
      refine lintegral_congr fun v => ?_
      have hsupp : supportOnSphere S ((sphereHomeomorphOfLinearIsometryEquiv R) v) = supportOnSphere S v :=
        hsupp_R v
      have hinn : ⟪R sS, ((sphereHomeomorphOfLinearIsometryEquiv R) v).1⟫ = ⟪sS, v.1⟫ :=
        R.inner_map_map sS v.1
      simp only [PosContSphere.one_apply, hsupp, hinn]
    have hRsS_eq : R sS = sS :=
      eq_of_negEnergy_le_min (by linarith) (PosContSphere.one n) hsS hsS_min hRsS_mem hE_eq.le
    have hsub : sS - (2 * ⟪u, sS⟫) • u = sS := by
      simpa [R, EuclideanGeometry.orthReflection_apply_of_norm_eq_one hu] using hRsS_eq
    have hzero : ⟪u, sS⟫ = 0 := by
      have h1 : (2 * ⟪u, sS⟫) • u = 0 := by
        have : sS - (2 * ⟪u, sS⟫) • u - sS = 0 := by rw [hsub, sub_self]
        exact neg_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm, add_left_comm] using this)
      rcases smul_eq_zero.mp h1 with h2 | hu0
      · linarith
      · exact (hu_ne hu0).elim
    exact hzero
  -- Step 2: Find `t₀ ∈ ℝ` such that `x₀ := sS + t₀ • u ∈ interior K`.
  have hex_x₀ : ∃ t₀ : ℝ, sS + t₀ • u ∈ interior (K : Set (E n)) := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hsS)
    have hS_up : sS + (δ / 2) • u ∈ S := hδ_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (half_pos hδ_pos).le]
      exact half_lt_self hδ_pos)
    rw [← SetLike.mem_coe, ConvexBody.coe_steinerSymmetral,
      Set.mem_steinerSymmetral_iff_midpoint hu_ne K.isCompact K.convex] at hS_up
    obtain ⟨x₁, hx₁, x₂, hx₂, hproj12, hmid⟩ := hS_up
    have hproj_sS : EuclideanGeometry.orthComplProj u sS = sS :=
      (EuclideanGeometry.orthComplProj_eq_self_iff u sS).mpr hsS_orth
    have hproj1 : EuclideanGeometry.orthComplProj u x₁ = sS := by
      have h1 := congrArg (EuclideanGeometry.orthComplProj u) hmid
      simp only [map_add, map_smul, EuclideanGeometry.orthComplProj_self, smul_zero, add_zero,
        hproj_sS, EuclideanGeometry.orthComplProj_orthReflection, ← hproj12] at h1
      have h2 : (1 / 2 : ℝ) • (EuclideanGeometry.orthComplProj u x₁ + EuclideanGeometry.orthComplProj u x₁) =
          EuclideanGeometry.orthComplProj u x₁ := by module
      rw [h2] at h1; exact h1.symm
    have hproj2 : EuclideanGeometry.orthComplProj u x₂ = sS := hproj12.symm.trans hproj1
    let a₁ : ℝ := ⟪u, x₁⟫
    let a₂ : ℝ := ⟪u, x₂⟫
    have hx1_eq : x₁ = sS + a₁ • u := by
      have h := hproj1; rw [EuclideanGeometry.orthComplProj_apply, hu, one_pow, div_one] at h
      dsimp [a₁]; rw [← h]; abel
    have hx2_eq : x₂ = sS + a₂ • u := by
      have h := hproj2; rw [EuclideanGeometry.orthComplProj_apply, hu, one_pow, div_one] at h
      dsimp [a₂]; rw [← h]; abel
    have hdiff : a₁ - a₂ = δ := by
      have h1 := congrArg (fun v => ⟪u, v⟫) hmid
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        hsS_orth, zero_add, real_inner_smul_right, inner_add_right,
        EuclideanGeometry.inner_orthReflection_self_right] at h1
      dsimp [a₁, a₂]; linarith
    let t₀ : ℝ := (a₁ + a₂) / 2
    refine ⟨t₀, ?_⟩
    set x₀ : E n := sS + t₀ • u
    have hx₀_eq : x₀ = (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ := by
      dsimp [x₀, t₀]; rw [hx1_eq, hx2_eq]; module
    have hx₀_mem : x₀ ∈ K := by
      rw [hx₀_eq]; exact K.convex hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
    by_contra hx₀_not
    obtain ⟨w, hw_le, _⟩ := exists_supportingNormal_of_not_mem_interior ⟨0, hK⟩ hx₀_not
    have hw_norm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hx1_sub : x₁ - x₀ = (δ / 2) • u := by
      dsimp [x₀, t₀]; rw [hx1_eq, ← hdiff]; module
    have hx2_sub : x₂ - x₀ = -(δ / 2) • u := by
      dsimp [x₀, t₀]; rw [hx2_eq, ← hdiff]; module
    have hwu_le : ⟪u, w.1⟫ ≤ 0 := by
      have h1 := hw_le x₁ hx₁
      rw [hx1_sub, real_inner_smul_left] at h1
      nlinarith [half_pos hδ_pos]
    have hwu_ge : 0 ≤ ⟪u, w.1⟫ := by
      have h1 := hw_le x₂ hx₂
      rw [hx2_sub, neg_smul, inner_neg_left, real_inner_smul_left] at h1
      nlinarith [half_pos hδ_pos]
    have hwu_zero : ⟪u, w.1⟫ = 0 := le_antisymm hwu_le hwu_ge
    have hS_w : sS + (δ / 2) • w.1 ∈ S := hδ_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
        Real.norm_of_nonneg (half_pos hδ_pos).le]
      exact half_lt_self hδ_pos)
    rw [← SetLike.mem_coe, ConvexBody.coe_steinerSymmetral,
      Set.mem_steinerSymmetral_iff_midpoint hu_ne K.isCompact K.convex] at hS_w
    obtain ⟨y₁, hy₁, y₂, hy₂, hpy12, hymid⟩ := hS_w
    have hproj_w : EuclideanGeometry.orthComplProj u w.1 = w.1 :=
      (EuclideanGeometry.orthComplProj_eq_self_iff u w.1).mpr hwu_zero
    have hpy1 : EuclideanGeometry.orthComplProj u y₁ = sS + (δ / 2) • w.1 := by
      have h1 := congrArg (EuclideanGeometry.orthComplProj u) hymid
      simp only [map_add, map_smul, hproj_sS, hproj_w,
        EuclideanGeometry.orthComplProj_orthReflection, ← hpy12] at h1
      have h2 : (1 / 2 : ℝ) • (EuclideanGeometry.orthComplProj u y₁ + EuclideanGeometry.orthComplProj u y₁) =
          EuclideanGeometry.orthComplProj u y₁ := by module
      rw [h2] at h1; exact h1.symm
    have hy1_eq : y₁ = sS + (δ / 2) • w.1 + ⟪u, y₁⟫ • u := by
      have h := hpy1; rw [EuclideanGeometry.orthComplProj_apply, hu, one_pow, div_one] at h
      rw [← h]; abel
    have hcontra := hw_le y₁ hy₁
    have hsub_y : y₁ - x₀ = (δ / 2) • w.1 + (⟪u, y₁⟫ - t₀) • u := by
      calc y₁ - x₀ = (sS + (δ / 2) • w.1 + ⟪u, y₁⟫ • u) - (sS + t₀ • u) := by
            conv_lhs => rw [hy1_eq]
        _ = (δ / 2) • w.1 + (⟪u, y₁⟫ - t₀) • u := by module
    rw [hsub_y, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one, hwu_zero, mul_zero, add_zero] at hcontra
    linarith [half_pos hδ_pos]
  obtain ⟨t₀, ht₀_int⟩ := hex_x₀
  -- Step 3: Bisect `(K - (sS + t₀ u) - c u)°` along `uᗮ` and apply Meyer–Pajor!
  let K₁ : ConvexBody (E n) := translate K (-(sS + t₀ • u))
  have hK₁ : HasOriginInInterior K₁ := hasOriginInInterior_translate_neg ht₀_int
  obtain ⟨c, hc_int, hbisect⟩ := exists_translate_bisect_polar hn2 hK₁ hu
  let x₁ : E n := sS + (t₀ + c) • u
  have hx₁_int : x₁ ∈ interior (K : Set (E n)) := by
    have himg : (K₁ : Set (E n)) = (Homeomorph.addRight (-(sS + t₀ • u))) '' (K : Set (E n)) := by
      ext z
      simp only [Set.mem_image, Homeomorph.coe_addRight, SetLike.mem_coe, K₁, mem_translate]
      exact ⟨fun hz => ⟨z - -(sS + t₀ • u), hz, sub_add_cancel _ _⟩,
        fun ⟨y, hy, h⟩ => by rw [← h, add_sub_cancel_right]; exact hy⟩
    rw [himg, ← (Homeomorph.addRight (-(sS + t₀ • u))).image_interior] at hc_int
    obtain ⟨z, hz, hze⟩ := hc_int
    have hzx : z = x₁ := by
      change z + -(sS + t₀ • u) = c • u at hze
      calc z = (z + -(sS + t₀ • u)) + (sS + t₀ • u) := by abel
        _ = c • u + (sS + t₀ • u) := by rw [hze]
        _ = sS + (t₀ + c) • u := by module
    rwa [← hzx]
  let L : ConvexBody (E n) := translate K₁ (-(c • u))
  have hL_eq : L = translate K (-x₁) := by
    dsimp only [L, K₁, x₁]; rw [translate_translate]; congr 1; module
  have hL : HasOriginInInterior L := hasOriginInInterior_translate_neg hc_int
  have hMP := vol_polar_le_vol_polar_steinerSymmetral_of_bisect hL hu hbisect
  have hst_eq : L.steinerSymmetral u = translate S (-sS) := by
    rw [hL_eq]; exact steinerSymmetral_translate_orth_add_smul hu hsS_orth (t₀ + c)
  have hpol_S : vol (polarBody (L.steinerSymmetral u) (zero_mem_interior_steinerSymmetral hL u)) =
      vol (polarBody (translate S (-sS)) (hasOriginInInterior_translate_neg hsS)) := by
    congr 1; apply ConvexBody.ext; ext y; simp [polarBody, hst_eq]
  rw [hpol_S] at hMP
  -- Step 4: By minimality of `sK`, `vol ((K - sK)°) ≤ vol ((K - x₁)°) = vol (L°)`.
  have hmin_pol : vol (polarBody (translate K (-sK)) (hasOriginInInterior_translate_neg hsK)) ≤
      vol (polarBody L hL) := by
    have hle := hsK_min x₁ (interior_subset hx₁_int)
    rw [negEnergy_eq_ofReal_integral (p := -(n : ℝ)) (PosContSphere.one n) hsK,
      negEnergy_eq_ofReal_integral (p := -(n : ℝ)) (PosContSphere.one n) hx₁_int] at hle
    have hnn : 0 ≤ ∫ v : Sphere n, (supportOnSphere K v - ⟪x₁, v.1⟫) ^ (-(n : ℝ)) /
        (PosContSphere.one n) v ∂(sphereMeasure n) :=
      integral_nonneg fun v => div_nonneg (Real.rpow_nonneg (supportOnSphere_sub_inner_pos hx₁_int v).le _)
        ((PosContSphere.one n).nonneg v)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
    simp only [PosContSphere.one_apply, div_one] at hreal
    have hpol_sK : vol (polarBody (translate K (-sK)) (hasOriginInInterior_translate_neg hsK)) =
        (1 / (n : ℝ)) * ∫ v : Sphere n, (supportOnSphere K v - ⟪sK, v.1⟫) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      rw [vol_polarBody hn (hasOriginInInterior_translate_neg hsK)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only; rw [← supportOnSphere_sub_inner_eq_translate]
    have hpol_L : vol (polarBody L hL) =
        (1 / (n : ℝ)) * ∫ v : Sphere n, (supportOnSphere K v - ⟪x₁, v.1⟫) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      have h1 : polarBody L hL = polarBody (translate K (-x₁)) (hasOriginInInterior_translate_neg hx₁_int) := by
        apply ConvexBody.ext; ext y; simp [polarBody, hL_eq]
      rw [h1, vol_polarBody hn (hasOriginInInterior_translate_neg hx₁_int)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only; rw [← supportOnSphere_sub_inner_eq_translate]
    rw [hpol_sK, hpol_L]
    exact mul_le_mul_of_nonneg_left hreal (div_nonneg zero_le_one hn_pos.le)
  have hvol_eq : vol S = vol K := ConvexBody.volume_steinerSymmetral u K
  rw [hvol_eq]
  exact mul_le_mul_of_nonneg_left (hmin_pol.trans hMP) (vol_nonneg K)

/-- **Blaschke–Santaló inequality** (`2 ≤ n`), proved unconditionally via Meyer–Pajor Steiner
symmetrization and dense Steiner rounding (`PaperLib`). -/
theorem blaschke_santalo {n : ℕ} (hn2 : 2 ≤ n) : BlaschkeSantaloIneq n := by
  classical
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have : Nontrivial (E n) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h => ?_⟩⟩
    have h1 := congrArg (fun x : E n => x ⟨0, hn⟩) h
    simp at h1
  intro K hK
  obtain ⟨sK, hsK, hsK_min⟩ :=
    exists_negEnergy_minimum hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n) ⟨0, hK⟩
  refine ⟨sK, hsK, ?_⟩
  -- For any finite sequence of unit vectors `u 0, ..., u (m-1)`, the Santaló product does not decrease.
  have hiter : ∀ (m : ℕ) (u : ℕ → E n), (∀ k < m, ‖u k‖ = 1) →
      ∃ (hKm : HasOriginInInterior (K.iteratedSteinerSymmetral u m)),
        vol K * vol (polarBody (translate K (-sK)) (hasOriginInInterior_translate_neg hsK)) ≤
          vol (K.iteratedSteinerSymmetral u m) * vol (polarBody (K.iteratedSteinerSymmetral u m) hKm) := by
    intro m u hu
    -- First prove monotonicity at the Santaló points by induction on `m`.
    suffices hS : ∀ k ≤ m, ∃ (hKk : HasOriginInInterior (K.iteratedSteinerSymmetral u k))
        (sk : E n) (hsk : sk ∈ interior (K.iteratedSteinerSymmetral u k : Set (E n))),
        (∀ y ∈ K.iteratedSteinerSymmetral u k,
          negEnergy (-(n : ℝ)) (PosContSphere.one n) (K.iteratedSteinerSymmetral u k) sk ≤
            negEnergy (-(n : ℝ)) (PosContSphere.one n) (K.iteratedSteinerSymmetral u k) y) ∧
        vol K * vol (polarBody (translate K (-sK)) (hasOriginInInterior_translate_neg hsK)) ≤
          vol (K.iteratedSteinerSymmetral u k) *
            vol (polarBody (translate (K.iteratedSteinerSymmetral u k) (-sk))
              (hasOriginInInterior_translate_neg hsk)) by
      obtain ⟨hKm, sm, hsm, hsm_min, hle⟩ := hS m le_rfl
      refine ⟨hKm, hle.trans ?_⟩
      -- By minimality of `sm`, `vol ((K_m - sm)°) ≤ vol ((K_m - 0)°) = vol (K_m°)`.
      have h0_le : vol (polarBody (translate (K.iteratedSteinerSymmetral u m) (-sm))
            (hasOriginInInterior_translate_neg hsm)) ≤
          vol (polarBody (K.iteratedSteinerSymmetral u m) hKm) := by
        have hmin0 := hsm_min 0 (interior_subset hKm)
        rw [negEnergy_eq_ofReal_integral (p := -(n : ℝ)) (PosContSphere.one n) hsm,
          negEnergy_eq_ofReal_integral (p := -(n : ℝ)) (PosContSphere.one n) hKm] at hmin0
        have hnn : 0 ≤ ∫ v : Sphere n,
            (supportOnSphere (K.iteratedSteinerSymmetral u m) v - ⟪(0 : E n), v.1⟫) ^ (-(n : ℝ)) /
              (PosContSphere.one n) v ∂(sphereMeasure n) :=
          integral_nonneg fun v => div_nonneg (Real.rpow_nonneg (supportOnSphere_sub_inner_pos hKm v).le _)
            ((PosContSphere.one n).nonneg v)
        have hreal := (ENNReal.ofReal_le_ofReal_iff hnn).mp hmin0
        simp only [PosContSphere.one_apply, div_one, inner_zero_left, sub_zero] at hreal
        have hpol_sm : vol (polarBody (translate (K.iteratedSteinerSymmetral u m) (-sm))
              (hasOriginInInterior_translate_neg hsm)) =
            (1 / (n : ℝ)) * ∫ v : Sphere n,
              (supportOnSphere (K.iteratedSteinerSymmetral u m) v - ⟪sm, v.1⟫) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
          rw [vol_polarBody hn (hasOriginInInterior_translate_neg hsm)]
          congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only; rw [← supportOnSphere_sub_inner_eq_translate]
        rw [hpol_sm, vol_polarBody hn hKm]
        exact mul_le_mul_of_nonneg_left hreal (div_nonneg zero_le_one (Nat.cast_nonneg n))
      exact mul_le_mul_of_nonneg_left h0_le (vol_nonneg _)
    intro k hk
    induction k with
    | zero => exact ⟨hK, sK, hsK, hsK_min, le_rfl⟩
    | succ k ih =>
      obtain ⟨hKk, sk, hsk, hsk_min, hle_k⟩ := ih (Nat.le_of_succ_le hk)
      have hKk1 : HasOriginInInterior ((K.iteratedSteinerSymmetral u k).steinerSymmetral (u k)) :=
        zero_mem_interior_steinerSymmetral hKk (u k)
      obtain ⟨sk1, hsk1, hsk1_min⟩ :=
        exists_negEnergy_minimum hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n) ⟨0, hKk1⟩
      exact ⟨hKk1, sk1, hsk1, hsk1_min,
        hle_k.trans (santalo_volume_product_le_steiner hn2 hKk (hu k hk) hsk hsk_min hsk1 hsk1_min)⟩
  -- Apply dense Steiner rounding (`T = Set.univ`) to approximate the equal-volume ball `r • B`.
  have hround : ∀ j : ℕ, ∃ (m : ℕ) (u : ℕ → E n), (∀ k < m, ‖u k‖ = 1) ∧
      dist (K.iteratedSteinerSymmetral u m)
        (ConvexBody.closedBall (0 : E n) K.volumeRadius K.volumeRadius_nonneg) < ((j : ℝ) + 1)⁻¹ := by
    intro j
    obtain ⟨m, u, hu, hdist⟩ :=
      ConvexBody.exists_iteratedSteinerSymmetral_hausdorffDist_lt_of_dense
        (T := (Set.univ : Set (Metric.sphere (0 : E n) 1))) dense_univ ⟨0, hK⟩
        (by positivity : (0 : ℝ) < ((j : ℝ) + 1)⁻¹)
    refine ⟨m, u, fun k hk => ?_, hdist⟩
    obtain ⟨v, _, hvu⟩ := hu k hk
    rw [← hvu]; exact mem_sphere_zero_iff_norm.mp v.2
  choose mseq useq hu_unit hdist using hround
  let Lseq : ℕ → ConvexBody (E n) := fun j => K.iteratedSteinerSymmetral (useq j) (mseq j)
  let B_r : ConvexBody (E n) := ConvexBody.closedBall (0 : E n) K.volumeRadius K.volumeRadius_nonneg
  have hr_pos : 0 < K.volumeRadius := by
    rw [ConvexBody.volumeRadius_def]
    exact Real.rpow_pos_of_pos (div_pos (vol_pos_of_hasOriginInInterior hK) (by
      have h1 := vol_unitBall_pos n; simpa [vol, coe_unitBall] using h1)) _
  have hB_r_eq : B_r = K.volumeRadius • unitBall n := by
    apply ConvexBody.ext; ext x
    unfold B_r
    rw [ConvexBody.coe_closedBall,ConvexBody.coe_smul,coe_unitBall]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', Metric.mem_closedBall, Metric.mem_closedBall,
      dist_zero_right, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_le_iff₀ hr_pos, mul_one]
  have hB_r_int : HasOriginInInterior B_r := ConvexBody.zero_mem_interior_closedBall hr_pos
  have hL_lim : Tendsto Lseq atTop (𝓝 B_r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun j hj => (hdist j).trans ?_⟩
    have h1 : ((j : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    exact h1.trans_lt (by simpa [one_div] using hN)
  have hL_int : ∀ j, HasOriginInInterior (Lseq j) := fun j => (hiter (mseq j) (useq j) (hu_unit j)).1
  have hL_ge : ∀ j, vol K * vol (polarBody (translate K (-sK)) (hasOriginInInterior_translate_neg hsK)) ≤
      vol (Lseq j) * vol (polarBody (Lseq j) (hL_int j)) := fun j =>
    (hiter (mseq j) (useq j) (hu_unit j)).2
  -- Pass to the limit as `Lseq j → B_r` using `ConvexBody.continuous_polarBody_subtype`!
  let subSeq : ℕ → {M : ConvexBody (E n) // (0 : E n) ∈ interior (M : Set (E n))} :=
    fun j => ⟨Lseq j, hL_int j⟩
  let subLim : {M : ConvexBody (E n) // (0 : E n) ∈ interior (M : Set (E n))} := ⟨B_r, hB_r_int⟩
  have hsub_lim : Tendsto subSeq atTop (𝓝 subLim) := tendsto_subtype_rng.mpr hL_lim
  have hpol_lim : Tendsto (fun j => polarBody (Lseq j) (hL_int j)) atTop (𝓝 (polarBody B_r hB_r_int)) := by
    have h1 : Tendsto (fun j => (subSeq j).1.polarBody (subSeq j).2) atTop
        (𝓝 (subLim.1.polarBody subLim.2)) :=
      continuous_subtypeVal.continuousAt.tendsto.comp
        (ConvexBody.continuous_polarBody_subtype.continuousAt.tendsto.comp hsub_lim)
    rw [← polarBody_eq_paperLib B_r hB_r_int] at h1
    exact h1.congr fun j => (polarBody_eq_paperLib (Lseq j) (hL_int j)).symm
  have hB_pol_int : HasOriginInInterior (polarBody B_r hB_r_int) := by
    rw [polarBody_eq_paperLib]; exact B_r.zero_mem_interior_polarBody hB_r_int
  have hprod_lim : Tendsto (fun j => vol (Lseq j) * vol (polarBody (Lseq j) (hL_int j))) atTop
      (𝓝 (vol B_r * vol (polarBody B_r hB_r_int))) :=
    (tendsto_vol_of_tendsto hB_r_int hL_lim).mul (tendsto_vol_of_tendsto hB_pol_int hpol_lim)
  have hB_prod : vol B_r * vol (polarBody B_r hB_r_int) = (vol (unitBall n)) ^ 2 := by
    have hpol_eq : polarBody B_r hB_r_int = K.volumeRadius⁻¹ • unitBall n := by
      apply ConvexBody.ext; ext x
      rw [polarBody_eq_paperLib,
        show (B_r.polarBody hB_r_int : Set (E n)) = InnerProductSpace.oneSidedPolar (B_r : Set (E n)) from
          ConvexBody.coe_polarBody B_r hB_r_int,
        show (B_r : Set (E n)) = Metric.closedBall (0 : E n) K.volumeRadius from ConvexBody.coe_closedBall ..,
        InnerProductSpace.oneSidedPolar_closedBall hr_pos]
      rw [ConvexBody.coe_smul,coe_unitBall]
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr_pos.ne'), inv_inv,
        Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right,
        norm_smul, Real.norm_of_nonneg hr_pos.le, mul_comm, ← le_div_iff₀ hr_pos, one_div]
    rw [hpol_eq, hB_r_eq, vol_smul_of_nonneg hr_pos.le, vol_smul_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc K.volumeRadius ^ n * vol (unitBall n) * ((K.volumeRadius⁻¹) ^ n * vol (unitBall n))
        = (K.volumeRadius * K.volumeRadius⁻¹) ^ n * (vol (unitBall n)) ^ 2 := by rw [mul_pow]; ring
      _ = (vol (unitBall n)) ^ 2 := by rw [mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul]
  rw [hB_prod] at hprod_lim
  exact ge_of_tendsto' hprod_lim hL_ge

end
end CurvatureImageIterations
