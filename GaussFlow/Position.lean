import GaussFlow.Affine
import GaussFlow.Analysis

/-! # The Santaló point and special linear transformations -/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory CurvatureImageIterations

namespace GaussFlow.Affine

set_option maxHeartbeats 1500000

variable {n : ℕ} {K L : ConvexBody (E n)} {x : E n}


def IsSantalo (K : ConvexBody (E n)) : Prop :=
  HasOriginInInterior K ∧ ∀ x ∈ interior (K : Set (E n)),
    powerMean (-(n:ℝ)) K ≤ powerMean (-(n:ℝ)) (translate K (-x))

theorem det_inverse (T : E n ≃ₗ[ℝ] E n) :
    LinearMap.det T.symm.toLinearMap = (LinearMap.det T.toLinearMap)⁻¹ := by
  rw [← LinearEquiv.coe_det,← LinearEquiv.coe_det,LinearEquiv.det_symm,map_inv,Units.val_inv_eq_inv_val]

theorem interior_image (T : E n ≃ₗ[ℝ] E n) (hx : x ∈ interior (K : Set (E n))) :
    T x ∈ interior (linearImage T.toLinearMap K : Set (E n)) := by
  apply mem_interior_of_hasOriginInInterior_translate_neg
  rw [← image_translate]
  exact hasOriginInInterior_linearImage (hasOriginInInterior_translate_neg hx)

theorem inv_image (T : E n ≃ₗ[ℝ] E n) (K : ConvexBody (E n)) :
    linearImage T.symm.toLinearMap (linearImage T.toLinearMap K) = K := by
  rw [← linearImage_comp,T.symm_comp,linearImage_id]

theorem IsSantalo.map (h : IsSantalo K) (hn : 2 ≤ n) (T : E n ≃ₗ[ℝ] E n) :
    IsSantalo (linearImage T.toLinearMap K) := by
  refine ⟨hasOriginInInterior_linearImage h.1,fun x hx => ?_⟩
  have h' := interior_image T.symm hx
  rw [inv_image] at h'
  have hu := image_translate T K (T.symm x)
  rw [T.apply_symm_apply] at hu
  rw [← hu, mean_image T hn h.1,mean_image T hn (hasOriginInInterior_translate_neg h')]
  exact mul_le_mul_of_nonneg_left (h.2 _ h') (abs_nonneg _)

theorem mean_le_one (hn : 2 ≤ n) (h : unitBall n ≤ K) :
    powerMean (-(n:ℝ)) K ≤ 1 := by
  have hs (u : Sphere n) : 1 ≤ supportOnSphere K u := by
    simpa only [supportOnSphere_unitBall] using le_iff_supportOnSphere_le.mp h u
  have hc : Continuous (fun u ↦ supportOnSphere K u ^ (-(n:ℝ))) :=
    (continuous_supportOnSphere K).rpow_const (fun u ↦ Or.inl (zero_lt_one.trans_le (hs u)).ne')
  rw [powerMean,avg,div_le_iff₀ (sphereMeasure_real_univ_pos (by omega)),one_mul]
  have hi := integral_mono (sphere_int hc) (integrable_const (1:ℝ))
    (fun u => Real.rpow_le_one_of_one_le_of_nonpos (hs u) (by simp))
  simpa using hi

theorem det_ge_one (hn : 2 ≤ n) (h : IsSantalo K) (hu : powerMean (-(n:ℝ)) K = 1)
    (T : E n ≃ₗ[ℝ] E n) (y : E n)
    (hy : unitBall n ≤ translate (linearImage T.toLinearMap K) (-y)) :
    1 ≤ |LinearMap.det T.toLinearMap| := by
  have h0 : HasOriginInInterior (translate (linearImage T.toLinearMap K) (-y)) :=
    interior_mono (show (unitBall n : Set (E n)) ⊆ _ from hy) (hasOriginInInterior_unitBall n)
  have he := ((h.map hn T).2 y (mem_interior_of_hasOriginInInterior_translate_neg h0)).trans
    (mean_le_one hn hy)
  rw [mean_image T hn h.1,hu,mul_one,det_inverse,abs_inv] at he
  exact (inv_le_one₀ (abs_pos.mpr (det_ne_zero T))).mp he

theorem orient (hn : 2 ≤ n) (T : E n ≃ₗ[ℝ] E n) :
    ∃ U : E n ≃ₗ[ℝ] E n, LinearMap.det U.toLinearMap = |LinearMap.det T.toLinearMap| ∧
      ∀ x, ‖U x‖ = ‖T x‖ := by
  rcases le_or_gt 0 (LinearMap.det T.toLinearMap) with hd|hd
  · exact ⟨T,(abs_of_nonneg hd).symm,fun _ => rfl⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : E n)
  let W := (Submodule.span ℝ ({v} : Set (E n)))ᗮ
  have hw : LinearMap.det W.reflection.toLinearMap = -1 := by
    rw [Submodule.det_reflection]
    have hW : Wᗮ = Submodule.span ℝ ({v} : Set (E n)) :=
      Submodule.orthogonal_orthogonal _
    rw [hW,finrank_span_singleton hv,pow_one]
  refine ⟨T.trans W.reflection.toLinearEquiv,?_,fun x => W.reflection.norm_map (T x)⟩
  change LinearMap.det (W.reflection.toLinearMap.comp T.toLinearMap) = _
  rw [LinearMap.det_comp,hw,neg_one_mul,abs_of_neg hd]

theorem special (hn : 2 ≤ n) (T : E n ≃ₗ[ℝ] E n)
    (hd : 1 ≤ |LinearMap.det T.toLinearMap|) :
    ∃ U : E n ≃ₗ[ℝ] E n, LinearMap.det U.toLinearMap = 1 ∧ ∀ x, ‖U x‖ ≤ ‖T x‖ := by
  obtain ⟨S,hS,he⟩ := orient hn T
  let d := |LinearMap.det T.toLinearMap|
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let c := d⁻¹ ^ (1 / (n:ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hd') _
  have hle : c ≤ 1 := Real.rpow_le_one (inv_nonneg.mpr hd'.le)
    ((inv_le_one₀ hd').mpr hd) (by positivity)
  have heq : c ^ n = d⁻¹ := by
    unfold c
    rw [← Real.rpow_natCast,← Real.rpow_mul (inv_nonneg.mpr hd'.le),one_div,inv_mul_cancel₀
      (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]
  refine ⟨S.trans (LinearEquiv.smulOfNeZero ℝ (E n) c hc.ne'),?_,fun x => ?_⟩
  · change LinearMap.det (c • S.toLinearMap) = 1
    rw [LinearMap.det_smul,show Module.finrank ℝ (E n) = n by simp [E],heq,hS]
    exact inv_mul_cancel₀ hd'.ne'
  · change ‖c • S x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,he]
    exact mul_le_of_le_one_left (norm_nonneg _) hle

end GaussFlow.Affine
