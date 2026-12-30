import GaussFlow.Affine
import LpStability.Ellipsoid
import LpStability.GradientInequality

/-! # The linearization transverse to ellipsoids in §8.2

The normalization identities are adapted from LpStability.Endpoint. The kernel
of the linearization consists of the quadratic modes. We match these modes
with those of a nearby ellipsoid before applying the spectral estimate. -/
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


theorem powerMean_polar (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) K = vol (polarBody K h0) / vol (unitBall n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb := vol_unitBall_pos n
  rw [powerMean,avg,vol_polarBody (by omega),sphereMeasure_real_univ (by omega)]
  field_simp

theorem normalized_mean (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) (normalized K) =
      vol K / vol (unitBall n) * powerMean (-(n:ℝ)) K := by
  rw [normalized_eq,powerMean_smul h0 (scale_pos h0),Real.rpow_neg (scale_pos h0).le,
    Real.rpow_natCast, scale_pow hn h0,inv_div]

theorem volume_product (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) (normalized K) =
      vol K * vol (polarBody K h0) / vol (unitBall n)^2 := by
  rw [normalized_mean hn h0,powerMean_polar hn h0,div_mul_div_comm,sq]

theorem volume_product_image (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (T : E n ≃ₗ[ℝ] E n) :
    powerMean (-(n:ℝ)) (normalized (linearImage T.toLinearMap K)) =
      powerMean (-(n:ℝ)) (normalized K) := by
  have h : |LinearMap.det T.toLinearMap| * |LinearMap.det T.symm.toLinearMap| = 1 := by
    rw [← abs_mul,← LinearMap.det_comp,show T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id by
      ext; simp,LinearMap.det_id,abs_one]
  rw [normalized_mean hn (hasOriginInInterior_linearImage h0),normalized_mean hn h0,
    (show powerMean (-(n:ℝ)) (linearImage T.toLinearMap K) =
      |LinearMap.det T.symm.toLinearMap| * powerMean (-(n:ℝ)) K from GaussFlow.Affine.mean_image T hn h0),vol_linearImage,mul_div_assoc,mul_mul_mul_comm,h,one_mul]

theorem product_ellipsoid (hn : 2 ≤ n) (T : E n ≃ₗ[ℝ] E n) :
    powerMean (-(n:ℝ)) (normalized (linearImage T.toLinearMap (unitBall n))) = 1 := by
  rw [volume_product_image hn (hasOriginInInterior_unitBall n),normalized_mean hn (hasOriginInInterior_unitBall n),
    div_self (vol_unitBall_pos n).ne',one_mul]
  simp only [powerMean,supportOnSphere_unitBall,Real.one_rpow,avg_const hn]


theorem normal_estimate (hn : 2 ≤ n) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
    ∀ K : ConvexBody (E n), K.IsSmoothStrictlyConvex → Near K ρ →
      |Gradient.energy (-(n:ℝ)) K - 1| ≤ C * avg (fun u ↦ defect (-(n:ℝ)) K u^2) := by
  obtain ⟨C,ρ,hC,hρ,hρ',hg⟩ := Gradient.two_sided hn (le_refl (-(n:ℝ))) (by
    exact neg_neg_of_pos (by positivity))
  obtain ⟨δ,hδ,he⟩ := exists_ellipsoid hn hρ
  refine ⟨C,min ρ δ,hC,lt_min hρ hδ,(min_le_left ρ δ).trans hρ',?_⟩
  intro K hK hk
  obtain ⟨T,hs,_,hl,hf,⟨c,hc⟩⟩ := he (hk.mono (min_le_right ρ δ))
  exact hg hK hs (hk.mono (min_le_left ρ δ)) hl hf hc (product_ellipsoid hn T)

end LpStability
