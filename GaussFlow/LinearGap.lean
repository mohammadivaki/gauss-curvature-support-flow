import GaussFlow.Linearized
import GaussFlow.DissipationFrame

/-! # The transverse estimate along the normalized flow -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow
namespace GaussFlow.Dissipation
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open CurvatureImageIterations (linearImage unitBall supportOnSphere_unitBall
  supportOnSphere_eq_innerSupportFun)
open LpStability

variable {n : ℕ} {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n} {t : ℝ}
    (P : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)


include P in
theorem smooth_frame (ht : 0 ≤ t) :
    (linearImage T.toLinearMap (C t)).IsSmoothStrictlyConvex := by
  obtain ⟨B,hB,_⟩ := slice P ht
  rw [← hB]
  exact Transform.convex T B

include P hT in
theorem moment_one (ht : 0 ≤ t) :
    powerMean (Critical.index n) (linearImage T.toLinearMap (C t)) = 1 := by
  rw [← weight_one P T hT ht]
  apply congrArg (@avg (n+1))
  funext u
  rw [supportOnSphere_eq_innerSupportFun,Critical.index]
  change height T C t u ^ (-((n+1:ℕ):ℝ)) = _
  rw [Real.rpow_neg (height_positive P T ht u).le,Real.rpow_natCast]

theorem volume_eq (hT : LinearMap.det T.toLinearMap = 1) :
    CurvatureImageIterations.vol (linearImage T.toLinearMap (C t)) /
      CurvatureImageIterations.vol (unitBall (n+1)) = E C t := by
  rw [CurvatureImageIterations.vol_linearImage,hT,abs_one,one_mul]
  rfl

include P hT in
theorem energy_inv (ht : 0 ≤ t) :
    Gradient.energy (Critical.index n) (linearImage T.toLinearMap (C t)) = (E C t)⁻¹ := by
  have h0 := CurvatureImageIterations.hasOriginInInterior_linearImage (A:=T) (P.image t ht).inside
  have h : 0 < ((n+1:ℕ):ℝ) := by positivity
  unfold Gradient.energy Critical.index
  rw [LpStability.normalized_mean (by omega) h0,moment_one P T hT ht,mul_one,
    volume_eq T hT,div_neg,div_self h.ne',Real.rpow_neg_one]

include P hT in
theorem defect_ratio (ht : 0 ≤ t) (u : Directions n) :
    defect (Critical.index n) (linearImage T.toLinearMap (C t)) u = rate T C t u / E C t - 1 := by
  rw [defect,quotient,moment_one P T hT ht,div_one,volume_eq T hT,LpStability.density,
    supportOnSphere_eq_innerSupportFun,
    show 1 - Critical.index n = ((n+2:ℕ):ℝ) by unfold Critical.index;push_cast;ring,Real.rpow_natCast]
  rfl

theorem scalar_defect {h e x : ℝ} (hh : 0 < h) (hh' : h ≤ 2) (he : 1/2 ≤ e) :
    (x/e - 1)^2 ≤ (4 * 2^(n+1)) * ((h^(n+1))⁻¹ * (x-e)^2) := by
  have hp : 0 < e := by linarith
  have hl : 1 ≤ 4 * e^2 := by nlinarith
  have hb : (h^(n+1)) ≤ 2^(n+1) := pow_le_pow_left₀ hh.le hh' _
  rw [show x/e - 1 = (x-e) / e by field_simp,div_pow,div_le_iff₀ (sq_pos_of_pos hp)]
  have hw : 1 ≤ 2^(n+1)*(h^(n+1))⁻¹ :=
    (one_le_div (pow_pos hh (n+1))).mpr hb |>.trans_eq (div_eq_mul_inv ..)
  calc
    _ ≤ (1:ℝ) * (x-e)^2 := by simp
    _ ≤ (4 * e^2 * (2^(n+1)*(h^(n+1))⁻¹)) * (x-e)^2 :=
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hl hw) (sq_nonneg _)
    _ = _ := by ring

end GaussFlow.Dissipation
