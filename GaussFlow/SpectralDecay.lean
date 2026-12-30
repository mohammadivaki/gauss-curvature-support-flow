import GaussFlow.LinearGap

/-! # Decay of the volume-product deficit near the unit ball -/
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


theorem decay (hn : 0 < n) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ {C L : ℝ → ConvexBody (Ambient n)} {z : ℝ → Spherical.Space n},
        Image.Family hn (Critical.index n) (Critical.one n) z C L →
        ∀ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 →
          ∀ t : ℝ, 0 < t → 1/2 ≤ E C t → Near (linearImage T.toLinearMap (C t)) δ →
          1 - E C t ≤ M * deriv (E C) t := by
  obtain ⟨B,δ,hB,hδ,hd,h⟩ := normal_estimate (show 2 ≤ n+1 by omega)
  refine ⟨B*(4*2^(n+1)),δ,by positivity,hδ,hd,?_⟩
  intro C L z P T hT t ht h₀ hk
  let J := linearImage T.toLinearMap (C t)
  have he := h J (smooth_frame P T ht.le) hk
  rw [energy_inv P T hT ht.le] at he
  have hp := positive P ht.le
  have hc : Continuous (height T C t) := Convex.continuous_innerSupportFun_sphere J
  have hdens : Continuous (rate T C t) :=
    (hc.pow (n+2)).mul (continuous_reciprocal (by omega) (smooth_frame P T ht.le).isC2Plus)
  let W := fun u => (height T C t u ^ (n+1))⁻¹ * (rate T C t u - E C t)^2
  have hw : Continuous W := ((hc.pow (n+1)).inv₀ (fun u =>
    (pow_pos (height_positive P T ht.le u) _).ne')).mul ((hdens.sub continuous_const).pow 2)
  have hnn : 0 ≤ mean W := avg_nn (fun u => mul_nonneg
    (inv_pos.mpr (pow_pos (height_positive P T ht.le u) _)).le (sq_nonneg _))
  have hv : avg (fun u => defect (Critical.index n) J u ^ 2) ≤ (4 * 2^(n+1)) * mean W := by
    change _ ≤ (4 * 2^(n+1)) * avg W
    rw [← avg_mul]
    simp_rw [show ∀ u, defect (Critical.index n) J u = rate T C t u / E C t - 1
      from defect_ratio P T hT ht.le]
    refine avg_mono (((hdens.div_const _).sub continuous_const).pow 2) (continuous_const.mul hw)
      fun u => scalar_defect (height_positive P T ht.le u) ?_ h₀
    change J.innerSupportFun u.val ≤ 2
    linarith [(abs_le.mp (hk u).1).2]
  rw [(derivative_frame P T hT ht).deriv]
  calc
    1 - E C t ≤ (E C t)⁻¹ - 1 := by
      have h' : 2 - E C t ≤ (E C t)⁻¹ := by
        rw [← one_div,le_div_iff₀ hp]
        nlinarith [sq_nonneg (1 - E C t)]
      linarith
    _ ≤ B * ((4 * 2^(n+1)) * mean W) := le_trans (le_abs_self _) (he.trans (mul_le_mul_of_nonneg_left hv hB.le))
    _ ≤ B * (4*2^(n+1)) * (((n:ℝ)+1) * mean W) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hnn (by simp)) (by positivity)

end GaussFlow.Dissipation
