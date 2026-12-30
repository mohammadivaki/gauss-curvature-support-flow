import LpStability.Minkowski
import LpStability.Scale
import LpStability.Center
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

variable {f : PosContSphere n} {m M : ℝ}

theorem moment_bounds (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) (h : CurvatureBounds K f p m M) :
    m * powerMean p K ≤ vol K / vol (unitBall n) ∧ vol K / vol (unitBall n) ≤ M * powerMean p K := by
  have hp := cont_power h0 p
  have hc : Continuous (fun u ↦ supportOnSphere K u * f u) :=
    (continuous_supportOnSphere K).mul f.continuous
  have he (u : Sphere n) : supportOnSphere K u ^ (1-p) * f u * supportOnSphere K u ^ p =
      supportOnSphere K u * f u := by
    rw [mul_right_comm, ← Real.rpow_add (supportOnSphere_pos_of_hasOriginInInterior h0 u),
      sub_add_cancel, Real.rpow_one]
  rw [← volume_identity hn h0 hf, powerMean, ← avg_mul, ← avg_mul]
  constructor
  · exact avg_mono (continuous_const.mul hp) hc fun u ↦ by
      rw [← he]; exact mul_le_mul_of_nonneg_right (h u).1
        (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 u) _).le
  · exact avg_mono hc (continuous_const.mul hp) fun u ↦ by
      rw [← he]; exact mul_le_mul_of_nonneg_right (h u).2
        (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 u) _).le

end LpStability
