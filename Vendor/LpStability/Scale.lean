import LpStability.Curvature
import LpStability.Average
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

variable {f : PosContSphere n} {m M t : ℝ}

def CurvatureBounds (K : ConvexBody (E n)) (f : PosContSphere n) (p m M : ℝ) : Prop :=
  ∀ u, m ≤ supportOnSphere K u ^ (1-p) * f u ∧ supportOnSphere K u ^ (1-p) * f u ≤ M

def scale (K : ConvexBody (E n)) : ℝ := (vol (unitBall n) / vol K) ^ (1 / (n:ℝ))

theorem scale_pos (h0 : HasOriginInInterior K) : 0 < scale K :=
  Real.rpow_pos_of_pos (div_pos (vol_unitBall_pos n) (vol_pos_of_hasOriginInInterior h0)) _

theorem normalized_eq (K : ConvexBody (E n)) : normalized K = scale K • K := rfl

theorem normalized_vol (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    vol (normalized K) = vol (unitBall n) := by
  have h := vol_pos_of_hasOriginInInterior h0
  rw [normalized_eq,vol_smul_of_nonneg (scale_pos h0).le,scale,one_div,
    Real.rpow_inv_natCast_pow (div_pos (vol_unitBall_pos n) h).le (by omega),
    div_mul_cancel₀ _ h.ne']

theorem normalized_origin (h0 : HasOriginInInterior K) : HasOriginInInterior (normalized K) :=
  hasOriginInInterior_smul (scale_pos h0) h0

theorem normalized_symm (h : IsOriginSymmetric K) : IsOriginSymmetric (normalized K) := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨-y, h y hy, smul_neg _ _⟩


end LpStability
