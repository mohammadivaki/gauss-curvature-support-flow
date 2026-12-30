import GaussFlow.LutwakProduct
import GaussFlow.CriticalStart

/-! # Lutwak's inequality in Theorem 10.1 -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow
open UnifiedFlow.Image (vol vol_pos)
open CurvatureImageIterations (translate polarBody hasOriginInInterior_translate_neg)

namespace GaussFlow.Entropy

open GaussFlow.Critical (index one index_neg index_ne)

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K : ConvexBody (Ambient n)}

/-- Start (1.2) with the Santaló point at the origin. Lemma 5.1 removes
the dilation introduced in passing to the normalized flow. -/
theorem critical_B_smooth (hn : 0 < n) (hs : K.IsSmoothStrictlyConvex)
    (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hc : point (index n) (one n) K = 0) :
    B (index n) (one n) K ≤ ((n:ℝ)+1) * (omega n)^2 := by
  have H : IsPoint (index n) (one n) K (point (index n) (one n) K) :=
    one_point hn (index_ne n) hi
  rw [hc] at H
  have h₀ := H.2
  rw [gap_zero] at h₀
  obtain ⟨z,C,L,P,c,hc',hC⟩ := Critical.launch hn hs H.1 h₀
  have h := critical_B_flow hn P
  rw [hC] at h
  exact (B_smul hn (index_ne n) hi hc').symm.trans_le h

/-- Theorem 10.1 for arbitrary convex bodies. As elsewhere here the
ambient dimension is n+1, so that the volume quotient has exponent n.
The passage to the limit uses Theorem 7.6. -/
theorem theorem_10_1 (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    vol K * vol (polarBody (translate K (-(point (index n) (one n) K)))
      (hasOriginInInterior_translate_neg (one_point hn (index_ne n) hi).1)) ≤
        (vol (image (index n) (one n) K) / vol K)^n * (omega n)^2 ∧
    (vol (image (index n) (one n) K) / vol K)^n * (omega n)^2 ≤ (omega n)^2 := by
  apply lutwak_of_B hn hi
  obtain ⟨D,hD,ht⟩ := B_approx hn (index_ne n) hi
  exact le_of_tendsto ht (Eventually.of_forall fun i =>
    critical_B_smooth hn (hD i).1 (hD i).2.1 (hD i).2.2)

end GaussFlow.Entropy
