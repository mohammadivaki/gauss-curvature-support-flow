import GaussFlow.Position
import GaussVendor.NonSymmetricJohn

/-! # John's normalization in Lemma 7.8 and §8.2 -/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory CurvatureImageIterations

namespace GaussFlow.Affine

set_option maxHeartbeats 1500000

variable {n : ℕ} {K L : ConvexBody (E n)} {x : E n}


/-- With polar volume fixed, John gives a bound on the diameter
without a further dilation of the flow. -/
theorem john (hn : 2 ≤ n) (h : IsSantalo K) (hu : powerMean (-(n:ℝ)) K = 1) :
    ∃ U : E n ≃ₗ[ℝ] E n, LinearMap.det U.toLinearMap = 1 ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖U x - U y‖ ≤ 2 * (n:ℝ) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨e,hi,ho,_⟩ := Convex.exists_affineEquiv_john_ellipsoid K.convex K.isCompact ⟨0,h.1⟩
  have he (z : E n) : e z = e.linear z + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd 0 z
  have hB : unitBall n ≤ translate (linearImage e.linear.toLinearMap K) (-(-e 0)) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hi hx
    rw [mem_translate,neg_neg,he,add_sub_cancel_right]
    exact ⟨z,hz,rfl⟩
  obtain ⟨T,hT,hb⟩ := special hn _ (det_ge_one hn h hu _ _ hB)
  have hc (z : E n) (hz : z ∈ K) : ‖e z‖ ≤ (n:ℝ) := by
    simpa only [mem_closedBall_zero_iff, E,finrank_euclideanSpace_fin] using
      ho (mem_image_of_mem e hz)
  refine ⟨T,hT,fun x hx y hy => ?_⟩
  calc
    ‖T x - T y‖ = ‖T (x-y)‖ := by rw [map_sub]
    _ ≤ ‖e.linear (x-y)‖ := hb _
    _ = ‖e x - e y‖ := by rw [map_sub,he x,he y,add_sub_add_right_eq_sub]
    _ ≤ 2 * (n:ℝ) := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hc x hx) (hc y hy))

theorem bounded (hn : 2 ≤ n) (h : IsSantalo K) (hu : powerMean (-(n:ℝ)) K = 1) :
    ∃ U : E n ≃ₗ[ℝ] E n, LinearMap.det U.toLinearMap = 1 ∧
      (linearImage U.toLinearMap K : Set (E n)) ⊆ closedBall 0 (2 * (n:ℝ)) := by
  obtain ⟨U,hU,hb⟩ := john hn h hu
  refine ⟨U,hU,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_closedBall_zero_iff]
  change ‖U x‖ ≤ _
  simpa only [map_zero,sub_zero] using hb x hx 0 (interior_subset h.1)

theorem volume_bound (hn : 2 ≤ n) (h : IsSantalo K) (hu : powerMean (-(n:ℝ)) K = 1) :
    vol K ≤ volume.real (closedBall (0 : E n) (2 * (n:ℝ))) := by
  obtain ⟨U,hU,hb⟩ := bounded hn h hu
  rw [← vol_linearImage_of_det_eq_one hU K]
  exact measureReal_mono hb measure_closedBall_lt_top.ne

end GaussFlow.Affine
