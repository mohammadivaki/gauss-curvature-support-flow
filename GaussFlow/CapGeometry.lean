module

public import GaussFlow.CapEstimate
public import CurvatureImageIterations.ConvexGeometry.SupportFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Real CurvatureImageIterations
open scoped RealInnerProductSpace Pointwise

namespace GaussFlow

variable {K : ConvexBody (E 2)} {R a ε : ℝ}

theorem plane_closedBall_area (hR : 0 ≤ R) :
    volume.real (closedBall (0 : E 2) R) = π * R ^ 2 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal pi_pos.le, mul_comm]

/-- Every support line of K cuts off a disjoint open cap of the enclosing disk. -/
theorem area_plus_cap (hR : 0 ≤ R) (hV : volume.real (K : Set (E 2)) = π)
    (hsub : (K : Set (E 2)) ⊆ closedBall 0 R)
    {u : Sphere 2} (ha : supportOnSphere K u ≤ a) :
    π + volume.real (diskCap R a u.val) ≤ π * R^2 := by
  have hc : diskCap R a u.val ⊆ closedBall (0 : E 2) R :=
    fun z hz => mem_closedBall_zero_iff.mpr hz.1.le
  have hd : Disjoint (K : Set (E 2)) (diskCap R a u.val) :=
    disjoint_left.mpr fun _ hz h => not_lt_of_ge ((inner_le_supportFn hz u.val).trans ha) h.2
  have hfin : volume (closedBall (0 : E 2) R) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  calc
    π + volume.real (diskCap R a u.val) =
        volume.real ((K : Set (E 2)) ∪ diskCap R a u.val) := by
      rw [measureReal_union' hd K.isCompact.measurableSet K.isCompact.measure_lt_top.ne
        (measure_ne_top_of_subset hc hfin), hV]
    _ ≤ volume.real (closedBall (0 : E 2) R) := measureReal_mono (union_subset hsub hc) hfin
    _ = _ := plane_closedBall_area hR

/-- A support line closest to the origin realizes the Hausdorff distance as the
height of the missing cap. The center lies inside K since a half disk has
insufficient area. -/
theorem disk_cap_stability (he : 0 ≤ ε) (he' : ε ≤ 1 / 16) (hR : R = 1 / (1 - √ε))
    (hV : volume.real (K : Set (E 2)) = π)
    (hsub : (K : Set (E 2)) ⊆ closedBall 0 R) :
    HasOriginInInterior K ∧ dist K (R • unitBall 2) ≤ 32 * ε ^ (1 / 3 : ℝ) := by
  obtain ⟨hr, hr', _⟩ := cap_radius he he' hR
  have hupper := (subset_closedBall_iff_supportOnSphere_le hr.le).mp hsub
  have hex : (univ : Set (Sphere 2)).Nonempty :=
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩, mem_univ _⟩
  obtain ⟨u, -, hm⟩ := isCompact_univ.exists_isMinOn hex (continuous_supportOnSphere K).continuousOn
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hp : 0 < supportOnSphere K u := by
    by_contra! h
    have hh := area_plus_cap hr.le hV hsub h
    rw [diskCap_half hu hr] at hh
    have hsq : R ^ 2 < 2 := by nlinarith
    linarith only [hh,mul_lt_mul_of_pos_left hsq pi_pos]
  refine ⟨hasOriginInInterior_of_pos_lower_bound hp (fun v => hm (mem_univ v)), ?_⟩
  have hdist : dist K (R • unitBall 2) = R - supportOnSphere K u := by
    apply le_antisymm
    · apply dist_le_of_abs_supportOnSphere_sub_le (sub_nonneg.mpr (hupper u))
      intro v
      rw [supportOnSphere_smul_body _ hr.le, supportOnSphere_unitBall, mul_one,
        abs_of_nonpos (sub_nonpos.mpr (hupper v)), neg_sub]
      exact sub_le_sub_left (hm (mem_univ v)) _
    · have h := supportOnSphere_sub_le_dist (R • unitBall 2) K u
      rw [supportOnSphere_smul_body _ hr.le, supportOnSphere_unitBall, mul_one, dist_comm] at h
      exact h
  rw [hdist]
  exact cap_height hu he he' hR hp.le (hupper u)
    (area_plus_cap hr.le hV hsub (u := u) le_rfl)

end GaussFlow
