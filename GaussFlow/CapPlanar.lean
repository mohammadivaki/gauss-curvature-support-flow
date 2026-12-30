module

public import GaussFlow.CapStart
public import GaussFlow.CapStability
public import UnifiedFlow.ImagePlanar

/-! # The value of B on the planar limit in Theorem 10.2 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open CurvatureImageIterations (unitBall)
open UnifiedFlow
open UnifiedFlow.Image (vol vol_pos)

namespace GaussFlow.Entropy

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℝ} {K : ConvexBody (Ambient 1)}

theorem unit_disk_support (u : Sphere 1) : (unitBall 2).innerSupportFun u.val = 1 := by
  rw [← CurvatureImageIterations.supportFn_eq_innerSupportFun,
    CurvatureImageIterations.supportFn_unitBall, norm_eq_of_mem_sphere]

theorem disk_interior : (interior (unitBall 2 : Set (Ambient 1))).Nonempty :=
  ⟨0,CurvatureImageIterations.hasOriginInInterior_unitBall 2⟩

/-- At p = 0 the disk has logarithmic moment zero. -/
theorem A_disk (p : ℝ) :
    A p (fun _ => 1) (unitBall 2) = π * (2 * π) ^ (-2 / p) := by
  have he : point p (fun _ => 1) (unitBall 2) = 0 :=
    point_even p disk_interior continuous_const (fun _ => one_pos) (fun _ => rfl)
      (fun u => (unit_disk_support (-u)).trans (unit_disk_support u).symm)
  have hh : shifted p (fun _ => 1) (unitBall 2) = fun _ => 1 := by
    rw [shifted,he,gap_zero]
    exact funext unit_disk_support
  have hm : (dω 1).real univ = 2 * π := by
    change (CurvatureImageIterations.sphereMeasure 2).real univ = 2 * π
    rw [CurvatureImageIterations.sphereMeasure_real_univ (by decide)]
    change (2:ℕ) * vol (unitBall 2) = _
    rw [disk_area,Nat.cast_ofNat]
  rw [A,hh,disk_area]
  by_cases h : p = 0
  · simp [h,RadiiFlow.Entropy.logMoment]
  norm_num [h,RadiiFlow.Entropy.moment,hm]

/-- The uniqueness step of Theorem A1 applied to the fixed point in §8.1. -/
theorem fixed_disk (hp : -2 < p) (hp1 : p ≠ 1) (I : Image.IsImage p (fun _ => 1) K K) :
    ∃ r : ℝ, 0 < r ∧ K = r • unitBall 2 := by
  have hc := Image.coeff_pos continuous_const (fun _ => one_pos) I.inside
  have hφ : Newton.Smooth (fun _ : Ambient 1 => (1:ℝ)) := fun _ => contDiffAt_const
  obtain ⟨hs,hg⟩ := WeakRegularity.regular (p := p) one_pos I.inside hc hφ
    (fun _ => one_pos) I.area
  obtain ⟨hy,hsol⟩ := WeakMeasure.soliton (p:=p) (φ := fun _ => 1)
    one_pos I.inside hs (fun _ => one_pos) hc hg
  have he : ∃ r : ℝ, 0 < r ∧ ∀ u : Sphere 1, K.innerSupportFun u.val = r := by
    rcases hp1.lt_or_gt with h|h
    · exact Image.planar_constant hp h hy hsol
    exact RadiiFlow.Entropy.constant_soliton one_pos le_rfl h hy hsol
  obtain ⟨r, hr, h⟩ := he
  refine ⟨r,hr,ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr ?_⟩
  intro u
  rw [ConvexBody.innerSupportFun_smul hr.le,unit_disk_support u,mul_one]
  exact h u

theorem B_fixed_disk (hp : -2 < p) (hp1 : p ≠ 1) (I : Image.IsImage p (fun _ => 1) K K) :
    B p (fun _ => 1) K = π * (2 * π) ^ (-2 / p) := by
  rw [B, one_image_eq one_pos hp1 I, div_self (vol_pos I.full).ne', one_pow, mul_one]
  obtain ⟨r,hr,h⟩ := fixed_disk hp hp1 I
  rw [h,A_smul one_pos hp1 disk_interior hr,A_disk]

/-- The comparison of B with its disk value, first for smooth bodies
and then for arbitrary bodies by Theorem 7.6. -/
theorem disk_entropy_bound (hp : -2 < p) (hp1 : p ≠ 1)
    (hi : (interior (K : Set (Ambient 1))).Nonempty) :
    Real.log (B p (fun _ => 1) K) / (1 - p) ≤
      Real.log (π * (2 * π) ^ (-2 / p)) / (1 - p) := by
  obtain ⟨D,hD,ht⟩ := B_approx one_pos hp1 hi
  refine le_of_tendsto ((ht.log (one_B_pos one_pos hp1 hi).ne').div_const _)
    (Eventually.of_forall fun i => ?_)
  obtain ⟨J,I,h⟩ := smooth_to_fixed one_pos (by push_cast; linarith : -(↑(1:ℕ):ℝ)-1 < p)
    hp1 (hD i).1 (hD i).2.1 (hD i).2.2
  rw [B_fixed_disk hp hp1 I] at h
  exact h

end GaussFlow.Entropy
