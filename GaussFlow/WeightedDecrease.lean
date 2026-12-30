module

public import GaussFlow.WeightedSlope

/-! # The centering in the second assertion of Lemma 5.3

For the translated unit disk at p = −1, keep its initial center in the
integral. This gives an upper bound on the actual functional, with equality
at time zero. The upper bound is strictly decreasing for small times. -/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy UnifiedFlow UnifiedFlow.Bounds
open UnifiedFlow.Image (vol)
open GaussFlow.Entropy GaussFlow.Entropy.Trajectory

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {T t : ℝ} {K : ℝ → ConvexBody (Ambient 1)} {S : ℝ → Profile 1}

variable (G : Trajectory (-1) phi (Ico 0 T) K S) (hK : K 0 = offset +ᵥ unit)
include G hK

theorem upper_bounds (ht : t ∈ Ico 0 T) : A (-1) phi (K t) ≤ upper K t := by
  let _ : Nonempty (Sphere 1) := directions_nonempty _
  have he := point_spec one_pos (G.full ht) phi_cont phi_pos
    (Admissible.of_weighted (p:= -1) (by norm_num) phi (K t))
  have hh : offset ∈ interior (K t : Set (Ambient 1)) := interior_of_gap (dist_pos G hK ht)
  let x := point (-1) phi (K t)
  have h₀ : 0 < Center.energy (K t) (-1) phi x :=
    moment_pos _ phi_cont phi_pos (Center.gap_cont _ _) he.pos _
  have h : Center.energy (K t) (-1) phi x ≤ test K t := by
    rw [test_eq]
    by_cases h : x = offset
    · exact le_of_eq (congrArg (Center.energy (K t) (-1) phi) h)
    exact (he.neg (by norm_num) phi_cont phi_pos hh h).le
  rw [A,ite_eq_right (by norm_num : (-1:ℝ) ≠ 0),
    show -(((1:ℕ):ℝ)+1) / (-1:ℝ) = 2 by norm_num,Real.rpow_two,upper]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le h 2) (G.volume_pos ht).le

omit G in
theorem upper_initial : A (-1) phi (K 0) = upper K 0 := by
  rw [A,ite_eq_right (by norm_num : (-1:ℝ) ≠ 0),
    show -(((1:ℕ):ℝ)+1) / (-1:ℝ) = 2 by norm_num,Real.rpow_two,upper,test_eq,
    shifted,weighted_point hK]
  rfl

theorem decrease :
    ∃ r ∈ Ioo (0:ℝ) T, ∀ t ∈ Ioc 0 r, A (-1) phi (K t) < A (-1) phi (K 0) := by
  have hn := (change_cont G hK 0 G.start).eventually
    (gt_mem_nhds (change_negative G hK))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let r := min T δ / 2
  have hT := G.start.2
  have hr : 0 < r := half_pos (lt_min hT hδ)
  have h₁ : r < T := (half_lt_self (lt_min hT hδ)).trans_le (min_le_left _ _)
  have h₂ : r < δ := (half_lt_self (lt_min hT hδ)).trans_le (min_le_right _ _)
  have hi : Icc 0 r ⊆ Ico 0 T := Icc_subset_Ico_right h₁
  have hU : StrictAntiOn (upper K) (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((upper_cont G hK).mono hi)
    intro s hs
    have hu := interior_subset hs
    rw [(upper_deriv G hK (interior_mono hi hs)).deriv]
    have hb : s ∈ Metric.ball (0:ℝ) δ := by
      rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg hu.1]
      exact hu.2.trans_lt h₂
    exact hd ⟨hb,hi hu⟩
  refine ⟨r,⟨hr,h₁⟩,?_⟩
  intro s hs
  have hm : s ∈ Icc 0 r := ⟨hs.1.le,hs.2⟩
  rw [upper_initial hK]
  exact (upper_bounds G hK (hi hm)).trans_lt (hU (left_mem_Icc.mpr hr.le) hm hs.1)

end GaussFlow.Planar.Disk

namespace GaussFlow
open Planar.Disk

theorem lemma_5_3_weighted_off_center :
    ∃ T : ℝ, 0 < T ∧ ∃ (K : ℝ → ConvexBody (Ambient 1)) (S : ℝ → Profile 1),
      K 0 = offset +ᵥ unit ∧ point (-1) phi (K 0) ≠ 0 ∧
      Trajectory (-1) phi (Ico 0 T) K S ∧
      ∃ r ∈ Ioo 0 T, ∀ t ∈ Ioc 0 r, A (-1) phi (K t) < A (-1) phi (K 0) := by
  obtain ⟨T,hT,K,S,hK,G⟩ := weighted_solution
  refine ⟨T,hT,K,S,hK,?_,G,decrease G hK⟩
  rw [weighted_point hK]
  exact norm_ne_zero_iff.mp (by rw [offset,norm_smul,norm_eq_of_mem_sphere]; norm_num)

end GaussFlow
