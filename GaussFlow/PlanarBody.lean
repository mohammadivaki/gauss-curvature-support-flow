module

public import GaussFlow.PlanarMaximum
public import RadiiFlow.Path

/-! # The short-time solution starting from an off-center disk -/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Introduction
open RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Bounds

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

theorem solution :
    ∃ T : ℝ, 0 < T ∧ ∃ (H S : ℝ → Profile 1) (K : ℝ → ConvexBody (Ambient 1)),
      H 0 = (fun u => initial u.val) ∧ K 0 = offset +ᵥ unit ∧
      Local.SmoothOn T H ∧ ExpandsOn 1 3 weight (Icc 0 T) H S ∧
      ∀ t ∈ Ico 0 T, profile (K t) = H t := by
  obtain ⟨T,hT,H,S,hi,hs,F,_⟩ :=
    Local.short_time (n := 1) (k := 1) (φ := fun _ => 1) one_pos le_rfl 3
      (fun _ => contDiffAt_const) (fun _ => one_pos) smooth positive strict
  obtain ⟨z,_,_,hz⟩ := hs.path hT
  have hex (t : ℝ) : ∃ K : ConvexBody (Ambient 1),
      (t = 0 → K = offset +ᵥ unit) ∧ (t ∈ Ico 0 T → profile K = H t) := by
    by_cases h : t = 0
    · subst t
      exact ⟨_,fun _ => rfl,fun _ => translated_profile.trans hi.symm⟩
    by_cases ht : t ∈ Ico 0 T
    · have hF := F t ⟨ht.1,ht.2.le⟩
      obtain ⟨B,hB,he,_⟩ := support_of_profile ⟨z t,hz t ht⟩ (fun u => (hF.2 u).1) hF.1
      refine ⟨supportBody B,fun h' => (h h').elim,fun _ => ?_⟩
      exact funext fun u => (supportBody_sphere B hB u).trans (congrFun he u)
    exact ⟨unit,fun h' => (h h').elim,fun h' => (ht h').elim⟩
  choose K hK using hex
  exact ⟨T,hT,H,S,K,hi,(hK 0).1 rfl,hs,F,fun t => (hK t).2⟩

theorem variation {T : ℝ} (hT : 0 < T) {H S : ℝ → Profile 1}
    (hi : H 0 = fun u => initial u.val)
    (F : ExpandsOn 1 3 weight (Icc 0 T) H S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ t ∈ Ioo 0 (min τ T), width (H t) (axis 0) ≠ width (H t) (axis 1) := by
  have hp := lt_min hτ hT
  have hs : Icc 0 (min τ T / 2) ⊆ Icc 0 T :=
    Icc_subset_Icc le_rfl ((half_lt_self hp).le.trans (min_le_right _ _))
  obtain ⟨t,ht,he⟩ := unequal_widths (half_pos hp) hi (S := S) (by
    intro t ht
    have h := F t (hs ht)
    exact ⟨h.1,fun u => ⟨(h.2 u).1,(h.2 u).2.mono hs⟩⟩)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.trans_lt (half_lt_self hp)⟩,he⟩
  rintro rfl
  apply he
  rw [hi]
  change 1 + ⟪offset,(axis 0).val⟫ + (1 + ⟪offset,-(axis 0).val⟫) =
    1 + ⟪offset,(axis 1).val⟫ + (1 + ⟪offset,-(axis 1).val⟫)
  rw [inner_neg_right,inner_neg_right]
  ring

end GaussFlow.Planar.Disk
