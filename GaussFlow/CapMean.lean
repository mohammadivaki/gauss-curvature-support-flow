module

public import GaussFlow.CapStability
public import GaussFlow.CapHolder
public import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Real ConvexBody
open scoped RealInnerProductSpace Pointwise
open ChristoffelMinkowski.Spherical RadiiFlow
open CurvatureImageIterations (translate unitBall)
open UnifiedFlow.Image (vol mix)

namespace GaussFlow.Entropy

set_option maxHeartbeats 600000

variable {K : ConvexBody (Ambient 1)}

/-- The planar mean width w(K) on p. 2162. -/
def width (K : ConvexBody (Ambient 1)) : ℝ :=
  (∫ u : Sphere 1, K.innerSupportFun u.val ∂dω 1) / π

theorem width_quermass (K : ConvexBody (Ambient 1)) :
    width K / 2 = quermassintegralMixed 1 K / π := by
  have h := quermassintegralMixed_pred_eq_integral (n := 2) (by decide) K
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at h
  rw [h, width]
  change (∫ u : Sphere 1, K.innerSupportFun u.val ∂dω 1) / π / 2 =
    1 / 2 * (∫ u : Sphere 1, K.innerSupportFun u.val ∂dω 1) / π
  ring

theorem width_half (K : ConvexBody (Ambient 1)) :
    width K / 2 = mixedVolume ![K, unitBall 2] / π := by
  rw [width_quermass,quermassintegralMixed_def,CurvatureImageIterations.unitBall_eq_closedUnitBall]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem width_half_pos (hK : (interior (K : Set (Ambient 1))).Nonempty) :
    0 < width K / 2 := by
  rw [width_quermass]
  exact div_pos (quermassintegralMixed_pos_of_nonempty_interior 1 hK) pi_pos

theorem width_vadd (x : Ambient 1) (K : ConvexBody (Ambient 1)) :
    width (x +ᵥ K) = width K := by
  have h := width_quermass (x +ᵥ K)
  rw [quermassintegralMixed_vadd,← width_quermass] at h
  linarith

private theorem disk_mixed_area (K : ConvexBody (Ambient 1)) :
    mix (unitBall 2) K = mixedVolume ![K,unitBall 2] := by
  rw [UnifiedFlow.Image.mix_eq, mixedQuermassintegral_def,
    ← mixedVolume_comp_perm ![K,unitBall 2] (Equiv.swap (0 : Fin 2) 1)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Urysohn's inequality on p. 2162, with equality precisely for disks. -/
theorem urysohn_plane (hK : (interior (K : Set (Ambient 1))).Nonempty) :
    vol K / (width K / 2)^2 ≤ π ∧
    (vol K / (width K / 2)^2 = π ↔
      ∃ (d : ℝ) (x : Ambient 1), 0 < d ∧ K = x +ᵥ d • unitBall 2) := by
  have hd : (interior (unitBall 2 : Set (Ambient 1))).Nonempty :=
    ⟨0, CurvatureImageIterations.hasOriginInInterior_unitBall 2⟩
  have h := UnifiedFlow.Image.minkowski (by decide : 0 < 1) (unitBall 2) K
  have he := UnifiedFlow.Image.minkowski_eq_iff (by decide : 0 < 1) hd hK
  rw [disk_area, pow_one, disk_mixed_area] at h he
  norm_num only [Nat.reduceAdd] at h he
  have hw := sq_pos_of_pos (width_half_pos hK)
  rw [div_le_iff₀ hw, div_eq_iff hw.ne', width_half, ← he]
  have := pi_pos
  constructor
  · field_simp
    linarith only [h]
  · field_simp
    constructor <;> intro H <;> linarith only [H]

end GaussFlow.Entropy
