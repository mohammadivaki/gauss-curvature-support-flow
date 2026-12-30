module

public import GaussFlow.CapGeometry
public import GaussFlow.CapSchneiderScalar
public import GaussVendor.Bonnesen
public import CurvatureImageIterations.ConvexGeometry.VolumeAndBlaschke
public import UnifiedFlow.ImageMixed

/-! # The circumradius and the enclosing disk in Theorem 10.4

For area π the half mean width is V(K,B)/π. In Schneider's planar
inequality the left side is the square of this quantity minus 1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Real ConvexBody
open scoped RealInnerProductSpace Pointwise
open ChristoffelMinkowski.Spherical
open CurvatureImageIterations (E translate unitBall)
open UnifiedFlow.Image (vol)

namespace GaussFlow

set_option maxHeartbeats 600000

variable {K : ConvexBody (Ambient 1)} {ε : ℝ}

theorem disk_area : vol (unitBall 2) = π := by
  change volume.real (closedBall (0 : E 2) 1) = π
  rw [plane_closedBall_area zero_le_one, one_pow, mul_one]

private theorem disk_nonempty :
    (interior (unitBall 2 : Set (Ambient 1))).Nonempty :=
  ⟨0, CurvatureImageIterations.hasOriginInInterior_unitBall 2⟩

private theorem disk_encloses (hK : (interior (K : Set (Ambient 1))).Nonempty) :
    ∃ x : Ambient 1, translate K (-x) ≤ relativeOutradius K (unitBall 2) • unitBall 2 := by
  obtain ⟨x,hx⟩ := exists_le_vadd_smul_of_relativeOutradius hK disk_nonempty
  refine ⟨x, fun z hz => ?_⟩
  rw [CurvatureImageIterations.mem_translate,sub_neg_eq_add] at hz
  obtain ⟨w,hw,he⟩ := mem_vadd_set.mp (hx hz)
  rw [vadd_eq_add, add_comm z] at he
  exact add_left_cancel he ▸ hw

/-- Schneider [43, (7.31)], at the circumradius of a plane body of area π. -/
theorem schneider_731 (hK : (interior (K : Set (Ambient 1))).Nonempty) (hV : vol K = π) :
    let ρ := relativeOutradius K (unitBall 2)
    let w := mixedVolume ![K,unitBall 2] / π
    1 ≤ ρ ∧ (1 - 1 / ρ)^2 ≤ (w - 1 / ρ)^2 ∧ (w - 1 / ρ)^2 ≤ w^2 - 1 := by
  intro ρ w
  have hp : 0 < ρ := relativeOutradius_pos hK disk_nonempty
  have hρ : 1 ≤ ρ := by
    obtain ⟨x, hx⟩ := disk_encloses hK
    have hu := CurvatureImageIterations.vol_mono hx
    rw [CurvatureImageIterations.vol_translate,
      CurvatureImageIterations.vol_smul_of_nonneg hp.le] at hu
    change vol K ≤ ρ ^ 2 * vol (unitBall 2) at hu
    rw [hV,disk_area] at hu
    by_contra! h
    have hh : ρ ^ 2 < 1 := by nlinarith
    linarith only [hu, mul_lt_mul_of_pos_right hh pi_pos]
  have hb := relative_bonnesen_fin_two K (unitBall 2) hK disk_nonempty
    (relativeInradius_le_relativeOutradius hK disk_nonempty) le_rfl
  change vol K / ρ + ρ * vol (unitBall 2) ≤ 2 * mixedVolume ![K, unitBall 2] at hb
  rw [hV,disk_area] at hb
  exact ⟨hρ,schneider_square hρ hb⟩

/-- In the normalization V(K) = π, the center of the smallest enclosing disk
also serves for the disk of radius 1/(1-√ε) used on p. 2163. -/
theorem normalized_disk_stability (hK : (interior (K : Set (Ambient 1))).Nonempty)
    (hV : vol K = π) (he : 0 ≤ ε) (he' : ε ≤ 1 / 16)
    (hw : mixedVolume ![K, unitBall 2] ^ 2 ≤ π * π * (1 + ε)) :
    ∃ x ∈ interior (K : Set (Ambient 1)),
      dist (translate K (-x)) ((1 / (1 - √ε)) • unitBall 2) ≤ 32 * ε ^ (1 / 3 : ℝ) := by
  obtain ⟨hρ,h₁,h₂⟩ := schneider_731 hK hV
  have hr := schneider_radius hρ he he' hw (h₁.trans h₂)
  obtain ⟨x,hx⟩ := disk_encloses hK
  have hsub : (translate K (-x) : Set (Ambient 1)) ⊆ closedBall 0 (1 / (1 - √ε)) := by
    rintro z hz
    obtain ⟨y,hy,rfl⟩ := hx hz
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤
      relativeOutradius K (unitBall 2))]
    exact (mul_le_of_le_one_right (by linarith) hy').trans hr
  have ht : vol (translate K (-x)) = π := (CurvatureImageIterations.vol_translate K (-x)).trans hV
  obtain ⟨hc,hd⟩ := disk_cap_stability he he' rfl ht hsub
  exact ⟨x, CurvatureImageIterations.mem_interior_of_hasOriginInInterior_translate_neg hc, hd⟩

end GaussFlow
