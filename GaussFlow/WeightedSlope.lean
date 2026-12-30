module

public import GaussFlow.WeightedVariation

/-! # The initial sign in the weighted case of Lemma 5.3 -/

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

open UnifiedFlow.Image ChristoffelMinkowski.Introduction

private theorem integral_width (K : ConvexBody (Ambient 1)) :
    mixed (dω 1) (profile K) weight = 2 * mix unit K := by
  rw [mix,unit,integral_areaMeasure _ (unitSupport_strict 1) le_rfl]
  change _ = 2 * (mixed (dω 1) (profile K) (bodyS 1 (unitSupport 1)) / ((1:ℕ)+1:ℝ))
  rw [unitSupport_density le_rfl]
  unfold weight
  norm_num
  ring


theorem weighted_volume (hK : K 0 = offset +ᵥ unit) :
    2 * vol (K 0) = ∫ _ : Sphere 1, (1:ℝ) ∂dω 1 := by
  have hh := integral_width unit
  rw [unit_profile,mix_self,mixed] at hh
  rw [hK,← mix_self,mix_translate,mix_self]
  simpa [weight] using hh.symm

variable (G : Trajectory (-1) phi (Ico 0 T) K S) (hK : K 0 = offset +ᵥ unit)
include G hK

theorem initial_speed :
    S 0 = weight ∧ velocity K S 0 = speedW := by
  have hd := (G.expands 0 G.start).1
  have he : supports K 0 = fun u => initial u.val := by rw [supports,hK,translated_profile]
  rw [he] at hd
  have hσ : S 0 = weight := hd.unique density
  refine ⟨hσ,?_⟩
  ext u
  rw [velocity,RadiiFlow.Entropy.rate,mul_zero,sub_zero,RadiiFlow.Entropy.speed,hσ,he]
  simp [weight,initial,speedW,show (2:ℝ)- -1 = ↑(3:ℕ) by norm_num]

theorem change_negative : changeUpper K S 0 < 0 := by
  let _ : Nonempty (Sphere 1) := directions_nonempty _
  obtain ⟨hσ,hv⟩ := initial_speed G hK
  have h₁ : U (-1) phi K S 0 = ∫ u, speedW u ∂dω 1 := by
    have hh := (G.flow.integral_rate (μ:=dω 1) G.start).symm
    rw [zero_mul,sub_zero] at hh
    change U (-1) phi K S 0 = ∫ u, velocity K S 0 u * S 0 u ∂dω 1 at hh
    simpa only [hv,hσ,weight,mul_one] using hh
  have h₂ : changeTest K S 0 = -(∫ u, a u * speedW u ∂dω 1) := by
    simp [changeTest,dist_zero hK,weight,hv,integral_neg]
  have h₃ : test K 0 = ∫ u, a u ∂dω 1 := by simp [test,dist_zero hK,weight]
  have h₀ : 0 < test K 0 := by
    rw [test_eq]
    exact moment_pos _ phi_cont phi_pos (Center.gap_cont _ _) (dist_pos G hK G.start) _
  have hh := strict_speed
  rw [← h₁,← h₃,← weighted_volume hK] at hh
  rw [changeUpper,h₂]
  linarith only [mul_lt_mul_of_pos_left hh h₀]

end GaussFlow.Planar.Disk
