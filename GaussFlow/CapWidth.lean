module

public import GaussFlow.CapMean
public import GaussFlow.EntropyImage

/-! # The passage from Theorem 10.2 to Theorem 10.4

We translate by the entropy point, apply Hölder's inequality to the
support function and 1, and use translation invariance of the mean width.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace Pointwise
open ChristoffelMinkowski.Spherical RadiiFlow
open CurvatureImageIterations (translate unitBall)
open UnifiedFlow.Center (gap_eq)
open UnifiedFlow.Image (vol vol_pos)

namespace GaussFlow.Entropy

set_option maxHeartbeats 600000

variable {K : ConvexBody (Ambient 1)} {p ε : ℝ}

theorem holder_width (hK : (interior (K : Set (Ambient 1))).Nonempty) (hp : 1 < p) :
    width K / 2 ≤
      (RadiiFlow.Entropy.moment (dω 1) (fun _ => 1) p (shifted p (fun _ => 1) K)) ^
        (1 / p) / (2 * π) ^ (1 / p) := by
  let f := shifted p (fun _ => 1) K
  have hf : ∀ u, 0 < f u := shifted_pos one_pos hK continuous_const
    (fun _ => one_pos) (Admissible.of_one hp.ne' K)
  have hc : Continuous f := shifted_cont _ _ _
  have hx : width K / 2 = (∫ u : Sphere 1, f u ∂dω 1) / (2 * π) := by
    let x := point p (fun _ => 1) K
    have hg : f = UnifiedFlow.Bounds.profile ((-x) +ᵥ K) := gap_eq K x
    rw [← width_vadd (-x) K, width, hg]
    change (∫ u : Sphere 1, ((-x) +ᵥ K).innerSupportFun u.val ∂dω 1) / π / 2 =
      (∫ u : Sphere 1, ((-x) +ᵥ K).innerSupportFun u.val ∂dω 1) / (2 * π)
    ring
  rw [hx]
  simp only [RadiiFlow.Entropy.moment,div_one]
  exact holder_circle hp hc hf

/-- Lemma 10.3. Apply Hölder's inequality to the right side of the
first inequality of Theorem 10.2. -/
theorem lemma_10_3_of_10_2 (hK : (interior (K : Set (Ambient 1))).Nonempty) (hp : 1 < p)
    (h102 : π * (2 * π) ^ (-2 / p) * vol (image p (fun _ => 1) K) / vol K ≤
      A p (fun _ => 1) K) :
    π * vol (image p (fun _ => 1) K) / vol K ≤ vol K / (width K / 2)^2 := by
  have hm := shifted_moment_pos one_pos hK continuous_const
    (fun _ => one_pos) (Admissible.of_one hp.ne' K)
  norm_num [A, (show p ≠ 0 by linarith)] at h102
  exact width_comparison (vol_pos hK) measureReal_nonneg hm (width_half_pos hK)
    h102 (holder_width hK hp)

/-- Theorem 10.4 from Lemma 10.3, with explicit uniform constants. -/
theorem disk_of_ratio (hK : (interior (K : Set (Ambient 1))).Nonempty) (hp : 1 < p)
    (h102 : π * (2 * π) ^ (-2 / p) * vol (image p (fun _ => 1) K) / vol K ≤
      A p (fun _ => 1) K)
    (hJ : 0 < vol (image p (fun _ => 1) K)) (he : 0 ≤ ε) (he' : ε ≤ 1 / 16)
    (hratio : vol K / vol (image p (fun _ => 1) K) ≤ 1 + ε) :
    ∃ x ∈ interior (K : Set (Ambient 1)), ∃ R : ℝ, 0 < R ∧
      dist (√(π / vol K) • translate K (-x)) (R • unitBall 2) ≤ 32 * ε ^ (1 / 3 : ℝ) := by
  have hw := lemma_10_3_of_10_2 hK hp h102
  have hm := width_half_pos hK
  rw [width_half] at hw hm
  have hm' : 0 < ConvexBody.mixedVolume ![K,unitBall 2] :=
    (div_pos_iff_of_pos_right pi_pos).mp hm
  exact disk_stability hK he he' (width_ratio (vol_pos hK) hJ hm' hw hratio)

/-- The quantifiers in Theorem 10.4, with γ = 32 and ε₀ = 1/16. -/
theorem theorem_10_4_of_10_2 (hK : (interior (K : Set (Ambient 1))).Nonempty) (hp : 1 < p)
    (h102 : π * (2 * π) ^ (-2 / p) * vol (image p (fun _ => 1) K) / vol K ≤
      A p (fun _ => 1) K) :
    ∃ γ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, ε ≤ ε₀ →
      vol K / vol (image p (fun _ => 1) K) ≤ 1 + ε →
      ∃ x ∈ interior (K : Set (Ambient 1)), ∃ R : ℝ, 0 < R ∧
        dist (√(π / vol K) • translate K (-x)) (R • unitBall 2) ≤ γ * ε ^ (1 / 3 : ℝ) := by
  have ha := Admissible.of_one hp.ne' K
  have I := image_spec one_pos hK continuous_const (fun _ => one_pos) ha
  have hJ := vol_pos I.full
  have hv := (remark_3_6 one_pos hK continuous_const (fun _ => one_pos) ha I).2.1
  refine ⟨32, by norm_num, 1/16, by norm_num, ?_⟩
  intro ε he' hr
  have he : 0 ≤ ε := by linarith only [hr, (one_le_div hJ).mpr hv]
  exact disk_of_ratio hK hp h102 hJ he he' hr

end GaussFlow.Entropy
