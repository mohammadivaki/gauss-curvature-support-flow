module

public import GaussFlow.CapPlanar
public import GaussFlow.CapWidth

/-! # The planar inequalities in §10 -/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Real
open scoped Pointwise
open ChristoffelMinkowski.Spherical RadiiFlow
open CurvatureImageIterations (translate unitBall)
open UnifiedFlow.Image (vol vol_pos)

namespace GaussFlow.Entropy

set_option maxHeartbeats 600000

variable {p : ℝ} {K : ConvexBody (Ambient 1)}

theorem theorem_10_2_gt_one (hK : (interior (K : Set (Ambient 1))).Nonempty) (hp : 1 < p) :
    π * (2 * π) ^ (-2 / p) * vol (image p (fun _ => 1) K) / vol K ≤ A p (fun _ => 1) K := by
  have h := disk_entropy_bound (by linarith) hp.ne' hK
  have hV := vol_pos hK
  have hJ := vol_pos (one_image one_pos hp.ne' hK).full
  have hB := one_B_pos one_pos hp.ne' hK
  replace h := (div_le_div_right_of_neg (sub_neg.mpr hp)).mp h
  replace h := (Real.log_le_log_iff (by positivity) hB).mp h
  rw [B,pow_one] at h
  field_simp at h ⊢
  linarith only [h]

theorem theorem_10_2_lt_one (hK : (interior (K : Set (Ambient 1))).Nonempty)
    (hp : -2 < p) (hp' : p < 1) :
    A p (fun _ => 1) K ≤ π * (2 * π) ^ (-2 / p) * vol (image p (fun _ => 1) K) / vol K := by
  have h := disk_entropy_bound hp hp'.ne hK
  have hV := vol_pos hK
  have hJ := vol_pos (one_image one_pos hp'.ne hK).full
  have hB := one_B_pos one_pos hp'.ne hK
  replace h := (div_le_div_iff_of_pos_right (sub_pos.mpr hp')).mp h
  replace h := (Real.log_le_log_iff hB (by positivity)).mp h
  rw [B,pow_one] at h
  field_simp at h ⊢
  linarith only [h]

/-- Theorem 10.2. The support function in each integral is that of K − eₚ(K). -/
theorem theorem_10_2 (hK : (interior (K : Set (Ambient 1))).Nonempty) :
    (∀ p : ℝ, 1 < p →
      π * (2 * π) ^ (-2 / p) * vol (image p (fun _ => 1) K) / vol K ≤
        vol K * (∫ u : Sphere 1, shifted p (fun _ => 1) K u ^ p ∂dω 1) ^ (-2 / p)) ∧
    (∀ p : ℝ, -2 < p → p < 1 → p ≠ 0 →
      vol K * (∫ u : Sphere 1, shifted p (fun _ => 1) K u ^ p ∂dω 1) ^ (-2 / p) ≤
        π * (2 * π) ^ (-2 / p) * vol (image p (fun _ => 1) K) / vol K) ∧
    vol K * Real.exp ((∫ u : Sphere 1, -Real.log (shifted 0 (fun _ => 1) K u) ∂dω 1) / π) ≤
      π * vol (image 0 (fun _ => 1) K) / vol K := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have h := theorem_10_2_gt_one hK hp
    norm_num [A, (show p ≠ 0 by linarith), RadiiFlow.Entropy.moment] at h
    exact h
  · intro p hp hp' hne
    have h := theorem_10_2_lt_one hK hp hp'
    norm_num [A, hne, RadiiFlow.Entropy.moment] at h
    exact h
  · have h := theorem_10_2_lt_one (p:=0) hK (by norm_num) (by norm_num)
    have hω : omega 1 = π := disk_area
    simpa [A, RadiiFlow.Entropy.logMoment, hω, integral_neg] using h

/-- Lemma 10.3. -/
theorem lemma_10_3 (hK : (interior (K : Set (Ambient 1))).Nonempty) (hp : 1 < p) :
    π * vol (image p (fun _ => 1) K) / vol K ≤ vol K / (width K / 2)^2 :=
  lemma_10_3_of_10_2 hK hp (theorem_10_2_gt_one hK hp)

/-- Theorem 10.4. The proof gives γ = 32 and ε₀ = 1/16. -/
theorem theorem_10_4 (hK : (interior (K : Set (Ambient 1))).Nonempty) (hp : 1 < p) :
    ∃ γ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, ε ≤ ε₀ →
      vol K / vol (image p (fun _ => 1) K) ≤ 1 + ε →
      ∃ x ∈ interior (K : Set (Ambient 1)), ∃ R : ℝ, 0 < R ∧
        dist (√(π / vol K) • translate K (-x)) (R • unitBall 2) ≤ γ * ε ^ (1 / 3 : ℝ) :=
  theorem_10_4_of_10_2 hK hp (theorem_10_2_gt_one hK hp)

end GaussFlow.Entropy
