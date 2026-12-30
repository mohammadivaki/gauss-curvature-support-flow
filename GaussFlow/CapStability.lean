module

public import GaussFlow.CapSchneider

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Real ConvexBody
open scoped RealInnerProductSpace Pointwise
open ChristoffelMinkowski.Spherical
open CurvatureImageIterations (translate unitBall)
open UnifiedFlow.Image (vol vol_pos)

namespace GaussFlow

set_option maxHeartbeats 600000

variable {K : ConvexBody (Ambient 1)} {ε : ℝ}

private theorem cap_scale_mixed (K : ConvexBody (Ambient 1)) {s : ℝ} (hs : 0 ≤ s) :
    mixedVolume ![s • K, unitBall 2] = s * mixedVolume ![K, unitBall 2] := by
  have hh (L : ConvexBody (Ambient 1)) :
      Function.update ![K,unitBall 2] 0 L = ![L,unitBall 2] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hh] using mixedVolume_update_smul ![K,unitBall 2] 0 hs K

private theorem cap_scale_translate (K : ConvexBody (Ambient 1)) (x : Ambient 1)
    {s : ℝ} (hs : 0 ≤ s) :
    translate (s • K) (-(s • x)) = s • translate K (-x) := by
  apply CurvatureImageIterations.ext_of_supportOnSphere_eq
  intro u
  change CurvatureImageIterations.supportFn _ u.val = CurvatureImageIterations.supportFn _ u.val
  rw [CurvatureImageIterations.supportFn_translate, CurvatureImageIterations.supportFn_smul_body _ hs,
    CurvatureImageIterations.supportFn_smul_body _ hs, CurvatureImageIterations.supportFn_translate,
    ← smul_neg, real_inner_smul_left, mul_add]

/-- Geometric part of Theorem 10.4. The hypothesis on the mixed area is
the bound on the half mean width from Lemma 10.3. -/
theorem disk_stability (hK : (interior (K : Set (Ambient 1))).Nonempty)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 16)
    (hw : mixedVolume ![K, unitBall 2] ^ 2 ≤ π * vol K * (1 + ε)) :
    ∃ x ∈ interior (K : Set (Ambient 1)), ∃ R : ℝ, 0 < R ∧
      dist (√(π / vol K) • translate K (-x)) (R • unitBall 2) ≤ 32 * ε ^ (1 / 3 : ℝ) := by
  let s := √(π / vol K)
  have hv := vol_pos hK
  have hs : 0 < s := by unfold s; positivity
  have hsV : s ^ 2 * vol K = π := by
    unfold s
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']
  have hSV : vol (s • K) = π :=
    (CurvatureImageIterations.vol_smul_of_nonneg hs.le K).trans hsV
  have hi : interior ((s • K : ConvexBody (Ambient 1)) : Set (Ambient 1)) =
      s • interior (K : Set (Ambient 1)) := by
    rw [ConvexBody.coe_smul, interior_smul₀ hs.ne']
  have hS : (interior ((s • K : ConvexBody (Ambient 1)) : Set (Ambient 1))).Nonempty := by
    rw [hi]
    exact hK.image _
  have hW : mixedVolume ![s • K, unitBall 2]^2 ≤ π * π * (1 + ε) := by
    rw [cap_scale_mixed K hs.le,mul_pow]
    calc
      _ ≤ s^2 * (π * vol K * (1 + ε)) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = π * (s^2 * vol K) * (1 + ε) := by ring
      _ = _ := by rw [hsV]
  obtain ⟨y,hy,hd⟩ := normalized_disk_stability hS hSV he he' hW
  rw [hi] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [cap_scale_translate _ _ hs.le] at hd
  exact ⟨x,hx,_,(cap_radius he he' rfl).1,hd⟩

end GaussFlow
