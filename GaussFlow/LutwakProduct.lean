import GaussFlow.CriticalLimit
import GaussFlow.CapMonotone

/-!
# The volume product at the critical exponent

The sphere has dimension n and the bodies have dimension n+1.
At p = −(n+1), the moment in Definition 3.8 is (n+1) times the volume
of the polar about the Santaló point.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open UnifiedFlow
open UnifiedFlow.Image (vol vol_pos)
open CurvatureImageIterations (translate polarBody hasOriginInInterior_translate_neg)

namespace GaussFlow.Entropy

open GaussFlow.Critical (index one index_neg index_ne)

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K J : ConvexBody (Ambient n)}

theorem critical_power (n : ℕ) : -((n : ℝ) + 1) / index n = (1:ℝ) := by
  apply (div_eq_one_iff_eq (index_neg n).ne).mpr
  rw [index,Nat.cast_succ]

theorem critical_moment (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    RadiiFlow.Entropy.moment (dω n) (one n) (index n) (shifted (index n) (one n) K) =
      ((n:ℝ)+1) * vol (polarBody (translate K (-(point (index n) (one n) K)))
        (hasOriginInInterior_translate_neg (one_point hn (index_ne n) hi).1)) := by
  let x := point (index n) (one n) K
  let L := translate K (-x)
  have hL : CurvatureImageIterations.HasOriginInInterior L :=
    hasOriginInInterior_translate_neg (one_point hn (index_ne n) hi).1
  have he : shifted (index n) (one n) K = CurvatureImageIterations.supportOnSphere L := by
    rw [shifted,Center.gap_eq]
    unfold L
    rw [CurvatureImageIterations.translate_eq_vadd]
    rfl
  change _ = _ * CurvatureImageIterations.vol (polarBody L hL)
  rw [CurvatureImageIterations.vol_polarBody (Nat.succ_pos n) hL,← Nat.cast_succ,
    ← mul_assoc, mul_one_div_cancel (by positivity), one_mul,he]
  simp only [RadiiFlow.Entropy.moment,one,div_one]
  rfl

theorem critical_A (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    A (index n) (one n) K = ((n:ℝ)+1) * (vol K *
      vol (polarBody (translate K (-(point (index n) (one n) K)))
        (hasOriginInInterior_translate_neg (one_point hn (index_ne n) hi).1))) := by
  rw [A,ite_eq_right (index_neg n).ne,critical_power,Real.rpow_one,critical_moment hn hi]
  ring

/-- At the normalized limit of §8.2 the body is an ellipsoid of
volume ω and its curvature image is the body itself. -/
theorem critical_B_fixed (hn : 0 < n) (I : Image.IsImage (index n) (one n) J J) :
    B (index n) (one n) J = ((n:ℝ)+1) * (omega n)^2 := by
  have hV : vol J = omega n := Critical.ellipsoid_vol hn I
  change B (index n) (fun _ => 1) J = _
  rw [B_unit_moment hn (index_ne n) I (fun h => ((index_neg n).ne h).elim),
    Image.B,Image.A,div_self (vol_pos I.full).ne',one_pow,mul_one,
    critical_power,Real.rpow_one,one_mass,hV]
  ring

/-- Lemma 5.3 compares the initial body with the ellipsoid obtained
in the proof of Theorem 1.1. -/
theorem critical_B_flow (hn : 0 < n)
    {C L : ℝ → ConvexBody (Ambient n)} {z : ℝ → Spherical.Space n}
    (P : Image.Family hn (index n) (one n) z C L) :
    B (index n) (one n) (C 0) ≤ ((n:ℝ)+1) * (omega n)^2 := by
  obtain ⟨J,s,_,hs,ht,_,_,hC,hL,I⟩ := Critical.first_fixed P
  obtain ⟨Q,H,h⟩ := B_fixed_of_first_fixed hn (index_ne n) (index_neg n).ne P
    (fun h => ((index_neg n).ne h).elim) (K := C 0) (P.support 0 le_rfl)
    ⟨J,s,hs,ht,hC,hL,I⟩
  have hp := sub_pos.mpr ((index_neg n).trans zero_lt_one)
  have h₀ := one_B_pos hn (index_ne n) (K := C 0) ⟨0,(P.image _ le_rfl).inside⟩
  have hQ := one_B_pos hn (index_ne n) H.full
  have h' := (Real.log_le_log_iff h₀ hQ).mp ((div_le_div_iff_of_pos_right hp).mp h)
  exact h'.trans_eq (critical_B_fixed hn H)


theorem lutwak_of_B (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hB : B (index n) (one n) K ≤ ((n:ℝ)+1) * (omega n)^2) :
    vol K * vol (polarBody (translate K (-(point (index n) (one n) K)))
      (hasOriginInInterior_translate_neg (one_point hn (index_ne n) hi).1)) ≤
        (vol (image (index n) (one n) K) / vol K)^n * (omega n)^2 ∧
    (vol (image (index n) (one n) K) / vol K)^n * (omega n)^2 ≤ (omega n)^2 := by
  let J := image (index n) (one n) K
  have I : IsImage (index n) (one n) K J := one_image hn (index_ne n) hi
  have hK := vol_pos hi
  have hJ := vol_pos I.full
  have hv : vol J ≤ vol K := (remark_3_6 hn hi (Critical.one_cont n) (Critical.one_pos n)
    (Admissible.of_one (index_ne n) K) I).2.1
  constructor
  · rw [B,critical_A hn hi,mul_assoc] at hB
    have h := le_of_mul_le_mul_left hB (show 0 < (n:ℝ)+1 by positivity)
    rw [← le_div_iff₀ (pow_pos (div_pos hK hJ) n)] at h
    rw [div_eq_mul_inv ((omega n)^2),← inv_pow,inv_div,mul_comm ((omega n)^2)] at h
    exact h
  · exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (div_pos hJ hK).le ((div_le_one hK).mpr hv))

end GaussFlow.Entropy
