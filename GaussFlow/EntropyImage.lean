module
public import GaussFlow.EntropyContinuity

/-!
# The curvature image of a convex body

We keep the denominator of (3.2) throughout. The body need not have
normalized volume or normalized weighted moment.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}


open UnifiedFlow.Image (vol_pos)

theorem coefficient_pos (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    0 < coefficient p φ K :=
  div_pos (mul_pos (by positivity) (vol_pos hi)) (shifted_moment_pos hn hi hφ hφ₀ ha)

theorem density_cont (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    Continuous (density p φ K) :=
  (continuous_const.mul ((shifted_cont p φ K).rpow_const
    (fun u => Or.inl (shifted_pos hn hi hφ hφ₀ ha u).ne'))).div hφ (fun u => (hφ₀ u).ne')

theorem density_pos (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) (u : Sphere n) :
    0 < density p φ K u :=
  div_pos (mul_pos (coefficient_pos hn hi hφ hφ₀ ha)
    (Real.rpow_pos_of_pos (shifted_pos hn hi hφ hφ₀ ha u) _)) (hφ₀ u)

theorem eq_3_2 (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) (u : Sphere n) :
    density p φ K u = coefficient p φ K * (1 / (φ u * shifted p φ K u ^ (1-p))) := by
  rw [density,show 1-p = -(p-1) by ring,Real.rpow_neg (shifted_pos hn hi hφ hφ₀ ha u).le]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm]

theorem eq_3_1 (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hp : p ≠ 1) (u : Sphere n) :
    density p (fun _ => 1) K u =
      coefficient p (fun _ => 1) K / shifted p (fun _ => 1) K u ^ (1-p) := by
  rw [eq_3_2 hn hi continuous_const (fun _ => one_pos) (Admissible.of_one hp K),
    one_mul,← mul_div_assoc,mul_one]

theorem density_balance (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    (∫ u : Sphere n, density p φ K u • u.val ∂dω n) = 0 := by
  have he := (point_spec hn hi hφ hφ₀ ha).integral hφ hφ₀
  simp_rw [eq_3_2 hn hi hφ hφ₀ ha, ← smul_smul]
  rw [integral_smul]
  exact (congrArg (coefficient p φ K • ·) he).trans (smul_zero _)

theorem exists_image (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    ∃ J, IsImage p φ K J := by
  obtain ⟨J,hJ,harea,hcent⟩ := UnifiedFlow.Image.exists_body hn
    (density_cont hn hi hφ hφ₀ ha) (density_pos hn hi hφ hφ₀ ha)
    (density_balance hn hi hφ hφ₀ ha) (center K)
  exact ⟨J,hJ,hcent,harea⟩

theorem image_spec (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    IsImage p φ K (image p φ K) := by
  have h := exists_image hn hi hφ hφ₀ ha
  rw [image,dite_eq_left h]
  exact h.choose_spec

theorem IsImage.unique {L : ConvexBody (Ambient n)}
    (hJ : IsImage p φ K J) (hL : IsImage p φ K L) (hn : 0 < n) : J = L :=
  UnifiedFlow.Image.unique hn hJ.full hL.full (hJ.area.trans hL.area.symm)
    (hJ.cent.trans hL.cent.symm)

/-- The first identity of Remark 3.6. Translation does not change the mixed volume. -/
theorem IsImage.reversed (I : IsImage p φ K J)
    (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    mix J K = vol K := by
  let L : ConvexBody (Ambient n) := (-point p φ K) +ᵥ K
  let f : C(Sphere n,ℝ) := ⟨density p φ K,density_cont hn hi hφ hφ₀ ha⟩
  have hp (u : Sphere n) : 0 < f u := density_pos hn hi hφ hφ₀ ha u
  have hh (u : Sphere n) : L.innerSupportFun u.val = shifted p φ K u := by
    rw [shifted,gap_eq]
    rfl
  have ht : mix J L = mix J K := by
    simpa only [zero_vadd] using UnifiedFlow.Image.mix_translate 0 (-point p φ K) J K
  rw [← ht,UnifiedFlow.Image.mix_integral L hp I.area]
  have he (u : Sphere n) : L.innerSupportFun u.val * f u =
      coefficient p φ K * (shifted p φ K u ^ p / φ u) := by
    rw [hh]
    have h := shifted_pos hn hi hφ hφ₀ ha u
    change _ * (coefficient p φ K * shifted p φ K u ^ (p-1) / φ u) = _
    rw [Real.rpow_sub_one h.ne']
    field_simp
  simp_rw [he]
  rw [integral_const_mul,← moment,coefficient]
  have hm := shifted_moment_pos hn hi hφ hφ₀ ha
  field_simp

/-- Equations (3.3)–(3.4) and both equality statements in Remark 3.6. -/
theorem remark_3_6 (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K)
    (I : IsImage p φ K J) :
    mix J K = vol K ∧ vol J ≤ vol K ∧ vol J ≤ mix K J ∧
      (vol J = vol K ↔ J = K) ∧ (mix K J = vol J ↔ J = K) := by
  have he := I.reversed hn hi hφ hφ₀ ha
  have h := UnifiedFlow.Image.compare_mix hn I.full hi he
  have hu (hv : vol J = vol K) : J = K := by
    obtain ⟨x,hx⟩ := UnifiedFlow.Image.translate_of_eq hn I.full hi hv (he.trans hv.symm)
    have hc := I.cent
    rw [hx,UnifiedFlow.Image.center_translate I.full] at hc
    have hz : x = 0 := add_left_cancel (hc.symm.trans (add_zero _).symm)
    rw [hx,hz,zero_vadd]
  exact ⟨he,h.1,h.2,⟨hu,fun h => congrArg vol h⟩,
    ⟨fun hm => hu (UnifiedFlow.Image.equal_vol hn I.full hi he hm),fun h => by
      rw [h,UnifiedFlow.Image.mix_self]⟩⟩

theorem A_pos (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) : 0 < A p φ K := by
  have hm := shifted_moment_pos hn hi hφ hφ₀ ha
  have hv := vol_pos hi
  unfold A
  split <;> positivity

/-- Remark 3.10, the static comparison of the two functionals. -/
theorem remark_3_10 (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    A p φ K ≤ B p φ K := by
  have I := image_spec hn hi hφ hφ₀ ha
  have h := (remark_3_6 hn hi hφ hφ₀ ha I).2.1
  exact le_mul_of_one_le_right (A_pos hn hi hφ hφ₀ ha).le
    (one_le_pow₀ ((one_le_div (vol_pos I.full)).mpr h))

end GaussFlow.Entropy
