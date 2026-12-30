module

public import GaussFlow.HolderInterior
public import GaussFlow.HolderInteriorSchauder

/-! The local Monge–Ampère regularity used in Fact 8.1. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal ContDiff Gradient
open Set Metric MeasureTheory TauCeti InnerProductSpace

namespace GaussFlow.Holder


variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- The Hölder estimate and Schauder induction with the same exponent at every order. -/
theorem regularity {α : ℝ≥0} (ha : 0 < α) (ha1 : α < 1)
    {Ω : Set Ed} (hΩ : IsOpen Ω) {u A : Ed → ℝ} {L r : ℝ} (hL : 0 < L)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hu_lip : ∀ x y : Ed, ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hA_pos : ∀ x ∈ Ω, 0 < A x)
    {k : ℕ} (hA : IsLocHolderContDiff α k A Ω)
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ (u x : EReal)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (A x * u x ^ r)) :
    IsLocHolderContDiff α (k + 2) u Ω ∧
    (∀ x ∈ Ω, ∀ v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫) ∧
    (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = A x * u x ^ r) := by
  let f : Ed → ℝ := fun x => A x * u x ^ r
  have hf_pos : ∀ x ∈ Ω, 0 < f x := fun x hx =>
    mul_pos (hA_pos x hx) (Real.rpow_pos_of_pos (hu_pos x hx) _)
  have hf : IsLocHolderContDiff α 0 f Ω :=
    isLocHolderContDiff_mul ha1.le hΩ (isLocHolderContDiff_of_le ha1.le (Nat.zero_le k) hΩ hA)
      (isLocHolderContDiff_rpow_pos ha1.le hΩ hu_pos 0 r
        (isLocHolderContDiff_of_contDiffOn_succ ha1.le hΩ hu_cd.contDiffOn))
  have hf_loc : ∀ x ∈ Ω, ∃ t > 0, closedBall x t ⊆ Ω ∧
      ∃ K : ℝ≥0, HolderOnWith K α f (closedBall x t) := by
    intro x hx
    obtain ⟨t, ht, hsub, K, hK⟩ := (isLocHolderContDiff_iff.mp hf).2 x hx
    exact ⟨t, ht, hsub, K, holderOnWith_iteratedFDeriv_zero_iff.mp hK⟩
  obtain ⟨hu2, hu_hol, hpd, hpde⟩ :=
    contDiffOn_two_holder_of_c11_mongeAmpere (Nat.succ_pos d)
      ha ha1 hΩ hL hu_conv hu_cd hu_lip hf_pos hf_loc hMA
  exact ⟨isLocHolderContDiff_of_mongeAmpere_rpow ha ha1 hΩ hu2 hu_hol hu_pos hpd hA hpde,
    hpd, hpde⟩

end GaussFlow.Holder
