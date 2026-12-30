-- Adapted from CurvatureImageIterations/PDE/CaffarelliSmoothness.lean in UnifiedFlow.
-- We retain the difference quotient and linear Schauder estimates at a finite order.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Holder.Jet.Bounds
public import ExtraPaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SchauderBootstrap
import all CurvatureImageIterations.PDE.CaffarelliSmoothness

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace NNReal ContDiff Gradient
open Set TauCeti

open CurvatureImageIterations

namespace GaussFlow.Holder

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- Local `C^{k,α}` regularity is preserved by real powers `u ↦ u ^ r` whenever `u > 0` on `Ω`. -/
lemma isLocHolderContDiff_rpow_pos {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Set Ed} (hΩ : IsOpen Ω) {u : Ed → ℝ} (hu_pos : ∀ x ∈ Ω, 0 < u x) :
    ∀ (k : ℕ) (r : ℝ), IsLocHolderContDiff α k u Ω →
      IsLocHolderContDiff α k (fun x => (u x) ^ r) Ω := by
  exact CurvatureImageIterations.isLocHolderContDiff_rpow_pos hα1 hΩ hu_pos

/-- The power-type equation with positive support and locally `C^{k,α}` coefficient
gives locally `C^{k+2,α}` regularity. -/
theorem isLocHolderContDiff_of_mongeAmpere_rpow
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set Ed} (hΩ : IsOpen Ω)
    {u A : Ed → ℝ} {r : ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hu_hol : ∀ x ∈ Ω, ∃ ρ > 0, Metric.closedBall x ρ ⊆ Ω ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (Metric.closedBall x ρ))
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hpd : ∀ x ∈ Ω, ∀ v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫)
    {l : ℕ} (hA : IsLocHolderContDiff α l A Ω)
    (hpde : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = A x * (u x) ^ r) :
    IsLocHolderContDiff α (l + 2) u Ω := by
  let G : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x => A x * (u x) ^ r
  have hG_of_u : ∀ k : ℕ, k + 1 ≤ l → IsLocHolderContDiff α (k + 2) u Ω →
      IsLocHolderContDiff α (k + 1) G Ω := fun k hkl huk =>
    isLocHolderContDiff_mul hα1.le hΩ
      (isLocHolderContDiff_of_le hα1.le hkl hΩ hA)
      (isLocHolderContDiff_rpow_pos hα1.le hΩ hu_pos (k + 1) r
        (isLocHolderContDiff_of_le hα1.le (Nat.le_succ (k + 1)) hΩ huk))
  have hall : ∀ k : ℕ, k ≤ l → IsLocHolderContDiff α (k + 2) u Ω := by
    intro k
    induction k with
    | zero => exact fun _ => isLocHolderContDiff_iff.mpr ⟨hu, hu_hol⟩
    | succ k ih =>
      intro hkl
      have hk := ih ((Nat.le_succ k).trans hkl)
      have hG := hG_of_u k hkl hk
      cases k with
      | zero => exact mongeAmpere_boost_two_to_three hα hα1 hΩ hk hG hpd hpde
      | succ k => exact mongeAmpere_boost_succ hα hα1 hΩ hk hG hpd hpde
  exact hall l le_rfl

end GaussFlow.Holder
