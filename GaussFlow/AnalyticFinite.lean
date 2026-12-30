/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GaussPaper.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import GaussPaper.Analysis.AnalyticOMinimality.PuiseuxTerms
import GaussPaper.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientInequality

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The finite-dimensional analytic gradient inequality

Taken from PaperLib.Analysis.PDE.IntervalNeumann.LojasiewiczSimon.
Only the finite-dimensional part of the proof is used. -/

public section

noncomputable section

open scoped Real InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PaperLib.PDE

/-! ### Section 1: Finite-Dimensional Real-Analytic Łojasiewicz Gradient Helper -/

private lemma isDefinable_openBox (D : Real.OMinimalStructure) {n : ℕ} (a b : Fin n → ℝ) :
    D.IsDefinable (Set.pi Set.univ fun i : Fin n ↦ Ioo (a i) (b i)) := by
  rw [show (Set.pi Set.univ fun i : Fin n ↦ Ioo (a i) (b i)) =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        ({x : Fin n → ℝ | a i < x i} ∩ {x : Fin n → ℝ | x i < b i}) by
    ext x; simp [Set.mem_pi, Set.mem_Ioo]]
  refine Finset.induction_on (Finset.univ : Finset (Fin n))
    (by simpa using Real.OMinimalStructure.IsDefinable.univ D n) fun i s _ ih ↦ ?_
  rw [Finset.set_biInter_insert]
  exact Real.OMinimalStructure.IsDefinable.inter (Real.OMinimalStructure.IsDefinable.inter
    (Real.OMinimalStructure.IsDefinable.const_lt_coord D (a i) i)
    (Real.OMinimalStructure.IsDefinable.coord_lt_const D i (b i))) ih

theorem analyticAt_exists_lojasiewicz_gradient_euc {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {a₀ : EuclideanSpace ℝ (Fin n)}
    (hV : AnalyticAt ℝ V a₀) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Ico (1 / 2 : ℝ) 1,
      ∀ a ∈ Metric.ball a₀ r, |V a - V a₀| ^ θ ≤ C * ‖gradient V a‖ := by
  let toEuc : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  let fromEuc : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  let Vc : (Fin n → ℝ) → ℝ := fun y ↦ V (toEuc y)
  have hVc_an : AnalyticAt ℝ Vc a₀.ofLp :=
    hV.comp_of_eq (toEuc.analyticAt a₀.ofLp) (by simp [toEuc])
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.1 hVc_an.eventually_analyticAt
  let lo : Fin n → ℝ := fun i ↦ a₀.ofLp i - ρ / 2
  let hi : Fin n → ℝ := fun i ↦ a₀.ofLp i + ρ / 2
  have hbox_sub : Real.compactBox lo hi ⊆ Metric.ball a₀.ofLp ρ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hρ_pos]; intro i
    have hyi : y i ∈ Icc (lo i) (hi i) := by simpa [Real.compactBox_def] using hy i (Set.mem_univ i)
    dsimp [lo, hi] at hyi
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyi.1, hyi.2]
  let D : Real.OMinimalStructure :=
    FirstOrder.Language.toOMinimalStructureOfRealExpansion Real.isOMinimal_anPower_bot
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    Real.OMinimalStructure.IsExpansion.mono
      (FirstOrder.Language.isExpansion_toOMinimalStructureOfRealExpansion
        Real.isOMinimal_anPower_bot) fun _ _ hf ↦ Real.mem_anPowerFamily_iff.2 (Or.inl hf)
  have hDefBox : D.IsDefinableFun (Real.compactBox lo hi) Vc :=
    Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd hExp
      (fun i ↦ by dsimp [lo, hi]; linarith) Metric.isOpen_ball hbox_sub (fun y hy ↦ hρ_sub hy)
  let openBox : Set (Fin n → ℝ) := Set.pi Set.univ fun i : Fin n ↦ Ioo (lo i) (hi i)
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' openBox
  have hUo : IsOpen U := by
    rw [show U = fromEuc ⁻¹' openBox by
      ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage fromEuc.continuous
  have ha₀U : a₀ ∈ U := ⟨a₀.ofLp, fun i _ ↦ by dsimp [lo, hi]; constructor <;> linarith, rfl⟩
  have hpreU : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U = openBox := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    rintro ⟨z, hz, hzy⟩
    have hyz : z = y := congrArg WithLp.ofLp hzy
    exact hyz ▸ hz
  have hDefOpen : D.IsDefinableFun
      ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U)
      (fun y ↦ V (WithLp.toLp 2 y)) :=
    hpreU ▸ hDefBox.mono (isDefinable_openBox D lo hi)
      fun y hy i _ ↦ Ioo_subset_Icc_self (hy i trivial)
  have hVd : ∀ x ∈ U, DifferentiableAt ℝ V x := by
    rintro x ⟨y, hy, rfl⟩
    have hcomp : DifferentiableAt ℝ (Vc ∘ fromEuc) (WithLp.toLp 2 y) :=
      ((hρ_sub (hbox_sub fun i _ ↦ Ioo_subset_Icc_self (hy i trivial))).differentiableAt).comp
        (WithLp.toLp 2 y) fromEuc.differentiableAt
    rwa [show Vc ∘ fromEuc = V by ext z; rfl] at hcomp
  obtain ⟨θ, hθ_Ico, -, hLoj⟩ :=
    EuclideanSpace.hasLocalLojasiewiczGradientAt_of_isDefinableFun
      Real.isPolynomiallyBounded_anPower_bot hUo hVd hDefOpen ha₀U
  rw [EuclideanSpace.hasLocalLojasiewiczGradientAt_iff] at hLoj
  obtain ⟨-, c, hc_pos, r, hr_pos, hbound⟩ := hLoj
  exact ⟨r, hr_pos, c, hc_pos, θ, hθ_Ico, fun a ha ↦ hbound a ha⟩


end PaperLib.PDE
