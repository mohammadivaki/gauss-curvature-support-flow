module

public import UnifiedFlow.Convergence
public import UnifiedFlow.PolarBody
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Limits of spatial derivatives at varying points

For polarity in §8.2, we will apply the chain rule to a map and
its inverse. The argument below uses the bilinear differentiation
rule as in `UnifiedFlow.Convergence`, now at varying points.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {E A B C : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {u : ℕ → E} {x : E}
    {f : ℕ → E → A} {F : E → A} {g : ℕ → E → B} {G : E → B} {m : ℕ}

/-- Spatial derivatives through order m converge along u to the
corresponding derivatives at x. -/
structure Jet (m : ℕ) (u : ℕ → E) (x : E) (f : ℕ → E → A) (F : E → A) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (f i) (u i)
  limit : ContDiffAt ℝ ∞ F x
  conv : ∀ k : ℕ, k ≤ m → Tendsto (fun i => iteratedFDeriv ℝ k (f i) (u i)) atTop
    (𝓝 (iteratedFDeriv ℝ k F x))

namespace Jet

theorem fixed {H : E → A} (h : ∀ i, ContDiffAt ℝ ∞ H (u i))
    (hH : ContDiffAt ℝ ∞ H x) (hu : Tendsto u atTop (𝓝 x)) :
    Jet m u x (fun _ => H) H :=
  ⟨h,hH,fun k _ => (hH.continuousAt_iteratedFDeriv (by simp : (k : ℕ∞ω) ≤ ∞)).tendsto.comp hu⟩

theorem value (hf : Jet m u x f F) :
    Tendsto (fun i => f i (u i)) atTop (𝓝 (F x)) := by
  have H := (continuousMultilinearCurryFin0 ℝ E A).continuous.continuousAt.tendsto.comp
    (hf.conv 0 (Nat.zero_le _))
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply]
    using H

theorem der (hf : Jet (m+1) u x f F) :
    Jet m u x (fun i => fderiv ℝ (f i)) (fderiv ℝ F) := by
  refine ⟨fun i => (hf.smooth i).fderiv_right (by simp),hf.limit.fderiv_right (by simp),?_⟩
  intro k hk
  have H := (continuousMultilinearCurryRightEquiv' ℝ k E A).continuous.continuousAt.tendsto.comp
    (hf.conv (k+1) (by omega))
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_def,LinearIsometryEquiv.apply_symm_apply]
    using H

theorem lower (hf : Jet (m+1) u x f F) : Jet m u x f F :=
  ⟨hf.smooth,hf.limit,fun k hk => hf.conv k (by omega)⟩

theorem add (hf : Jet m u x f F) {h : ℕ → E → A} {H : E → A}
    (hh : Jet m u x h H) :
    Jet m u x (fun i z => f i z + h i z) (fun z => F z + H z) := by
  refine ⟨fun i => (hf.smooth i).add (hh.smooth i),hf.limit.add hh.limit,?_⟩
  intro k hk
  rw [fun_iteratedFDeriv_add_apply (hf.limit.of_le (by simp)) (hh.limit.of_le (by simp))]
  refine ((hf.conv k hk).add (hh.conv k hk)).congr' (Eventually.of_forall fun i => ?_)
  exact (fun_iteratedFDeriv_add_apply ((hf.smooth i).of_le (by simp))
    ((hh.smooth i).of_le (by simp))).symm

theorem zero (hf : ∀ i, ContDiffAt ℝ ∞ (f i) (u i)) (hF : ContDiffAt ℝ ∞ F x)
    (ht : Tendsto (fun i => f i (u i)) atTop (𝓝 (F x))) : Jet 0 u x f F := by
  refine ⟨hf,hF,?_⟩
  intro k hk
  obtain rfl : k = 0 := by omega
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
  exact (continuousMultilinearCurryFin0 ℝ E A).symm.continuous.continuousAt.tendsto.comp ht

theorem succ (hf : ∀ i, ContDiffAt ℝ ∞ (f i) (u i)) (hF : ContDiffAt ℝ ∞ F x)
    (ht : Tendsto (fun i => f i (u i)) atTop (𝓝 (F x)))
    (d : ℕ → E → E →L[ℝ] A) (D : E → E →L[ℝ] A)
    (hd : Jet m u x d D)
    (he : ∀ i, fderiv ℝ (f i) =ᶠ[𝓝 (u i)] d i)
    (hE : fderiv ℝ F =ᶠ[𝓝 x] D) :
    Jet (m+1) u x f F := by
  refine ⟨hf,hF,?_⟩
  rintro (_|k) hk
  · exact (zero hf hF ht).conv 0 le_rfl
  simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
  rw [(hE.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  refine ((continuousMultilinearCurryRightEquiv' ℝ k E A).symm.continuous.continuousAt.tendsto.comp
    (hd.conv k (by omega))).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg (continuousMultilinearCurryRightEquiv' ℝ k E A).symm
    ((he i).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds.symm

private theorem product {U : E → A} {W : E → B} (hU : ContDiffAt ℝ ∞ U x)
    (hW : ContDiffAt ℝ ∞ W x) (L : A →L[ℝ] B →L[ℝ] C) :
    fderiv ℝ (fun z => L (U z) (W z)) =ᶠ[𝓝 x]
      fun z => L.precompR E (U z) (fderiv ℝ W z) + L.precompL E (fderiv ℝ U z) (W z) := by
  filter_upwards [(hU.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
    (hW.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with z h₁ h₂
  exact (L.hasFDerivAt_of_bilinear (h₁.differentiableAt (by simp)).hasFDerivAt
    (h₂.differentiableAt (by simp)).hasFDerivAt).fderiv

theorem bilin (hf : Jet m u x f F) (hg : Jet m u x g G) (L : A →L[ℝ] B →L[ℝ] C) :
    Jet m u x (fun i z => L (f i z) (g i z)) (fun z => L (F z) (G z)) := by
  induction m generalizing A B C with
  | zero =>
    exact zero (fun i => (L.contDiff.contDiffAt.comp _ (hf.smooth i)).clm_apply (hg.smooth i))
      ((L.contDiff.contDiffAt.comp _ hf.limit).clm_apply hg.limit)
      (L.continuous₂.continuousAt.tendsto.comp (hf.value.prodMk_nhds hg.value))
  | succ m ih =>
    have H := (ih hf.lower hg.der (L.precompR E)).add (ih hf.der hg.lower (L.precompL E))
    exact succ (fun i => (L.contDiff.contDiffAt.comp _ (hf.smooth i)).clm_apply (hg.smooth i))
      ((L.contDiff.contDiffAt.comp _ hf.limit).clm_apply hg.limit)
      (L.continuous₂.continuousAt.tendsto.comp (hf.value.prodMk_nhds hg.value)) _ _ H
      (fun i => product (hf.smooth i) (hg.smooth i) L) (product hf.limit hg.limit L)

private theorem chain {U : E → A} {W : A → B} (hU : ContDiffAt ℝ ∞ U x)
    (hW : ContDiffAt ℝ ∞ W (U x)) :
    fderiv ℝ (W ∘ U) =ᶠ[𝓝 x] fun z => (fderiv ℝ W (U z)).comp (fderiv ℝ U z) := by
  filter_upwards [(hU.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
    hU.continuousAt.eventually ((hW.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp))]
    with z h₁ h₂
  exact fderiv_comp _ (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))

theorem comp {w : ℕ → A → B} {W : A → B} (hf : Jet m u x f F)
    (hw : Jet m (fun i => f i (u i)) (F x) w W) :
    Jet m u x (fun i => w i ∘ f i) (W ∘ F) := by
  induction m generalizing B with
  | zero => exact zero (fun i => (hw.smooth i).comp _ (hf.smooth i)) (hw.limit.comp _ hf.limit) hw.value
  | succ m ih =>
    have H := (ih hf.lower hw.der).bilin hf.der (ContinuousLinearMap.compL ℝ E A B)
    exact succ (fun i => (hw.smooth i).comp _ (hf.smooth i)) (hw.limit.comp _ hf.limit) hw.value
      _ _ H (fun i => chain (hf.smooth i) (hw.smooth i)) (chain hf.limit hw.limit)

theorem post (hf : Jet m u x f F) {W : A → B}
    (h : ∀ i, ContDiffAt ℝ ∞ W (f i (u i))) (hW : ContDiffAt ℝ ∞ W (F x)) :
    Jet m u x (fun i z => W (f i z)) (fun z => W (F z)) :=
  hf.comp (fixed h hW hf.value)

theorem congr (hf : Jet m u x f F) {h : ℕ → E → A} {H : E → A}
    (hs : ∀ i, f i =ᶠ[𝓝 (u i)] h i) (hS : F =ᶠ[𝓝 x] H) :
    Jet m u x h H := by
  refine ⟨fun i => (hf.smooth i).congr_of_eventuallyEq (hs i).symm,
    hf.limit.congr_of_eventuallyEq hS.symm,?_⟩
  intro k hk
  rw [← (hS.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  exact (hf.conv k hk).congr' (Eventually.of_forall fun i =>
    ((hs i).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds)

end Jet

end GaussFlow.Contract
