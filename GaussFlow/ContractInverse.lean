module

public import GaussFlow.ContractJet
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Smooth convergence of inverses on the punctured space -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E} {f g : ℕ → E → E} {F G : E → E}

/-- A smooth map of the punctured space with smooth inverse. -/
structure Pair (F G : E → E) : Prop where
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ F x
  smooth' : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ G x
  ne : ∀ x, x ≠ 0 → G x ≠ 0
  right : ∀ x, x ≠ 0 → F (G x) = x
  left : ∀ x, x ≠ 0 → G (F x) = x

namespace Pair

theorem derivative (h : Pair F G) (hx : x ≠ 0) :
    (fderiv ℝ F (G x)).IsInvertible ∧
    fderiv ℝ G x = (fderiv ℝ F (G x)).inverse := by
  have h₁ := (h.smooth _ (h.ne _ hx)).differentiableAt (by simp)
  have h₂ := (h.smooth' _ hx).differentiableAt (by simp)
  have he : F ∘ G =ᶠ[𝓝 x] id := (eventually_ne_nhds hx).mono h.right
  have he' : G ∘ F =ᶠ[𝓝 (G x)] id := (eventually_ne_nhds (h.ne _ hx)).mono h.left
  have hh := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ h₁ h₂,fderiv_id] at hh
  have hh' := he'.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ G (F (G x)) by rwa [h.right _ hx]) h₁,
    h.right _ hx,fderiv_id] at hh'
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hh hh',(ContinuousLinearMap.inverse_eq hh hh').symm⟩

theorem inverse [CompleteSpace E] (hi : ∀ i, Pair (f i) (g i)) (h : Pair F G)
    (hu : ∀ i, u i ≠ 0) (hx : x ≠ 0)
    (ht : Tendsto (fun i => g i (u i)) atTop (𝓝 (G x)))
    (hf : ∀ m, Jet m (fun i => g i (u i)) (G x) f F) :
    ∀ m, Jet m u x g G := by
  intro m
  induction m with
  | zero => exact Jet.zero (fun i => (hi i).smooth' _ (hu i)) (h.smooth' _ hx) ht
  | succ m ih =>
    have H := (ih.comp (hf (m+1)).der).post (W:=ContinuousLinearMap.inverse)
      (fun i => ((hi i).derivative (hu i)).1.contDiffAt_map_inverse)
      (h.derivative hx).1.contDiffAt_map_inverse
    exact Jet.succ (fun i => (hi i).smooth' _ (hu i)) (h.smooth' _ hx) ht _ _ H
      (fun i => (eventually_ne_nhds (hu i)).mono fun _ hz => ((hi i).derivative hz).2)
      ((eventually_ne_nhds hx).mono fun _ hz => (h.derivative hz).2)

end Pair

variable {n : ℕ} {ι : Type*} {l : Filter ι} {v : ℕ → Ambient n} {y : Ambient n}
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {w : ι → Ambient n → A} {W : Ambient n → A}

theorem jets_of_convergence (hw : UnifiedFlow.Convergence l w W)
    (hs : ∀ i, ∀ z ∈ sphere (0 : Ambient n) 1, ContDiffAt ℝ ∞ (w i) z)
    (hS : ∀ z ∈ sphere (0 : Ambient n) 1, ContDiffAt ℝ ∞ W z)
    {t : ℕ → ι} (ht : Tendsto t atTop l) (hv : ∀ i, v i ∈ sphere (0 : Ambient n) 1)
    (hy : y ∈ sphere (0 : Ambient n) 1) (hvy : Tendsto v atTop (𝓝 y)) :
    ∀ m, Jet m v y (w ∘ t) W := by
  intro m
  refine ⟨fun i => hs _ _ (hv i),hS _ hy,fun k _ => ?_⟩
  exact ((hw k).seq_tendstoUniformlyOn t ht).tendsto_comp
    ((hS _ hy).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hvy,Eventually.of_forall hv⟩)

theorem convergence_of_jets [l.IsCountablyGenerated]
    (hw : ∀ (t : ℕ → ι), Tendsto t atTop l → ∀ (v : ℕ → Ambient n) (y : Ambient n),
      (∀ i, v i ∈ sphere (0 : Ambient n) 1) → y ∈ sphere (0 : Ambient n) 1 →
      Tendsto v atTop (𝓝 y) → ∀ m, Jet m v y (w ∘ t) W) :
    UnifiedFlow.Convergence l w W := by
  intro m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hf
  have h : ∃ᶠ t in l, ∃ z ∈ sphere (0 : Ambient n) 1,
      ε ≤ dist (iteratedFDeriv ℝ m W z) (iteratedFDeriv ℝ m (w t) z) := by
    simpa only [not_forall,not_lt,exists_prop] using (show ∃ᶠ t in l, ¬ ∀ z ∈ sphere (0 : Ambient n) 1,
      dist (iteratedFDeriv ℝ m W z) (iteratedFDeriv ℝ m (w t) z) < ε from
        not_eventually.mp hf)
  obtain ⟨t,ht,hs⟩ := exists_seq_forall_of_frequently h
  choose v hv he using hs
  obtain ⟨y,hy,k,mk,hk⟩ := (isCompact_sphere _ _).tendsto_subseq hv
  have H := hw (t ∘ k) (ht.comp mk.tendsto_atTop) (v ∘ k) y (fun i => hv (k i)) hy hk m
  have h' := (H.limit.continuousAt_iteratedFDeriv (by simp : (m:ℕ∞ω) ≤ ∞)).tendsto.comp hk
  have h₀ := (h'.dist (H.conv m le_rfl))
  rw [dist_self] at h₀
  obtain ⟨i,hi⟩ := (h₀.eventually (gt_mem_nhds hε)).exists
  exact (he (k i)).not_gt hi

end GaussFlow.Contract
