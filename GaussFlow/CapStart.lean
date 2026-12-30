module

public import GaussFlow.CapMonotone
public import UnifiedFlow.ImageFirstOrder
public import UnifiedFlow.WeakMeasureSoliton

/-! # Smooth initial bodies in the proof of Theorem 10.2 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow
open LabelFlow Continuation

namespace GaussFlow.Entropy

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p : ℝ} {K : ConvexBody (Ambient n)}

/-- Gauss parametrization of the given initial body. -/
theorem initial_surface (hS : K.IsSmoothStrictlyConvex)
    (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    ∃ Z : Surface n, InitialHypersurface Z ∧ Embedding.support Z = WeakRescale.sh K := by
  have hs : Newton.Smooth K.innerSupportFun := fun u =>
    hS.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (show u.val ≠ 0 from norm_ne_zero_iff.mp (by simp)))
  have hh (u : Sphere n) : 0 < K.innerSupportFun u.val :=
    (K.innerSupportFun_pos_iff hi).mpr (norm_ne_zero_iff.mp (by simp))
  choose r hr _ using WeakMeasure.density hS
  let G : WeakLimit.Support (Ambient n) n :=
    { s := K.innerSupportFun
      smooth := hs
      positive := hh
      radii := fun u => r u ∘ Tuple.sort (r u)
      ordered := fun u => Tuple.monotone_sort _
      principal := fun u => ((hr u).reorder (Tuple.sort _)).2 }
  have hG : G.Strict := fun u _ => (hr u).1 _
  have he : Embedding.support G.embedding = WeakRescale.sh K := by
    ext u
    rw [G.embedding_support hG]
    rfl
  have hid : Labels (id : Ambient n → Ambient n) id := by
    refine ⟨fun _ => rfl,Function.bijective_id,fun _ => contDiffAt_id,fun y => ?_⟩
    rw [fderiv_id]
    exact Function.injective_id.injOn
  have hm : Immersed G.embedding := hid.immersion (z := 0) hG (fun _ => (zero_add _).symm)
  have ho := G.embedding_outward hG
  refine ⟨G.embedding,StrictInitial.initialHypersurface
    ⟨G.embedding_injective hG,hm,fun y => ⟨_,ho.supporting y⟩,?_⟩,he⟩
  intro u
  rw [he]
  exact ⟨r u,hr u⟩

/-- Apply the flow in §8.1 to a smooth body whose entropy point is 0.
The initial dilation leaves B unchanged. -/
theorem smooth_to_fixed (hn : 0 < n) (hp : -(n:ℝ)-1 < p) (hp1 : p ≠ 1)
    (hS : K.IsSmoothStrictlyConvex) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hc : point p (fun _ => 1) K = 0) :
    ∃ J : ConvexBody (Ambient n), Image.IsImage p (fun _ => 1) J J ∧ Real.log (B p (fun _ => 1) K) / (1-p) ≤
      Real.log (B p (fun _ => 1) J) / (1-p) := by
  have H := one_point hn hp1 hi
  rw [hc] at H
  obtain ⟨Z,hZ,hz⟩ := initial_surface hS H.1
  have h₀ (u : Sphere n) : 0 < Embedding.support Z u := by
    rw [hz]
    exact (K.innerSupportFun_pos_iff H.1).mpr (norm_ne_zero_iff.mp (by simp))
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hcent : Centered p (fun _ => 1) (Embedding.support Z) := by
    have hc' := H.2
    rw [gap_zero] at hc'
    rw [hz]
    exact hc'
  have had : UnifiedFlow.Admissible p (fun _ => 1) (Embedding.support Z) :=
    Or.inr ⟨hcent,Or.inr ⟨fun _ => rfl,hp1⟩⟩
  obtain ⟨s,z,F⟩ := UnifiedFlow.start hn hp hφ (fun _ => one_pos) hZ h₀ had
  obtain ⟨a,b,ha,hh⟩ := F.bounds
  have hcenter := Image.initial_centered F hφ (fun _ => one_pos) had
  let r := factor p (fun _ => 1) (restrictSphere s)
  let _ : Nonempty (Sphere n) := directions_nonempty n
  have hr : 0 < r := RadiiFlow.Entropy.scale_pos (dω n) continuous_const
    (fun _ => one_pos) F.smooth.cont F.positive p
  have hsupport (u : Sphere n) : (r • K).innerSupportFun u.val = supp z 0 u := by
    rw [ConvexBody.innerSupportFun_smul hr.le,F.initial]
    change r * WeakRescale.sh K u = r * restrictSphere s u
    rw [F.support,hz]
  have hlog := (unit_initial (y := z 0) hφ (fun _ => one_pos) F.smooth F.positive F.initial).2
  obtain ⟨J,I,h⟩ := B_fixed hn hp1 F.started.evolution hcenter ha hh hlog hsupport
  rw [B_smul hn hp1 hi hr] at h
  exact ⟨J,I,h⟩

end GaussFlow.Entropy
