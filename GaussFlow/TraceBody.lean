module

public import GaussFlow.TraceRow
public import UnifiedFlow.Lemma7

/-! # The trace of the polar radius tensor in a moving and a fixed frame -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open UnifiedFlow GuanMa GuanMa.Parallel Pinching Continuation
variable {n : ℕ} (A : Polar.Body n) (u : Directions n)

theorem hasModel :
    ∃ B : Body n, B.Strict ∧ B.s = A.K.innerSupportFun ∧
      ∀ v, sigma n (B.radii v) = A.S v := by
  choose r hr he using A.density
  let B : Body n := {
    s := A.K.innerSupportFun
    smooth := A.support_smooth
    positive := A.h_pos
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => ((hr u).reorder (Tuple.sort (r u))).2 }
  refine ⟨B,fun u _ => (hr u).1 _,rfl,fun v => ?_⟩
  change sigma n (fun i => r v ((Tuple.sort (r v)) i)) = A.S v
  rw [← he v,sigma,sigma,pk_perm n (r v) (Tuple.sort (r v))]

def model := Classical.choose (hasModel A)

theorem strict : (model A).Strict := (Classical.choose_spec (hasModel A)).1

theorem support : (model A).s = A.K.innerSupportFun :=
  (Classical.choose_spec (hasModel A)).2.1

theorem density (v : Directions n) : sigma n ((model A).radii v) = A.S v :=
  (Classical.choose_spec (hasModel A)).2.2 v

theorem prod (v : Directions n) : (∏ i, (model A).radii v i) = A.S v := by
  simpa [sigma,pk_top] using density A v

theorem hom : Hom (model A).s := by
  rw [support]
  exact ⟨fun _ ha x => A.K.innerSupportFun_smul_of_nonneg x ha,
    fun x hx => ((ConvexBody.isSmoothStrictlyConvex_def _).mp A.smooth).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx)⟩

def sumR := total ((model A).radii u)

theorem positive (hn : 0 < n) : 0 < sumR A u := by
  let _ := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ => strict A u i) Finset.univ_nonempty

theorem entries (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    (∑ i, Polar.Body.entries e A.K.innerSupportFun i i) = sumR A u := by
  let f := basis (model A) u
  have he : (Polar.Body.entries e A.K.innerSupportFun).trace =
      (Polar.Body.entries f A.K.innerSupportFun).trace := by
    rw [Polar.Body.entries_eq e (A.support_smooth _),Polar.Body.entries_eq f (A.support_smooth _),
      ← LinearMap.trace_eq_matrix_trace,← LinearMap.trace_eq_matrix_trace]
  change (Polar.Body.entries e A.K.innerSupportFun).trace = _
  rw [he,← support A]
  apply Finset.sum_congr rfl
  intro i _
  change dd (model A).s u.val (direction (model A) u i) (direction (model A) u i) = _
  simpa [H,diag] using H_initial (model A) u i i (hom A)

end GaussFlow.Trace
