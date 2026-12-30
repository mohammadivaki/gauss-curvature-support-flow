module

public import GaussFlow.TraceConcavity
import TauCeti.Analysis.Calculus.DerivativeTest

/-! # The elliptic term at a spatial maximum on the polar body -/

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

open GuanMa GuanMa.Parallel Pinching Continuation
variable {n : ℕ} (B : Body n) (u : Directions n) (i : Fin n)

def total (r : Fin n → ℝ) := ∑ a, r a

theorem principal_trace {r : Fin n → ℝ} {M : Newton.Mat n} (hm : PrincipalMatrix r M) :
    (∑ a, M a a) = total r := by
  obtain ⟨R,U,hU,hM⟩ := hm
  let A := Matrix.of M
  change A.trace = _
  rw [show A = A * R * U by rw [mul_assoc,hU,Matrix.mul_one], show A * R = _ from hM,
    Matrix.trace_mul_cycle,mul_eq_one_comm.mp hU,Matrix.one_mul,Matrix.trace_diagonal]
  rfl

theorem elliptic (h : Hom B.s) (hs : B.Strict)
    (hm : ∀ v, total (B.radii v) ≤ total (B.radii u)) :
    ∑ i, J B u i ≤ 0 := by
  let f (x : Ambient n) := ∑ a, shape B u x a a
  have hc : ContDiffAt ℝ ∞ (fun x a => shape B u x a a) u.val :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mp (contDiffAt_pi.mp (shape_c B u) a) a
  have hd : ContDiffAt ℝ ∞ f u.val := by
    simpa only [Function.comp_def, sumAll_apply] using (sumAll n).contDiff.contDiffAt.comp _ hc
  unfold J
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro a _
  let _ : Nonempty (Fin n) := ⟨a⟩
  have hf : IsLocalMax f u.val := by
    filter_upwards [regular_near u] with y hy
    change (∑ i, shape B u y i i) ≤ ∑ i, shape B u u.val i i
    rw [principal_trace (EvolutionTensor.principal B u hy.1 h hy.2), shape_initial B u h]
    simpa [total,diag] using hm ⟨_,unit_mem hy.1⟩
  have hn := TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax (nearby hd) hf
    (direction B u a)
  change dd (fun x => ∑ i, shape B u x i i) _ _ _ ≤ 0 at hn
  rw [dd_sum _ _ hc] at hn
  simp only [dd_entry _ _ (shape_c B u)] at hn
  rw [← Finset.sum_div]
  exact div_nonpos_of_nonpos_of_nonneg hn (hs u a).le

end GaussFlow.Trace
