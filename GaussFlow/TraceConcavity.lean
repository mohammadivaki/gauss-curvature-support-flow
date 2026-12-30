module

public import GaussFlow.TraceProduct
public import UnifiedFlow.GRWSpeed

/-!
# The determinant term in Lemma 4.5

We use the first and second differentials of the determinant in a
principal frame. Equation (4.1) is the Cauchy--Schwarz inequality
for its diagonal terms.
-/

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

open UnifiedFlow GuanMa GuanMa.Parallel Pinching
variable {n : ℕ} (B : Body n) (u : Directions n) (i : Fin n)

def invSum (r : Fin n → ℝ) := ∑ a, (r a)⁻¹

def J := ∑ a, dd (shape B u) u.val (direction B u a) (direction B u a) i i / B.radii u a

theorem concave (hs : B.Strict) :
    GRW.grad B u i ^ 2 ≤ n * GRW.sq B u i := by
  let M := GRW.M B u i
  let r := B.radii u
  have he : GRW.grad B u i = ∑ a, M a a / r a := top_first (hs u) (Newton.diagonal M)
  rw [he]
  refine le_trans (b := n * ∑ a, (M a a / r a)^2) ?_ ?_
  · simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1:ℝ)) (fun a => M a a / r a)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  have hr : ∀ a, 0 < r a := hs u
  rw [div_pow,pow_two (r a),← div_div]
  exact div_le_div_of_nonneg_right (Finset.single_le_sum (f:=fun b => (M a b)^2 / r b)
    (fun b _ => div_nonneg (sq_nonneg _) (hr b).le) (Finset.mem_univ a)) (hr a).le

theorem determinant (h : Hom B.s) (hs : B.Strict) :
    L (σ B u n) u.val (direction B u i) =
      J B u i + (n:ℝ) - B.radii u i * invSum (B.radii u) - GRW.sq B u i := by
  have hp : 0 < σ B u n u.val := by
    rw [σ_initial B u n h,sigma]
    simpa using pk_pos (le_refl n) (hs u)
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [L,dd_σ B u k i i h,skew_zero,GRW.quadratic_eq B u i h hs,
      GRW.d_sigma B u i h hs,lap,GRW.linear_eq B u h hs,GRW.linear_eq B u h hs,
      top_first (hs u),top_first (hs u)]
    simp only [δ,ite_true,R,diag,Pi.one_apply,one_div,Nat.cast_succ,J,invSum]
    field_simp
    ring

/-- Inequality (4.1) with the gradient term retained. -/
theorem eq_4_1 (h : Hom B.s) (hs : B.Strict) :
    L (σ B u n) u.val (direction B u i) ≤
      J B u i + (n:ℝ) - B.radii u i * invSum (B.radii u) - GRW.grad B u i ^ 2 / n := by
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  rw [determinant B u i h hs]
  apply sub_le_sub_left
  rw [div_le_iff₀ hn,mul_comm]
  exact concave B u i hs

end GaussFlow.Trace
