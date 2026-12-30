import GaussFlow.HarnackGeometry
import GaussFlow.HarnackVariation

/-!
# Differential inequality for the logarithmic speed

In a frame principal at u and time t, the determinant is the product
of the diagonal entries. For nearby times, it is at most that product.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


open ConvexBody Polar.Body Spherical.Space Real

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t : ℝ}
  (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
include hf

theorem log_identity (ht : t ∈ interior D) {u : Directions n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    variation (fun s => P.star s u) (fun s => P.w s u.val)
      (fun i s => entries e (P.b s) i i) t =
    log (∏ i, entries e (P.b t) i i) - log (P.density t u) := by
  have hp : 0 < P.star t u := (P.B t).dual.h_pos u
  have hd : 0 < P.density t u := (P.B t).dual.S_pos u
  have ha (i : Fin n) : 0 < entries e (P.b t) i i := diagonal_pos (P.B t).dual e i
  rw [variation, ← Real.log_neg_eq_log (P.w t u.val),Trace.speed_eq P u hf ht,log_inv,
    log_mul (pow_pos hp _).ne' hd.ne',log_pow,Nat.cast_succ,Real.log_prod (fun i _ => (ha i).ne')]
  ring

theorem differential (ht : t ∈ interior D) (u : Directions n) (hq : Q P t u < 0)
    (hm : ∀ v, Q P t u ≤ Q P t v) :
    ∃ V, HasDerivAt (fun s => Q P s u) V t ∧ (Q P t u)^2 ≤ alpha n * V := by
  obtain ⟨e,r,hr,he,hr'⟩ := (P.B t).dual.principal u
  let a (i : Fin n) (s : ℝ) := entries e (P.b s) i i
  let b (i : Fin n) (s : ℝ) := entries e (P.w s) i i
  let h (s : ℝ) := P.star s u
  let w (s : ℝ) := P.w s u.val
  let y (s : ℝ) := dt P.w s u.val
  have hv : IsLocalMin (variation h w a) t := by
    have hdet : (∏ i, entries e (P.b t) i i) = P.density t u := by
      change ∏ i, entries e (P.B t).dual.K.innerSupportFun i i = _
      rw [he]
      simp only [Matrix.diagonal_apply_eq]
      exact hr'
    filter_upwards [isOpen_interior.eventually_mem ht] with s hs
    change variation h w a t ≤ variation h w a s
    unfold h w a
    rw [log_identity P hf ht e, hdet, sub_self, log_identity P hf hs e]
    exact sub_nonneg.mpr (Real.log_le_log ((P.B s).dual.S_pos u)
      (diagonal_bound (P.B s).dual e))
  apply at_minimum (b := b) (y := y) hv hq
  · filter_upwards [isOpen_interior.eventually_mem ht] with s hs
    have H := P.smooth_b hs u
    exact ⟨(P.B s).dual.h_pos u,negative P hf hs u,
      has_dt (g:=P.b) (H.differentiableAt (by simp)),
      has_dt (g:=P.w) ((smooth_dt H).differentiableAt (by simp)),
      fun i => ⟨diagonal_pos (P.B s).dual e i,P.entries_time hs e i i⟩⟩
  · exact (has_dt (g := dt P.w)
      ((smooth_dt (smooth_dt (P.smooth_b ht u))).differentiableAt (by simp))).differentiableAt
  · exact fun i => ⟨_,entries_acceleration P ht e i,contact P hf ht hm e i⟩

end GaussFlow.Harnack

