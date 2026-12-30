import GaussFlow.TraceTime
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# The time derivatives of the polar support

The commutation of derivatives and the extension along rays adapt
UnifiedFlow/Lemma7Matrix.lean and UnifiedFlow/Lemma7Contact.lean,
commit 296a144d1abbf5ed486b035048927ce6ebc23e71.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


open ConvexBody Polar.Body Spherical.Space

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t : ℝ}

def speed (t : ℝ) (u : Directions n) := (P.star t u ^ (n + 1) * P.density t u)⁻¹

theorem speed_pos (t : ℝ) (u : Directions n) : 0 < speed P t u :=
  inv_pos.mpr (mul_pos (pow_pos ((P.B t).dual.h_pos u) _) ((P.B t).dual.S_pos u))

def Q (t : ℝ) (u : Directions n) := dt P.w t u.val / P.w t u.val

theorem diagonal_bound (A : Polar.Body n) {u : Directions n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    A.S u ≤ ∏ i, entries e A.K.innerSupportFun i i := by
  rw [← A.entries_det e]
  apply Matrix.PosSemidef.det_le_prod_diag
  rw [entries_eq e (A.support_smooth u),LinearMap.posSemidef_toMatrix_iff]
  have hc := A.smooth.isC2Plus
  refine ⟨tangentialHessian_isSymmetric (isC2Plus_iff.mp hc).1
    (norm_ne_zero_iff.mp (by simp)),fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  exact (hc.tangentialHessian_pos u hv).le

theorem diagonal_pos (A : Polar.Body n) {u : Directions n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (i : Fin n) :
    0 < entries e A.K.innerSupportFun i i := by
  rw [entries_eq e (A.support_smooth u),LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis,real_inner_comm]
  exact A.smooth.isC2Plus.tangentialHessian_pos u (e.orthonormal.ne_zero i)

theorem entries_acceleration (ht : t ∈ interior D) {u : Directions n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (i : Fin n) :
    HasDerivAt (fun s => entries e (P.w s) i i) (entries e (dt P.w t) i i) t := by
  have hc : ContDiffAt ℝ ∞ P.w.uncurry (t,u.val) := smooth_dt (P.smooth_b ht u)
  have hd := has_dt (g := dx (dx P.w))
    ((smooth_dx (smooth_dx hc)).differentiableAt (by simp))
  rw [dt_dx_dx hc] at hd
  simpa only [entries,Matrix.of_apply,map_zero,add_zero] using!
    ((hd.clm_apply (hasDerivAt_const _ (e i).val)).clm_apply (hasDerivAt_const _ (e i).val))

theorem acceleration_homogeneous (ht : t ∈ interior D) (u : Directions n) {a : ℝ}
    (ha : 0 < a) : dt P.w t (a • u.val) = a * dt P.w t u.val := by
  have hd := has_dt (g := P.w) ((smooth_dt (P.smooth_b ht u)).differentiableAt (by simp))
  have hs : ContDiffAt ℝ ∞ P.b.uncurry (t,a • u.val) := by
    let T := fun q : ℝ × Ambient n => (q.1,a⁻¹ • q.2)
    have hT : ContDiffAt ℝ ∞ T (t,a • u.val) := by unfold T; fun_prop
    have he : (t,u.val) = T (t,a • u.val) := Prod.ext rfl (inv_smul_smul₀ ha.ne' _).symm
    have hi := P.smooth_b ht u
    rw [he] at hi
    have H : P.b.uncurry = fun q => a * P.b.uncurry (T q) := by
      funext q
      change _ = a * (P.B q.1).dual.K.innerSupportFun (a⁻¹ • q.2)
      rw [innerSupportFun_smul_of_nonneg _ _ (inv_pos.mpr ha).le,← mul_assoc,mul_inv_cancel₀ ha.ne',
        one_mul]
      rfl
    rw [H]
    exact contDiffAt_const.mul (hi.comp _ hT)
  have hd' := has_dt (g := P.w) ((smooth_dt hs).differentiableAt (by simp))
  exact hd'.unique ((hd.const_mul a).congr_of_eventuallyEq
    ((isOpen_interior.eventually_mem ht).mono fun _ hs => P.w_homogeneous hs u ha))

variable (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
include hf

theorem negative (ht : t ∈ interior D) (u : Directions n) : P.w t u.val < 0 := by
  rw [← neg_pos,Trace.speed_eq P u hf ht]
  exact speed_pos P t u

theorem continuous_Q (ht : t ∈ interior D) (u : Directions n) :
    ContinuousAt (Function.uncurry (Q P)) (t,u) := by
  have hw : ContDiffAt ℝ ∞ P.w.uncurry (t,u.val) := smooth_dt (P.smooth_b ht u)
  have hc : ContinuousAt (fun q : ℝ × Directions n => (q.1,q.2.val)) (t,u) := by fun_prop
  have H : ContinuousAt (fun q : ℝ × Ambient n => P.w q.1 q.2) (t,u.val) := hw.continuousAt
  have G : ContinuousAt (fun q : ℝ × Ambient n => dt P.w q.1 q.2) (t,u.val) :=
    (smooth_dt hw).continuousAt
  let ι := fun q : ℝ × Directions n => (q.1,q.2.val)
  have hy : ContinuousAt (fun q : ℝ × Directions n => dt P.w q.1 q.2.val) (t,u) :=
    (show ContinuousAt (dt P.w).uncurry (ι (t,u)) from G).comp (f := ι) (g := (dt P.w).uncurry) hc
  have hv : ContinuousAt (fun q : ℝ × Directions n => P.w q.1 q.2.val) (t,u) :=
    (show ContinuousAt P.w.uncurry (ι (t,u)) from H).comp (f := ι) (g := P.w.uncurry) hc
  exact hy.div hv (negative P hf ht u).ne

/-- At the minimum of Q we have ∂ₜ²h ≤ Q ∂ₜh at every
direction, with equality at the minimizing direction. -/
theorem contact (ht : t ∈ interior D) {u : Directions n}
    (hm : ∀ v, Q P t u ≤ Q P t v)
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (i : Fin n) :
    entries e (dt P.w t) i i ≤ Q P t u * entries e (P.w t) i i := by
  let a := Q P t u
  let g := dt P.w t
  have hg : ContDiffAt ℝ ∞ g u.val :=
    (smooth_dt (smooth_dt (P.smooth_b ht u))).comp (f := fun x => (t,x)) u.val
      (contDiffAt_const.prodMk contDiffAt_id)
  have he : a * P.w t u.val = g u.val := div_mul_cancel₀ _ (negative P hf ht u).ne
  have hmin : IsLocalMin (-g + a • (P.w t - (0:ℝ) • fun x => ‖x‖)) u.val := by
    have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hn] with x hx
    change -g u.val + a * (P.w t u.val - (0:ℝ) * ‖u.val‖) ≤
      -g x + a * (P.w t x - (0:ℝ) * ‖x‖)
    have hp := norm_pos_iff.mpr (show x ≠ 0 from hx)
    let v : Directions n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hp.ne']⟩
    have hv : ‖x‖ • v.val = x := smul_inv_smul₀ hp.ne' _
    have hw : P.w t x = ‖x‖ * P.w t v :=
      (congrArg (P.w t) hv.symm).trans (P.w_homogeneous ht v hp)
    have hy : g x = ‖x‖ * g v.val :=
      (congrArg g hv.symm).trans (acceleration_homogeneous P ht v hp)
    have hq : g v.val ≤ a * P.w t v.val :=
      (le_div_iff_of_neg (negative P hf ht v)).mp (hm v)
    rw [zero_mul,zero_mul,sub_zero,sub_zero,he,hw,hy]
    linarith only [mul_le_mul_of_nonneg_left hq hp.le]
  have h := (Polar.Body.at_minimum hg.neg (P.smooth_w ht u) hmin).2 e i
  have hg' : entries e (fun x => -g x) i i = -entries e g i i := by
    change fderiv ℝ (fderiv ℝ (-g)) u.val (e i).val (e i).val = _
    rw [show fderiv ℝ (-g) = -fderiv ℝ g from funext (fun x => fderiv_neg), fderiv_neg]
    rfl
  rw [hg',sub_zero,neg_mul] at h
  exact neg_le_neg_iff.mp h

end GaussFlow.Harnack
