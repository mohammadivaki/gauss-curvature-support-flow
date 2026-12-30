module

public import GaussFlow.ShootingData

/-! # The initial value equation and the angular residual

The defect in the integral equation for the velocity is the primitive
of the residual in the differential equation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
open PaperLib.ContinuousMap (nemytskii nemytskii_apply)

namespace GaussFlow.Shooting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

theorem datum_bound (p c : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t, 0 < g t)
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hv₀ : ∀ t, 0 < v t) :
    let x := datum v hv
    ‖x.2 - J (coeff c g hg hg₀ * nemytskii (fun s : ℝ => s^(p-1)) (H x) - H x) -
      K (x.2 left)‖ ≤ residual p c g v := by
  intro x
  let f := coeff c g hg hg₀ * nemytskii (fun s : ℝ => s^(p-1)) (H x) - H x
  let R (t : ℝ) := deriv (deriv v) t + v t - c * v t ^ (p-1) / g t
  have hd : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hR : Continuous R :=
    ((hd.continuous_deriv (by simp)).add hv.continuous).sub
      ((continuous_const.mul (hv.continuous.rpow_const (fun t => Or.inl (hv₀ t).ne'))).div
        hg (fun t => (hg₀ t).ne'))
  have hx (s : I) : H x s = v s.val := H_datum v hv s
  have hp : Continuous (fun t => (fun s : ℝ => s^(p-1)) (H x t)) :=
    (H x).continuous.rpow_const (fun t => Or.inl ((hx t).trans_ne (hv₀ _).ne'))
  have hf (s : I) : f s = c / g s.val * v s.val ^ (p-1) - v s.val := by
    unfold f
    rw [sub_apply,mul_apply,
      nemytskii_apply hp,hx]
    rfl
  change ‖x.2 - J f - K (x.2 left)‖ ≤ ∫ t in (0:ℝ)..period, |R t|
  refine (ContinuousMap.norm_le _ (intervalIntegral.integral_nonneg_of_forall pos.le
    (fun t => abs_nonneg (R t)))).mpr ?_
  intro s
  have he : (∫ t in (0:ℝ)..s.val, R t) = x.2 s - J f s - K (x.2 left) s := by
    rw [J_apply,prim,K_apply]
    have h₁ : (∫ t in (0:ℝ)..s.val, deriv (deriv v) t) = x.2 s - x.2 left :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f:=deriv v) (fun t _ => (hd.differentiable (by simp) t).hasDerivAt)
        ((hd.continuous_deriv (by simp)).intervalIntegrable ..)
    rw [sub_right_comm,← h₁,← intervalIntegral.integral_sub
      ((hd.continuous_deriv (by simp)).intervalIntegrable ..)
      ((cont f).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le s.prop.1] at ht
    have hu : t ∈ I := ⟨ht.1,ht.2.trans s.prop.2⟩
    change R t = deriv (deriv v) t - ext f t
    rw [ext,projIcc_of_mem _ hu,hf]
    dsimp only [R]
    ring
  rw [sub_apply,sub_apply,← he,Real.norm_eq_abs]
  exact (intervalIntegral.abs_integral_le_integral_abs s.prop.1).trans
    (intervalIntegral.integral_mono_interval le_rfl s.prop.1 s.prop.2
      (Eventually.of_forall fun t => abs_nonneg (R t)) (hR.abs.intervalIntegrable ..))

end GaussFlow.Shooting
