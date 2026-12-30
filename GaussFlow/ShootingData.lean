module

public import GaussFlow.Action
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The initial value and velocity of a periodic function -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
open PaperLib.ContinuousMap (nemytskii analyticAt_nemytskii hasFDerivAt_nemytskii)

namespace GaussFlow.Shooting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

def coeff (c : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t, 0 < g t) : Y :=
  ⟨fun t => c / g t.val,
    continuous_const.div (hg.comp continuous_subtypeVal) (fun t => (hg₀ t.val).ne')⟩

def datum (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) : X :=
  (v 0, ⟨fun t => deriv v t.val,
    (hv.continuous_deriv (by simp)).comp continuous_subtypeVal⟩)

theorem H_datum (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (s : I) :
    H (datum v hv) s = v s.val := by
  rw [H_apply,J_apply,prim]
  have h : (∫ t in (0:ℝ)..s.val, ext (datum v hv).2 t) = v s.val - v 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
      ((cont (datum v hv).2).intervalIntegrable ..)
    intro t ht
    rw [uIcc_of_le s.prop.1] at ht
    have hu : t ∈ I := ⟨ht.1,ht.2.trans s.prop.2⟩
    rw [ext,projIcc_of_mem _ hu]
    exact (hv.differentiable (by simp) t).hasDerivAt
  rw [h]
  change v 0 + (v s.val - v 0) = v s.val
  ring

theorem datum_right (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hper : Function.Periodic v (2*Real.pi)) : H (datum v hv) right = (datum v hv).1 := by
  rw [H_datum]
  simpa [right,period,datum] using hper 0

theorem datum_deriv (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hper : Function.Periodic v (2*Real.pi)) : (datum v hv).2 left = (datum v hv).2 right := by
  have he : (fun t => v (t + 2*Real.pi)) = v := funext hper
  have hd := deriv_comp_add_const v (2*Real.pi) 0
  rw [he,zero_add] at hd
  exact hd

theorem U_datum (p c : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t, 0 < g t)
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hper : Function.Periodic v (2*Real.pi))
    (hv₀ : ∀ t, 0 < v t) : U (coeff c g hg hg₀) p (datum v hv) = action p c g v := by
  have hG : Continuous (fun t : I => G p (H (datum v hv) t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hp : 0 < H (datum v hv) t := by rw [H_datum]; exact hv₀ _
    exact (analytic_G p hp).continuousAt.comp (H (datum v hv)).continuous.continuousAt
  rw [U,datum_right v hv hper,sub_self,mul_zero,add_zero,total_apply,action]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le pos.le] at ht
  rw [ext,projIcc_of_mem _ ht]
  simp only [sub_apply,mul_apply,K_apply,
    PaperLib.ContinuousMap.nemytskii_apply hG,H_datum]
  change (v t * v t - deriv v t * deriv v t) * (1/2) - c / g t * G p (v t) = _
  ring

theorem datum_close (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (V : Set X) (hV : V ∈ 𝓝 (datum w hw)) :
    ∃ ε > (0:ℝ), ∀ (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v),
      (∀ t ∈ Icc 0 (2*Real.pi), |v t - w t| < ε ∧ |deriv v t - deriv w t| < ε) →
      datum v hv ∈ V := by
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨R/2,half_pos hR,?_⟩
  intro v hv h
  apply hr
  rw [mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hR)
  change max ‖v 0 - w 0‖ ‖(datum v hv).2 - (datum w hw).2‖ ≤ _
  refine max_le ?_ ((ContinuousMap.norm_le _ (half_pos hR).le).mpr ?_)
  · rw [Real.norm_eq_abs]
    exact (h 0 (left_mem_Icc.mpr pos.le)).1.le
  · intro t
    rw [Real.norm_eq_abs]
    exact (h t.val t.prop).2.le

end GaussFlow.Shooting
