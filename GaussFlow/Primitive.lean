module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import GaussPaper.Analysis.Analytic.NemytskiiContinuousMap
public import GaussPaper.Analysis.Calculus.AnalyticImplicit

/-! # The primitive on one period of the circle -/
@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace GaussFlow.Shooting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000


def period := 2 * Real.pi
theorem pos : 0 < period := by unfold period; positivity

abbrev I := Icc (0:ℝ) period
abbrev Y := C(↥I, ℝ)
abbrev X := ℝ × Y
def left : I := ⟨0,left_mem_Icc.mpr pos.le⟩
def right : I := ⟨period,right_mem_Icc.mpr pos.le⟩

def ext (f : Y) (t : ℝ) := f (projIcc 0 period pos.le t)

theorem cont (f : Y) : Continuous (ext f) :=
  f.continuous.comp (continuous_projIcc ..)

theorem ext_val (f : Y) (x : I) : ext f x.val = f x := by
  rw [ext,projIcc_of_mem _ x.prop]

def prim (f : Y) (t : ℝ) := ∫ s in (0:ℝ)..t, ext f s

theorem dprim (f : Y) (t : ℝ) : HasDerivAt (prim f) (ext f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((cont f).intervalIntegrable ..)
    ((cont f).stronglyMeasurableAtFilter _ _) (cont f).continuousAt

def J : Y →L[ℝ] Y := LinearMap.mkContinuous
  { toFun := fun f => ⟨fun t => prim f t.val,
      (show Continuous (prim f) from continuous_iff_continuousAt.mpr fun t => (dprim f t).continuousAt).comp continuous_subtypeVal⟩
    map_add' := by
      intro f g
      ext t
      exact intervalIntegral.integral_add ((cont f).intervalIntegrable 0 t.val)
        ((cont g).intervalIntegrable 0 t.val)
    map_smul' := by
      intro a f
      ext t
      exact intervalIntegral.integral_const_mul a (ext f) }
  period (by
    intro f
    apply (ContinuousMap.norm_le _ (mul_nonneg pos.le (norm_nonneg f))).mpr
    intro t
    change ‖∫ s in (0:ℝ)..t.val, ext f s‖ ≤ _
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t.val) (f := ext f) (C := ‖f‖)
      (fun s _ => f.norm_coe_le_norm _)
    rw [sub_zero,abs_of_nonneg t.prop.1] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right t.prop.2 (norm_nonneg f)]))

theorem J_apply (f : Y) (t : I) : J f t = prim f t.val := rfl
@[simp] theorem J_left (f : Y) : J f left = 0 := by simp [J_apply,prim,left]

def K : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Y)

def H : X →L[ℝ] Y := (K.comp (ContinuousLinearMap.fst ℝ ℝ Y)) +
  J.comp (ContinuousLinearMap.snd ℝ ℝ Y)

theorem K_apply (a : ℝ) (s : I) : K a s = a := by simp [K]

theorem H_apply (x : X) (s : I) : H x s = x.1 + J x.2 s := by
  change K x.1 s + J x.2 s = _
  rw [K_apply]
@[simp] theorem H_left (x : X) : H x left = x.1 := by rw [H_apply,J_left,add_zero]

def total : Y →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ right).comp J

theorem total_apply (v : Y) : total v = ∫ s in (0:ℝ)..period, ext v s := rfl

theorem total_bound (f : Y) : ‖total f‖ ≤ period * ‖f‖ := by
  rw [total_apply]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := period) (f := ext f) (C := ‖f‖) (fun s _ => f.norm_coe_le_norm _)
  rw [sub_zero,abs_of_pos pos] at h
  exact h.trans_eq (by ring)

end GaussFlow.Shooting
