module

public import GaussFlow.ActionBasic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The analytic action on the space of initial values and velocities -/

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

def U (g : Y) (p : ℝ) (x : X) :=
  total ((H x * H x - x.2 * x.2) * K (1/2) - g * nemytskii (G p) (H x)) +
    x.2 left * (H x right - x.1)

theorem analytic_G (p : ℝ) {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ (G p) s := by
  by_cases hp : p = 0
  · rw [show G p = Real.log by ext y; simp [G,hp]]
    exact analyticAt_log hs
  have ha : AnalyticAt ℝ (fun y => Real.exp (Real.log y * p) / p) s :=
    (analyticAt_rexp.comp ((analyticAt_log hs).mul analyticAt_const)).div_const
  refine ha.congr ?_
  filter_upwards [Ioi_mem_nhds hs] with y hy
  rw [G,ite_eq_right hp,Real.rpow_def_of_pos hy]

theorem deriv_G (p : ℝ) {s : ℝ} (hs : 0 < s) : deriv (G p) s = s^(p-1) := by
  by_cases hp : p = 0
  · have hg : G p = Real.log := by ext y; simp [G,hp]
    rw [hg,(Real.hasDerivAt_log hs.ne').deriv,hp,zero_sub,Real.rpow_neg_one]
  have hg : G p = (fun y : ℝ => y^p / p) := by ext y; simp [G,hp]
  rw [hg,((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hs.ne')).div_const p).deriv]
  field_simp

theorem derivative_nemytskii_G (p : ℝ) {f : Y} (hf : ∀ t, 0 < f t) :
    HasFDerivAt (nemytskii (G p))
      (ContinuousLinearMap.mul ℝ Y (nemytskii (fun s : ℝ => s^(p-1)) f)) f := by
  have he : (fun t => deriv (G p) (f t)) = (fun t => f t ^ (p-1)) :=
    funext fun t => deriv_G p (hf t)
  have he' : nemytskii (deriv (G p)) f = nemytskii (fun s : ℝ => s^(p-1)) f := by
    rw [PaperLib.ContinuousMap.nemytskii_def,PaperLib.ContinuousMap.nemytskii_def,he]
  rw [← he']
  exact hasFDerivAt_nemytskii (fun t => analytic_G p (hf t))

theorem analytic_U (g : Y) (p : ℝ) {x : X} (hx : ∀ t, 0 < H x t) :
    AnalyticAt ℝ (U g p) x := by
  have hh := H.analyticAt x
  have hv := (ContinuousLinearMap.snd ℝ ℝ Y).analyticAt x
  have ha := (ContinuousLinearMap.fst ℝ ℝ Y).analyticAt x
  have ht := (analyticAt_nemytskii (fun t => analytic_G p (hx t))).comp hh
  have hf := ((hh.mul hh).sub (hv.mul hv)).mul (analyticAt_const (v := K (1/2)))
  have he := (total.analyticAt _).comp (hf.sub ((analyticAt_const (v := g)).mul ht))
  have hl := ((ContinuousMap.evalCLM ℝ left).analyticAt _).comp hv
  have hr := ((ContinuousMap.evalCLM ℝ right).analyticAt _).comp hh
  exact he.add (hl.mul (hr.sub ha))

end GaussFlow.Shooting
