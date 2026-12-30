module
public import GaussFlow.Primitive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The planar energy on one period -/
@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace GaussFlow.Shooting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

def G (p s : ℝ) := if p = 0 then Real.log s else s^p / p

def action (p c : ℝ) (g v : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..2*Real.pi, ((v t)^2 - deriv v t ^ 2)/2 - c * G p (v t) / g t

def residual (p c : ℝ) (g v : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..2*Real.pi, |deriv (deriv v) t + v t - c * v t ^ (p-1) / g t|

end GaussFlow.Shooting
