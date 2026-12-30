module

public import GaussFlow.AndrewsCorrespondenceRadius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The planar Minkowski equation. We fix the two constants of integration
by taking the value and first derivative at zero to be zero. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped ContDiff

namespace GaussFlow.AndrewsCorrespondence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000


def Moment (f : ℝ → ℝ) : Prop :=
  (∫ x in (0 : ℝ)..2 * π, cos x * f x) = 0 ∧
  (∫ x in (0 : ℝ)..2 * π, sin x * f x) = 0

def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, f y

private theorem primitive_deriv {f : ℝ → ℝ} (hc : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (primitive_deriv hf.continuous x).differentiableAt, ?_⟩
  rwa [show deriv (primitive f) = f from funext fun x => (primitive_deriv hf.continuous x).deriv]

private theorem primitive_periodic {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f (2 * π)) (hz : (∫ x in (0 : ℝ)..2 * π, f x) = 0) :
    Function.Periodic (primitive f) (2 * π) := by
  intro t
  rw [primitive, hp.intervalIntegral_add_eq_add 0 t hc.intervalIntegrable, zero_add, hz, add_zero]
  rfl

/-- This is the integral of `sin (θ - y) * f y` from zero to `θ`. -/
def initial (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sin θ * primitive (fun y => cos y * f y) θ - cos θ * primitive (fun y => sin y * f y) θ

theorem initial_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (initial f) :=
  (Real.contDiff_sin.mul (primitive_smooth (Real.contDiff_cos.mul hf))).sub
    (Real.contDiff_cos.mul (primitive_smooth (Real.contDiff_sin.mul hf)))

theorem initial_periodic {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    (hm : Moment f) : Function.Periodic (initial f) (2 * π) := by
  have ha := primitive_periodic (f := fun y => cos y * f y) (continuous_cos.mul hc) (fun t => by simp [hp t]) hm.1
  have hb := primitive_periodic (f := fun y => sin y * f y) (continuous_sin.mul hc) (fun t => by simp [hp t]) hm.2
  intro t
  simp only [initial, sin_add_two_pi, cos_add_two_pi, ha t, hb t]

theorem initial_radius {f : ℝ → ℝ} (hc : Continuous f) : radius (initial f) = f := by
  let A := primitive (fun y => cos y * f y)
  let B := primitive (fun y => sin y * f y)
  have ha (x) : HasDerivAt A (cos x * f x) x := primitive_deriv (continuous_cos.mul hc) x
  have hb (x) : HasDerivAt B (sin x * f x) x := primitive_deriv (continuous_sin.mul hc) x
  have hd : deriv (initial f) = cos * A + sin * B := by
    funext x
    change _ = cos x * A x + sin x * B x
    apply HasDerivAt.deriv
    refine (((hasDerivAt_sin x).mul (ha x)).sub
      ((hasDerivAt_cos x).mul (hb x))).congr_deriv ?_
    ring
  funext x
  rw [radius, hd, (((hasDerivAt_cos x).mul (ha x)).add ((hasDerivAt_sin x).mul (hb x))).deriv]
  change _ + (sin x * A x - cos x * B x) = _
  linear_combination f x * cos_sq_add_sin_sq x

theorem radius_moment {v : ℝ → ℝ} (hc : ContDiff ℝ ∞ v) (hp : Function.Periodic v (2 * π)) :
    Moment (radius v) := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hc' : Continuous (radius v) := (contDiff_infty_iff_deriv.mp hd).2.continuous.add hc.continuous
  have h₀ (x) := (hc.differentiable (by simp) x).hasDerivAt
  have h₁ (x) := (hd.differentiable (by simp) x).hasDerivAt
  have hv : v (2 * π) = v 0 := by simpa using hp 0
  have hv' : deriv v (2 * π) = deriv v 0 := by
    have H (t : ℝ) : deriv v (t + 2 * π) = deriv v t := by
      rw [← deriv_comp_add_const, show (fun x => v (x + 2 * π)) = v from funext hp]
    simpa using H 0
  constructor
  · have H (x) : HasDerivAt (fun y => cos y * deriv v y + sin y * v y) (cos x * radius v x) x := by
      refine (((hasDerivAt_cos x).mul (h₁ x)).add
        ((hasDerivAt_sin x).mul (h₀ x))).congr_deriv ?_
      unfold radius
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
      ((continuous_cos.mul hc').intervalIntegrable _ _)]
    simp [hv, hv']
  · have H (x) : HasDerivAt (fun y => sin y * deriv v y - cos y * v y) (sin x * radius v x) x := by
      refine (((hasDerivAt_sin x).mul (h₁ x)).sub
        ((hasDerivAt_cos x).mul (h₀ x))).congr_deriv ?_
      unfold radius
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
      ((continuous_sin.mul hc').intervalIntegrable _ _)]
    simp [hv, hv']

theorem minkowski {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2 * π)) :
    Moment f ↔ ∃ v, ContDiff ℝ ∞ v ∧ Function.Periodic v (2 * π) ∧ radius v = f := by
  constructor
  · intro hm
    exact ⟨initial f, initial_smooth hf, initial_periodic hf.continuous hp hm, initial_radius hf.continuous⟩
  · rintro ⟨v, h, h', rfl⟩
    exact radius_moment h h'

end GaussFlow.AndrewsCorrespondence
