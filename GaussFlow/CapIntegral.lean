module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

namespace GaussFlow

abbrev CapPlane := EuclideanSpace ℝ (Fin 2)

/-- The part cut off from the open disk of radius R by the line with normal u
at signed distance a from the origin. -/
def diskCap (R a : ℝ) (u : CapPlane) : Set CapPlane := {z | ‖z‖ < R ∧ a < ⟪z,u⟫}

variable {R a : ℝ} {u : CapPlane}

private theorem cap_slices (hu : ‖u‖ = 1) (hR : 0 < R) (ha : a ≤ R) :
    volume.real (diskCap R a u) = ∫ x in a..R, 2 * √(R^2 - x^2) := by
  let e : CapPlane := EuclideanSpace.single 0 1
  let A : CapPlane ≃ₗᵢ[ℝ] CapPlane := (ℝ ∙ (u - e))ᗮ.reflection
  have hA : A u = e := Submodule.reflection_sub (by simp [hu, e])
  let T (x : CapPlane) := (A x 0, A x 1)
  have hT : MeasurePreserving T :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp A.measurePreserving)
  let f (x : ℝ) := √(R^2 - x^2)
  have hf : Continuous f := by unfold f; fun_prop
  have heq : diskCap R a u = T ⁻¹' regionBetween (-f) f (Ioc a R) := by
    ext z
    have hx : ⟪z,u⟫ = A z 0 := by
      rw [← A.inner_map_map, hA]
      simp [e, EuclideanSpace.inner_single_right]
    have hs : ‖z‖^2 = (A z 0)^2 + (A z 1)^2 := by
      simpa only [A.norm_map, Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq (A z)
    change (‖z‖ < R ∧ a < ⟪z,u⟫) ↔
      (a < A z 0 ∧ A z 0 ≤ R) ∧ -f (A z 0) < A z 1 ∧ A z 1 < f (A z 0)
    rw [hx, ← abs_lt, ← sq_lt_sq₀ (norm_nonneg z) hR.le, hs,
      show |A z 1| < f (A z 0) ↔ (A z 1)^2 < R^2 - (A z 0)^2 by
        rw [show f (A z 0) = √(R^2 - (A z 0)^2) from rfl, Real.lt_sqrt (abs_nonneg _), sq_abs]]
    constructor
    · rintro ⟨hl,ha'⟩
      exact ⟨⟨ha', by nlinarith [sq_nonneg (A z 1)]⟩, by linarith⟩
    · rintro ⟨⟨ha',_⟩,hl⟩
      exact ⟨by linarith, ha'⟩
  have hfi : IntegrableOn f (Ioc a R) := (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hp (x : ℝ) : -f x ≤ f x := neg_le_self (sqrt_nonneg _)
  rw [Measure.real, heq,
    hT.measure_preimage (measurableSet_regionBetween hf.neg.measurable hf.measurable
      measurableSet_Ioc).nullMeasurableSet, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral hfi.neg hfi measurableSet_Ioc (fun x _ => hp x),
    ENNReal.toReal_ofReal (show 0 ≤ ∫ y in Ioc a R, (f - -f) y from
      setIntegral_nonneg measurableSet_Ioc (fun x _ => sub_nonneg.mpr (hp x))),
    intervalIntegral.integral_of_le ha]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by
    change f x - -f x = 2 * f x
    ring

private theorem cap_substitution (hR : 0 < R) (hl : -R ≤ a) (ha : a ≤ R) :
    (∫ x in a..R, 2 * √(R^2 - x^2)) =
      2 * R^2 * ∫ t in 0..arccos (a/R), sin t ^ 2 := by
  let θ := arccos (a/R)
  have hc : R * cos θ = a := by
    rw [show θ = _ from rfl, Real.cos_arccos ((le_div_iff₀ hR).mpr (by linarith))
      ((div_le_one hR).mpr ha), mul_div_cancel₀ _ hR.ne']
  have hi := intervalIntegral.integral_comp_mul_deriv
    (a := θ) (b := 0) (f := fun t => R * cos t) (f' := fun t => R * -sin t)
    (g := fun x => 2 * √(R^2 - x^2))
    (fun t _ => (hasDerivAt_cos t).const_mul _) (by fun_prop) (by fun_prop)
  rw [hc, cos_zero, mul_one] at hi
  rw [← hi, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (arccos_nonneg _)] at ht
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (arccos_le_pi _))
  simp only [Function.comp_apply]
  rw [show R^2 - (R * cos t)^2 = (R * sin t)^2 by
        rw [mul_pow, mul_pow, Real.sin_sq]
        ring,
      Real.sqrt_sq (mul_nonneg hR.le hs)]
  ring

/-- The area formula on p. 2163, with angle arccos (1 - d/R) for d = R - a. -/
theorem diskCap_area (hu : ‖u‖ = 1) (hR : 0 < R) (hl : -R ≤ a) (ha : a ≤ R) :
    volume.real (diskCap R a u) = 2 * R^2 * ∫ t in 0..arccos (a/R), sin t ^ 2 :=
  (cap_slices hu hR ha).trans (cap_substitution hR hl ha)

end GaussFlow
