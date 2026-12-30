module

public import RadiiFlow.Basic
public import ChristoffelMinkowski.Orbit
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The angular support equation for Theorems A2 and A3

The parametrization and the verification of surjectivity follow
UnifiedFlow.ImagePlanar. We evaluate the principal radius in the
unit tangent direction. Translation of the angular variable
then yields the ordinary differential equation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace GaussFlow.Circle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def normal (t : ℝ) : Ambient 1 := WithLp.toLp 2 ![cos t,sin t]
def velocity (t : ℝ) : Ambient 1 := WithLp.toLp 2 ![-sin t,cos t]

theorem normal_norm (t : ℝ) : ‖normal t‖ = 1 := by
  have h : ‖normal t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [normal,Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (normal t)]

theorem velocity_norm (t : ℝ) : ‖velocity t‖ = 1 := by
  have h : ‖velocity t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [velocity,Real.norm_eq_abs,sq_abs,Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (velocity t)]

def u (t : ℝ) : Sphere 1 := ⟨normal t,mem_sphere_zero_iff_norm.mpr (normal_norm t)⟩
def tangent (t : ℝ) : Sphere 1 := ⟨velocity t,mem_sphere_zero_iff_norm.mpr (velocity_norm t)⟩

@[simp] theorem u₀ (t : ℝ) : (u t).val 0 = cos t := rfl
@[simp] theorem u₁ (t : ℝ) : (u t).val 1 = sin t := rfl
@[simp] theorem tangent₀ (t : ℝ) : (tangent t).val 0 = -sin t := rfl
@[simp] theorem tangent₁ (t : ℝ) : (tangent t).val 1 = cos t := rfl

theorem orthogonal (t : ℝ) : ⟪(u t).val,(tangent t).val⟫ = 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp
  ring

theorem smooth_u : ContDiff ℝ ∞ (fun t => (u t).val) := by
  have heq : normal = fun t => Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext t
    ext i
    fin_cases i <;> simp [normal]
  change ContDiff ℝ ∞ normal
  rw [heq]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem continuous_u : Continuous u := continuous_induced_rng.mpr smooth_u.continuous

theorem du (t : ℝ) : HasDerivAt (fun x => (u x).val) (tangent t).val t := by
  have H : HasDerivAt (fun s => Real.cos s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((-Real.sin t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
    ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  convert H using 1
  · funext s
    ext i
    fin_cases i <;> simp [u,normal]
  · ext i
    fin_cases i <;> simp [tangent,velocity]

theorem dtangent (t : ℝ) :
    HasDerivAt (fun x => (tangent x).val) (-(u t).val) t := by
  have H : HasDerivAt (fun s => (-Real.sin s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.cos s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((-Real.cos t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-Real.sin t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
    (((Real.hasDerivAt_sin t).neg).smul_const _).add ((Real.hasDerivAt_cos t).smul_const _)
  convert H using 1
  · funext s
    ext i
    fin_cases i <;> simp [tangent,velocity]
  · ext i
    fin_cases i <;> simp [u,normal]

theorem periodic : Function.Periodic u (2 * π) := by
  intro t
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [u,normal]

theorem antipodal (t : ℝ) : (u (t+π)).val = -(u t).val := by
  ext i
  fin_cases i <;> simp [u,normal]

theorem surjective : Function.Surjective u := by
  intro w
  have h : w.val 0 ^ 2 + w.val 1 ^ 2 = 1 := by
    have H := EuclideanSpace.norm_sq_eq w.val
    rw [norm_eq_of_mem_sphere w,one_pow,Fin.sum_univ_two] at H
    simpa [Real.norm_eq_abs,sq_abs] using H.symm
  let z : ℂ := ⟨w.val 0,w.val 1⟩
  have hn : ‖z‖ = 1 := by
    unfold z
    rw [Complex.norm_def,Complex.normSq_mk,← sq,← sq,h,Real.sqrt_one]
  have hc : cos z.arg = w.val 0 := by
    simpa [hn] using Complex.cos_arg (x := z) (norm_ne_zero_iff.mp (by simp [hn]))
  have hs : sin z.arg = w.val 1 := by simpa [hn] using Complex.sin_arg (x := z)
  refine ⟨z.arg,Subtype.ext ?_⟩
  ext i
  fin_cases i <;> simp [u,normal,hc,hs]

theorem smooth_of {h : Profile 1} {F : Ambient 1 → ℝ}
    (hs : ContDiffOn ℝ ∞ F {0}ᶜ) (hh : ∀ w : Sphere 1, F w.val = h w) :
    ContDiff ℝ ∞ (h ∘ u) := by
  have he : h ∘ u = F ∘ (fun t => (u t).val) := funext fun _ => (hh _).symm
  rw [he,← contDiffOn_univ]
  exact hs.comp smooth_u.contDiffOn fun t _ => norm_ne_zero_iff.mp (by simp)

theorem smooth {h : C(Sphere 1,ℝ)} (hh : ContDiffOn ℝ ∞ (Spherical.extend h) {0}ᶜ) :
    ContDiff ℝ ∞ (h ∘ u) := smooth_of hh (Spherical.extend_dir h)

theorem value_periodic (h : Profile 1) : Function.Periodic (h ∘ u) (2 * π) :=
  fun t => congrArg h (periodic t)

theorem deriv_periodic (h : Profile 1) : Function.Periodic (deriv (h ∘ u)) (2 * π) := by
  intro t
  rw [← deriv_comp_add_const,show (fun x => (h ∘ u) (x + 2 * π)) = h ∘ u
    from funext (value_periodic h)]

theorem circle (t b : ℝ) :
    Homotopy.circle (u t) (tangent t) (orthogonal t) b = u (t+b) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [Homotopy.circle,u,tangent,velocity,normal,cos_add,sin_add] <;> ring

theorem ode {h S : Profile 1} (hd : HasDensity 1 h S) (t : ℝ) :
    deriv (deriv (h ∘ u)) t + h (u t) = S (u t) := by
  obtain ⟨r,⟨_,e,he⟩,hS⟩ := hd (u t)
  have hr : r = fun _ => S (u t) := by
    funext i
    rw [Subsingleton.elim i 0,← hS]
    simp [sigma,pk_top]
  have hh := he (tangent t) (orthogonal t)
  have hn : ‖tangentVector (u t) (tangent t) (orthogonal t)‖ = 1 :=
    norm_eq_of_mem_sphere (tangent t)
  rw [hr,← Finset.mul_sum,e.sum_sq_inner_right,hn,one_pow,mul_one] at hh
  obtain ⟨d,h₁,h₂⟩ := hh
  have hf : (fun b => deriv (h ∘ u) (t+b)) =ᶠ[𝓝 (0:ℝ)] d := by
    filter_upwards [h₁] with b hb
    simp_rw [circle] at hb
    rw [← deriv_comp_const_add]
    exact hb.deriv
  have H := h₂.congr_of_eventuallyEq hf
  have H' := H.deriv
  rw [deriv_comp_const_add,add_zero] at H'
  exact eq_sub_iff_add_eq.mp H'

end GaussFlow.Circle
