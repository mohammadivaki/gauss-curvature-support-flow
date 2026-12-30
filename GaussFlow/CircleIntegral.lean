module

public import GaussFlow.CircleAngle
public import GaussFlow.CapSchneider
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Integration in the angular coordinate

We integrate over the initial direction and the rotation angle.
Rotation invariance of the spherical measure and periodicity in
the angle imply the change of variables. The averaging argument
is adapted from LpStability.PlanarAngle.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace GaussFlow.Circle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

private def rot (t : ℝ) : Ambient 1 →ₗᵢ[ℝ] Ambient 1 where
  toFun x := x 0 • (u t).val + x 1 • (tangent t).val
  map_add' x y := by simp [add_smul,add_add_add_comm]
  map_smul' c x := by simp [smul_add,smul_smul]
  norm_map' x := by
    change ‖x 0 • (u t).val + x 1 • (tangent t).val‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,
      real_inner_smul_left,real_inner_smul_right,orthogonal,norm_smul,norm_smul,
      norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,EuclideanSpace.norm_sq_eq x,
      Fin.sum_univ_two]
    ring

private def ray (w : Sphere 1) (t : ℝ) : Sphere 1 :=
  ((rot t).toLinearIsometryEquiv rfl).unitSphereEquiv w

private theorem ray_formula (w : Sphere 1) (t : ℝ) :
    (ray w t).val = w.val 0 • (u t).val + w.val 1 • (tangent t).val := by
  rw [ray,LinearIsometryEquiv.coe_unitSphereEquiv_apply,LinearIsometry.coe_toLinearIsometryEquiv]
  rfl

private theorem ray_cont : Continuous (Function.uncurry ray) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Sphere 1 × ℝ => (ray p.1 p.2).val)
  simp_rw [ray_formula]
  have hc : Continuous (fun t => (tangent t).val) :=
    continuous_iff_continuousAt.mpr fun t => (dtangent t).continuousAt
  have hd : Continuous (fun t => (u t).val) := smooth_u.continuous
  exact (by fun_prop : Continuous (fun p : Sphere 1 × ℝ => p.1.val 0)).smul
    (hd.comp continuous_snd) |>.add
      ((by fun_prop : Continuous (fun p : Sphere 1 × ℝ => p.1.val 1)).smul
        (hc.comp continuous_snd))

private theorem ray_add (s t : ℝ) : ray (u s) t = u (s+t) := by
  apply Subtype.ext
  rw [ray_formula]
  ext i
  fin_cases i <;> simp [u,tangent,velocity,normal,cos_add,sin_add] <;> ring

private theorem integral_ray (f : Profile 1) (t : ℝ) :
    (∫ w, f (ray w t) ∂dω 1) = ∫ w, f w ∂dω 1 := by
  let T := (rot t).toLinearIsometryEquiv rfl
  have hp : MeasurePreserving T.unitSphereEquiv (dω 1) (dω 1) := by
    refine ⟨T.isometry_unitSphereEquiv.continuous.measurable,?_⟩
    have hh : (T.unitSphereEquiv : Sphere 1 → Sphere 1) =
        Subtype.map T (fun x hx => by simpa using hx) := by
      ext t
      simp
    rw [hh]
    change Measure.map _ (volume : Measure (Ambient 1)).toSphere =
      (volume : Measure (Ambient 1)).toSphere
    rw [T.map_toSphere volume,T.measurePreserving.map_eq]
  exact hp.integral_comp T.isometry_unitSphereEquiv.isClosedEmbedding.measurableEmbedding f

private theorem integral_shift (f : Profile 1) (w : Sphere 1) :
    (∫ t in (0:ℝ)..2*π, f (ray w t)) = ∫ t in (0:ℝ)..2*π, f (u t) := by
  obtain ⟨s,rfl⟩ := surjective w
  simp_rw [ray_add]
  change (∫ t in (0:ℝ)..2*π, (f ∘ u) (s+t)) = ∫ t in (0:ℝ)..2*π, (f ∘ u) t
  rw [intervalIntegral.integral_comp_add_left,add_zero,
    (value_periodic f).intervalIntegral_add_eq s 0,zero_add]

theorem mass : (dω 1).real univ = 2 * π := by
  change (CurvatureImageIterations.sphereMeasure 2).real univ = 2 * π
  rw [CurvatureImageIterations.sphereMeasure_real_univ (by decide)]
  change (2:ℕ) * UnifiedFlow.Image.vol (CurvatureImageIterations.unitBall 2) = _
  rw [disk_area,Nat.cast_ofNat]

theorem integral {f : Profile 1} (hf : Continuous f) :
    (∫ t in (0:ℝ)..2*π, f (u t)) = ∫ w, f w ∂dω 1 := by
  let G (w : Sphere 1) (t : ℝ) := f (ray w t)
  let μ := dω 1
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have hi : Integrable (Function.uncurry G) (μ.prod ν) := by
    have hc : Continuous (Function.uncurry G) := hf.comp ray_cont
    have hh := hc.continuousOn.integrableOn_compact
      (μ := μ.prod (volume : Measure ℝ)) (isCompact_univ.prod (isCompact_Icc (a := 0) (b := 2*π)))
    have he := hh.mono_set (Set.prod_mono (Subset.refl _) Ioc_subset_Icc_self)
    unfold ν
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact he
  have hp : 0 < 2*π := by positivity
  have hw (w : Sphere 1) : (∫ t, G w t ∂ν) = ∫ t in (0:ℝ)..2*π, f (u t) := by
    rw [← integral_shift f w,intervalIntegral.integral_of_le hp.le]
  have ht (t : ℝ) : (∫ w, G w t ∂μ) = ∫ w, f w ∂μ := integral_ray f t
  have H := integral_integral_swap hi
  simp_rw [hw,ht] at H
  have hν : ν.real univ = 2*π := by
    simp [Measure.real,ν,Real.pi_pos.le]
  rw [integral_const,integral_const,hν,show μ.real univ = 2*π from mass] at H
  exact mul_left_cancel₀ hp.ne' H

end GaussFlow.Circle
