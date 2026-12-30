module

public import GaussFlow.PlanarBody
public import CurvatureImageIterations.ConvexGeometry.VolumeAndBlaschke

/-!
# An integral inequality for the weighted example in Lemma 5.3(2)

For the translated unit disk, the even part of the speed is 2 − 1/a.
The reciprocal weight a is nonconstant. Strictness follows by integrating
the square of the difference from its mean, divided by a.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Entropy

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

def a (u : Sphere 1) := 1 + (3/2:ℝ) * ⟪offset,u.val⟫^2

def phi (u : Sphere 1) := (a u)⁻¹

def speedW (u : Sphere 1) := phi u * (1 + ⟪offset,u.val⟫)^3

theorem a_pos (u : Sphere 1) : 0 < a u := by unfold a; positivity

theorem a_cont : Continuous a := by unfold a; fun_prop

theorem phi_cont : Continuous phi := a_cont.inv₀ (fun u => (a_pos u).ne')

theorem speedW_cont : Continuous speedW := by
  exact phi_cont.mul ((continuous_const.add
    (continuous_const.inner continuous_subtypeVal)).pow 3)

private theorem a_even (u : Sphere 1) : a (-u) = a u := by
  simp [a,inner_neg_right]

private theorem speed_pair (u : Sphere 1) :
    speedW u + speedW (-u) = 2 * (2 * 1 - phi u) := by
  have ha := (a_pos u).ne'
  simp only [speedW,phi,a_even,coe_neg_sphere,inner_neg_right]
  field_simp
  unfold a
  ring

private theorem average {f g : Profile 1} (hf : Continuous f)
    (he : ∀ u, f u + f (-u) = 2 * g u) :
    (∫ u, f u ∂dω 1) = ∫ u, g u ∂dω 1 := by
  have hm : (∫ u : Sphere 1, f (-u) ∂dω 1) = ∫ u, f u ∂dω 1 :=
    (CurvatureImageIterations.measurePreserving_antipode 2).integral_comp
      (CurvatureImageIterations.antipode 2).measurableEmbedding f
  have hn : Continuous (fun u : Sphere 1 => f (-u)) := hf.comp continuous_neg
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [two_mul,← hm] -- use the two antipodal values
  conv_lhs => lhs; rw [hm]
  rw [← integral_add (int_of_cont hf) (int_of_cont hn),← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

private theorem strict_reciprocal :
    (∫ _ : Sphere 1, (1:ℝ) ∂dω 1)^2 < (∫ u, a u ∂dω 1) * (∫ u, phi u ∂dω 1) := by
  let m := ∫ _ : Sphere 1, (1:ℝ) ∂dω 1
  let A := ∫ u, a u ∂dω 1
  have hm : 0 < m := integral_pos_of_integrable_nonneg_ne_zero
    (x := axis 0) continuous_const (integrable_const _) (fun _ => zero_le_one) one_ne_zero
  have hA : 0 < A := integral_pos_of_integrable_nonneg_ne_zero
    a_cont (int_of_cont a_cont) (fun u => (a_pos u).le) (a_pos (axis 0)).ne'
  have hex : ∃ v, m * a v ≠ A := by
    by_contra! h
    have H := mul_left_cancel₀ hm.ne' ((h (axis 0)).trans (h (axis 1)).symm)
    have h₀ : ⟪offset,(axis 0).val⟫ = 1 / 2 := by
      rw [offset,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
      ring
    have h₁ : ⟪offset,(axis 1).val⟫ = 0 := by
      rw [offset,real_inner_smul_left]
      simp [axis,EuclideanSpace.inner_single_left]
    norm_num [a,h₀,h₁] at H
  obtain ⟨v,hv⟩ := hex
  let f (u : Sphere 1) := m^2 * a u - (2*m*A) * 1 + A^2 * phi u
  have hf : Continuous f :=
    (((continuous_const.mul a_cont).sub continuous_const).add
      (continuous_const.mul phi_cont))
  have hs (u : Sphere 1) : f u = (m * a u - A)^2 / a u := by
    have ha := (a_pos u).ne'
    unfold f phi
    field_simp
    ring
  have hh : 0 < ∫ u, f u ∂dω 1 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := v) hf (int_of_cont hf) ?_ ?_
    · intro u
      change 0 ≤ f u
      rw [hs]
      exact div_nonneg (sq_nonneg _) (a_pos u).le
    · rw [hs]
      exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hv)) (a_pos v)).ne'
  have hi := (int_of_cont (μ := dω 1) a_cont).const_mul (m^2)
  have hj := (int_of_cont (μ := dω 1) phi_cont).const_mul (A^2)
  have hk := (integrable_const (μ := dω 1) (1:ℝ)).const_mul (2*m*A)
  have hik : Integrable (fun u => m^2 * a u - (2*m*A)*1) (dω 1) := hi.sub hk
  unfold f at hh
  rw [integral_add hik hj,integral_sub hi hk,
    integral_const_mul,integral_const_mul,integral_const_mul] at hh
  change 0 < m^2 * A - 2*m*A * m + A^2 * (∫ u, phi u ∂dω 1) at hh
  change m^2 < A * (∫ u, phi u ∂dω 1)
  apply lt_of_mul_lt_mul_left _ hA.le
  linarith

theorem strict_speed :
    (∫ u, a u ∂dω 1) * (∫ u, speedW u ∂dω 1) <
      (∫ _ : Sphere 1, (1:ℝ) ∂dω 1) * (∫ u, a u * speedW u ∂dω 1) := by
  have h1 := average (g := fun u => 2 * 1 - phi u) speedW_cont speed_pair
  have h2 := average (f := fun u => a u * speedW u) (g := fun u => 2 * a u - 1)
    (a_cont.mul speedW_cont) (fun u => by
      rw [a_even,← mul_add,speed_pair,phi]
      have ha := (a_pos u).ne'
      field_simp)
  rw [h1,h2,integral_sub ((integrable_const (1:ℝ)).const_mul 2) (int_of_cont phi_cont),
    integral_sub ((int_of_cont a_cont).const_mul 2) (integrable_const (1:ℝ)),
    integral_const_mul,integral_const_mul]
  linarith [strict_reciprocal]

end GaussFlow.Planar.Disk
