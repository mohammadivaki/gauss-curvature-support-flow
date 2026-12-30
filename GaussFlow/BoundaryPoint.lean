module

public import GaussFlow.CircleIntegral
public import GaussFlow.EntropyTangent
public import ChristoffelMinkowski.PaperSphere

/-!
# Remark 3.4 on p. 2141

The paper observes that an extremum need not lie in the interior.
The example below is added to illustrate this assertion. On the unit disk take
p = 2 and 1/φ(u) = (1 + u₁)² + 1/4. The first variation at (1,0) vanishes,
and the quadratic remainder is strictly positive in every nonzero direction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open CurvatureImageIterations (unitBall)

namespace GaussFlow.Entropy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace BoundaryPoint

def weight (u : Sphere 1) : ℝ := ((1 + u.val 0)^2 + 1/4)⁻¹

def e : Ambient 1 := (Circle.u 0).val

theorem smooth : ChristoffelMinkowski.Paper.Smooth weight := by
  intro u
  refine ⟨fun x => ((1 + x 0)^2 + 1/4)⁻¹, ?_, Eventually.of_forall (fun _ => rfl)⟩
  apply ContDiffAt.inv
  · fun_prop
  · exact ne_of_gt (by positivity)

theorem pos (u : Sphere 1) : 0 < weight u := by unfold weight; positivity

theorem cont : Continuous weight := by
  apply Continuous.inv₀
  · fun_prop
  · intro u; exact ne_of_gt (by positivity)

theorem non_even : ¬ ∀ u, weight (-u) = weight u := by
  intro h
  have H := h (Circle.u 0)
  norm_num [weight,Circle.u,Circle.normal] at H

theorem boundary : e ∈ frontier (unitBall 2 : Set (Ambient 1)) := by
  change e ∈ frontier (closedBall (0 : Ambient 1) 1)
  rw [frontier_closedBall _ one_ne_zero]
  exact (Circle.u 0).prop

private theorem disk_gap (u : Sphere 1) : gap (unitBall 2) e u = 1 - u.val 0 := by
  change (unitBall 2).innerSupportFun u.val - ⟪e,u.val⟫ = _
  rw [← CurvatureImageIterations.supportFn_eq_innerSupportFun,
    CurvatureImageIterations.supportFn_unitBall, norm_eq_of_mem_sphere,
    PiLp.inner_apply,Fin.sum_univ_two]
  simp [e]

private def first (y : Ambient 1) (u : Sphere 1) :=
  ⟪y,u.val⟫ * gap (unitBall 2) e u

private theorem first_cont (y : Ambient 1) : Continuous (first y) :=
  (continuous_const.inner continuous_subtypeVal).mul (gap_cont (unitBall 2) e)

private def antiderivative (y : Ambient 1) (t : ℝ) :=
  y 0 * (sin t * (7/12 - cos t ^ 2 / 3 - cos t ^ 3 / 4)) +
  y 1 * (-(5/4) * cos t - (3/8) * cos t ^ 2 + cos t ^ 3 / 3 + cos t ^ 4 / 4)

private theorem deriv_antiderivative (y : Ambient 1) (t : ℝ) :
    HasDerivAt (antiderivative y) (first y (Circle.u t) / weight (Circle.u t)) t := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have H := ((hs.mul ((((hc.pow 2).div_const 3).const_sub (7/12)).sub
    ((hc.pow 3).div_const 4))).const_mul (y 0)).add
      (((((hc.const_mul (-(5/4))).sub ((hc.pow 2).const_mul (3/8))).add
        ((hc.pow 3).div_const 3)).add ((hc.pow 4).div_const 4)).const_mul (y 1))
  refine H.congr_deriv ?_
  rw [first,weight,disk_gap,PiLp.inner_apply,Fin.sum_univ_two]
  simp only [Pi.sub_apply,Pi.pow_apply,Circle.u₀,Circle.u₁,RCLike.inner_apply,conj_trivial,
    div_inv_eq_mul]
  linear_combination (y 0 * (2/3 * cos t + 3/4 * cos t ^ 2)) * Real.sin_sq_add_cos_sq t

/-- At e₁ the two components of the first variation vanish. -/
theorem first_variation (y : Ambient 1) :
    (∫ u : Sphere 1, ⟪y,u.val⟫ * gap (unitBall 2) e u / weight u ∂dω 1) = 0 := by
  have hc : Continuous (fun u => first y u / weight u) :=
    (first_cont y).div cont (fun u => (pos u).ne')
  change (∫ u, first y u / weight u ∂dω 1) = 0
  rw [← Circle.integral hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv_antiderivative y t)
    ((hc.comp Circle.continuous_u).intervalIntegrable _ _)]
  simp [antiderivative]

/-- Every other point, including every interior point, has strictly greater energy. -/
theorem strict_minimum {x : Ambient 1} (hne : x ≠ e) :
    Center.energy (unitBall 2) 2 weight e < Center.energy (unitBall 2) 2 weight x := by
  let K := unitBall 2
  let f (u : Sphere 1) := gap K e u ^ 2 - 2 * first (x-e) u
  let g (u : Sphere 1) := gap K x u ^ 2
  have hf : Continuous f := ((gap_cont K e).pow 2).sub (continuous_const.mul (first_cont _))
  have hg : Continuous g := (gap_cont K x).pow 2
  have hrem (u : Sphere 1) : g u - f u = (gap K x u - gap K e u)^2 := by
    simp only [g,f,first,Center.gap,inner_sub_left,K]
    ring
  obtain ⟨v,hv⟩ := exists_gap_ne K hne
  have H := strict_integral cont pos hf hg
    (fun u => sub_nonneg.mp ((hrem u).symm ▸ sq_nonneg _))
    (v := v) (sub_pos.mp (by rw [hrem]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hv)))
  have hi : Integrable (fun u => gap K e u ^ 2 / weight u) (dω 1) :=
    int_of_cont (μ := dω 1) (((gap_cont K e).pow 2).div cont (fun u => (pos u).ne'))
  have hj : Integrable (fun u => first (x-e) u / weight u) (dω 1) :=
    int_of_cont (μ := dω 1) ((first_cont (x-e)).div cont (fun u => (pos u).ne'))
  have hz : (∫ u, first (x-e) u / weight u ∂dω 1) = 0 := first_variation _
  simp only [f,g,sub_div,mul_div_assoc] at H
  rw [integral_sub hi (hj.const_mul 2),integral_const_mul,hz,mul_zero,sub_zero] at H
  simpa only [Center.energy,moment,Real.rpow_two] using H

end BoundaryPoint

theorem remark_3_4 :
    ∃ φ : Profile 1, ChristoffelMinkowski.Paper.Smooth φ ∧ (∀ u, 0 < φ u) ∧
      (¬ ∀ u, φ (-u) = φ u) ∧ ∃ x ∈ frontier (unitBall 2 : Set (Ambient 1)),
        IsMinOn (Center.energy (unitBall 2) 2 φ) (unitBall 2 : Set (Ambient 1)) x ∧
        ∀ y ∈ interior (unitBall 2 : Set (Ambient 1)),
          Center.energy (unitBall 2) 2 φ x < Center.energy (unitBall 2) 2 φ y := by
  refine ⟨BoundaryPoint.weight, BoundaryPoint.smooth, BoundaryPoint.pos,
    BoundaryPoint.non_even, BoundaryPoint.e, BoundaryPoint.boundary, ?_, ?_⟩
  · intro y _
    by_cases h : y = BoundaryPoint.e
    · exact (congrArg _ h.symm).le
    exact (BoundaryPoint.strict_minimum h).le
  · intro y hy
    exact BoundaryPoint.strict_minimum (fun he => BoundaryPoint.boundary.2 (he ▸ hy))

end GaussFlow.Entropy
