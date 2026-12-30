import GaussFlow.DissipationTest
import GaussFlow.DissipationDecay

/-! # The change of support function estimated by the volume deficit

We test the evolution against the difference of the two support functions
at the endpoints of the interval. The first estimate uses just the volume
derivative. If this derivative bounds the deficit, testing with a multiple
of the square root of the deficit makes the estimate independent of time.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open UnifiedFlow
open GaussFlow.Critical (one index)

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n} {t : ℝ}
    (P : Image.Family hn (index n) (one n) z C L)
    (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)

variable {a b M : ℝ}

private lemma young_weight (n : ℕ) {x : ℝ} (hx : 0 < x) (hx₂ : x ≤ 2) (w r y : ℝ) :
    2*r*(w*(x*y)) ≤ r^2*w^2 +
      ((2:ℝ)^(n+3)*((n:ℝ)+1))*((x^(n+1))⁻¹*y^2) := by
  have hx' : x^(n+3) ≤ (2:ℝ)^(n+3)*((n:ℝ)+1) :=
    (pow_le_pow_left₀ hx.le hx₂ _).trans (le_mul_of_one_le_right (by positivity) (by simp))
  have hw : x^2 ≤ ((2:ℝ)^(n+3)*((n:ℝ)+1))*(x^(n+1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx _),mul_comm,← pow_add]
    exact hx'
  linarith only [sq_nonneg (r*w-x*y), mul_le_mul_of_nonneg_right hw (sq_nonneg y)]

include P hT

theorem test_young (ht : 0 < t) (h₂ : ∀ u, height T C t u ≤ 2)
    {w : Profile n} (hw : Continuous w) (r : ℝ) :
    2*r*deriv (test T C w) t ≤ r^2 * mean (fun u => w u ^ 2) +
      (2:ℝ)^(n+3)*deriv (E C) t := by
  have hp := height_positive P T ht.le
  let V := fun u => height T C t u * (rate T C t u - E C t)
  let W := fun u => (height T C t u ^ (n+1))⁻¹ * (rate T C t u - E C t)^2
  have hc : Continuous (height T C t) := height_continuous T
  have hg := (rate_continuous P T hT ht.le).sub (continuous_const (y:=E C t))
  have hv : Continuous V := hc.mul hg
  have hW : Continuous W := ((hc.pow (n+1)).inv₀ (fun u =>
    (pow_pos (hp u) (n+1)).ne')).mul (hg.pow 2)
  have hl := (integrable_cont (dω n) (hw.mul hv)).const_mul (2*r)
  have hr := (integrable_cont (dω n) (hw.pow 2)).const_mul (r^2)
  have hk := (integrable_cont (dω n) hW).const_mul ((2:ℝ)^(n+3)*((n:ℝ)+1))
  have hi := integral_mono hl (hr.add hk) (fun u => young_weight n (hp u) (h₂ u)
      (w u) r (rate T C t u - E C t))
  simp only [Pi.add_apply] at hi
  rw [integral_add hr hk] at hi
  simp only [integral_const_mul] at hi
  rw [(test_derivative P T hT ht hw).deriv,(derivative_frame P T hT ht).deriv,
    mean,mean,mean,← mul_assoc (2^(n+3):ℝ),← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hi (Critical.mass_pos_one n).le

omit P hT in
private theorem test_endpoints {w : Profile n} (hw : Continuous w)
    (he : ∀ u, w u = height T C b u - height T C a u) :
    test T C w b - test T C w a = mean (fun u => w u ^ 2) := by
  have hi (s : ℝ) : Integrable (fun u => w u * height T C s u) (dω n) :=
    integrable_cont _ (hw.mul (height_continuous T))
  rw [test,test,mean,mean,mean,← sub_div,← integral_sub (hi b) (hi a)]
  apply congrArg (· / (dω n).real univ)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← mul_sub,← he,sq]

theorem displacement (ha : 0 < a) (hab : a < b)
    (hb : ∀ t ∈ Icc a b, ∀ u, height T C t u ∈ Icc (1/2) 2) :
    mean (fun u => (height T C b u - height T C a u)^2) ≤
      (2:ℝ)^(n+3)*(b-a)*(E C b - E C a) := by
  have hw : Continuous (fun u => height T C b u - height T C a u) :=
    (height_continuous T).sub (height_continuous T)
  refine test_short hab (test_endpoints T hw (fun _ => rfl)) ?_ ?_ ?_
  · exact fun t ht => (derivative P (ha.trans_le ht.1)).differentiableAt
  · exact fun t ht => (test_derivative P T hT (ha.trans_le ht.1) hw).differentiableAt
  · exact fun t ht r _ => test_young P T hT (ha.trans ht.1)
      (fun u => (hb t (Ioo_subset_Icc_self ht) u).2) hw r

theorem displacement_uniform (ha : 0 < a) (hab : a < b)
    (hb : ∀ t ∈ Icc a b, ∀ u, height T C t u ∈ Icc (1/2) 2)
    (hM : 0 < M) (hgap : ∀ t ∈ Ioo a b, 1 - E C t ≤ M*deriv (E C) t) :
    mean (fun u => (height T C b u - height T C a u)^2) ≤
      4*(2:ℝ)^(n+3)*M*(1 - E C a) := by
  have hw : Continuous (fun u => height T C b u - height T C a u) :=
    (height_continuous T).sub (height_continuous T)
  refine test_uniform hab (by positivity) ?_ (test_endpoints T hw (fun _ => rfl))
      ?_ ?_ ?_ ?_ hM hgap
  · exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (Critical.mass_pos_one n).le
  · exact fun t ht => (derivative P (ha.trans_le ht.1)).differentiableAt
  · exact fun t ht => (test_derivative P T hT (ha.trans_le ht.1) hw).differentiableAt
  · exact fun t ht r _ => test_young P T hT (ha.trans ht.1)
      (fun u => (hb t (Ioo_subset_Icc_self ht) u).2) hw r
  · exact fun t ht => le_one P (ha.le.trans ht.1)

end GaussFlow.Dissipation
