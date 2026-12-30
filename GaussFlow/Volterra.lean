import GaussFlow.Primitive

/-! # Invertibility of the linearized initial value problem

The weight exp(-kt) makes the Volterra integral operator a contraction. -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace GaussFlow.Shooting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Real

variable {k C : ℝ}

def weight (k : ℝ) : Y := ⟨fun s => exp (k*s.val),by fun_prop⟩
theorem cancel (k : ℝ) (f : Y) : weight (-k) * (weight k * f) = f := by
  ext s
  change exp (-k*s.val) * (exp (k*s.val) * f s) = f s
  rw [← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]

theorem exp_primitive (hk : 0 < k) (t : ℝ) :
    (∫ s in (0:ℝ)..t, exp (k*s)) ≤ exp (k*t)/k := by
  have hd (s : ℝ) : HasDerivAt (fun v => exp (k*v)/k) (exp (k*s)) s := by
    refine ((((hasDerivAt_id' s).const_mul k).exp).div_const k).congr_deriv ?_
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun s _ => hd s) ((show Continuous (fun t => exp (k*t)) by fun_prop).intervalIntegrable _ _)
  rw [h]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hk.le)

theorem weighted_integral (hk : 0 < k) (hC : 0 ≤ C) (f : Y)
    (hf : ∀ t : I, ‖f t‖ ≤ C * exp (k*t.val)) (t : I) :
    ‖J f t‖ ≤ C * (exp (k*t.val) / k) := by
  have hg : Continuous (fun s : ℝ => C * exp (k*s)) := by fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (f:=ext f)
    (g:=fun s => C * exp (k*s)) t.prop.1 (μ:=volume) (Eventually.of_forall fun s hs => by
      have hh : s ∈ I := ⟨hs.1.le,hs.2.trans t.prop.2⟩
      rw [ext,projIcc_of_mem _ hh]
      exact hf ⟨s,hh⟩) (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_primitive hk _) hC)

theorem weighted (hk : 0 < k) (g v : Y) (hg : 2*‖g‖ ≤ k*k) :
    ‖weight (-k) * J (g * J (weight k * v))‖ ≤ (1/2:ℝ)*‖v‖ := by
  have h₁ (x : I) : ‖J (weight k * v) x‖ ≤ ‖v‖ * (exp (k*x.val) / k) := by
    apply weighted_integral hk (norm_nonneg v)
    intro t
    change ‖exp (k*t.val) * v t‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm t) (exp_pos _).le
  have h₂ (x : I) : ‖g x * J (weight k * v) x‖ ≤ (‖g‖*‖v‖/k) * exp (k*x.val) := by
    rw [norm_mul]
    exact (mul_le_mul (g.norm_coe_le_norm x) (h₁ x) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by ring)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  have h₃ := weighted_integral hk (by positivity : 0 ≤ ‖g‖*‖v‖/k) (g * J (weight k * v)) h₂ t
  change ‖exp (-k*t.val) * J (g * J (weight k * v)) t‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _),neg_mul,Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
  rw [show (exp (k*t.val))⁻¹ * (‖g‖*‖v‖/k * (exp (k*t.val)/k)) =
    ‖g‖*‖v‖/(k*k) by field_simp]
  rw [div_le_iff₀ (by positivity : 0 < k*k)]
  nlinarith only [mul_le_mul_of_nonneg_right hg (norm_nonneg v)]

end GaussFlow.Shooting
