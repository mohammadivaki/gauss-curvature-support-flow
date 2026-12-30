import GaussFlow.HarnackBarrier

/-!
# The endpoint Harnack estimate for (1.5)

Write N = n+1 for the ambient dimension. The speed is q = K*/(h*)^N.
The exponent (N−1)/N is the limit in Ivaki [27, Lemma 15] as the
flow parameter tends to infinity. In the plane it equals 1/2, as in
[29, Lemma 6.1]. We integrate the estimate on [t/2,t].
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


open Spherical.Space Real
variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    {t a : ℝ}

include hf

theorem speed_derivative (ht : t ∈ interior D) (u : Directions n) :
    HasDerivAt (fun s => speed P s u) (speed P t u * Q P t u) t := by
  have H := has_dt (g:=P.w) ((smooth_dt (P.smooth_b ht u)).differentiableAt (by simp))
  have he : speed P t u * Q P t u = -dt P.w t u.val := by
    rw [speed, ← Trace.speed_eq P u hf ht, Q, neg_mul,
      mul_div_cancel₀ _ (negative P hf ht u).ne]
  rw [he]
  exact H.neg.congr_of_eventuallyEq
    ((isOpen_interior.eventually_mem ht).mono fun _ hs => (Trace.speed_eq P u hf hs).symm)

theorem weighted_derivative (ht : 0 < t) (hD : Ioc 0 t ⊆ interior D) (u : Directions n) :
    ∃ r : ℝ, HasDerivAt (fun s => s^(alpha n) * speed P s u) r t ∧ 0 ≤ r := by
  have hd := ((hasDerivAt_id' t).rpow_const (p:=alpha n) (Or.inl ht.ne')).fun_mul
    (speed_derivative P hf (hD ⟨ht,le_rfl⟩) u)
  have he : 0 ≤ alpha n + t * Q P t u := by linarith only [lower P hf ht hD u]
  refine ⟨_,hd,?_⟩
  rw [Real.rpow_sub_one ht.ne']
  have h := mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le (alpha n))
    (speed_pos P t u).le) he
  field_simp
  linarith only [h]

/-- At each fixed normal the weighted contracting speed is nondecreasing. -/
theorem monotonicity (hD : Ioc 0 t ⊆ interior D) (u : Directions n) :
    MonotoneOn (fun s => s ^ (alpha n) * speed P s u) (Ioc 0 t) := by
  have hd (s) (hs : s ∈ Ioc 0 t) := weighted_derivative P hf hs.1
    (Ioc_subset_Ioc_right hs.2 |>.trans hD) u
  refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    (fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
  intro s hs
  obtain ⟨r,hr,h⟩ := hd _ (interior_subset hs)
  rw [hr.deriv]
  exact h

theorem late_speed (ht : 0 < t) (hD : Ioc 0 t ⊆ interior D) (u : Directions n)
    (ha : a ∈ Icc (t/2) t) : speed P a u ≤ 2 * speed P t u := by
  have ha' : 0 < a := (half_pos ht).trans_le ha.1
  have hs : t ^ alpha n ≤ a ^ alpha n * 2 := by
    have hh := Real.rpow_le_rpow ht.le (show t ≤ a*2 by linarith [ha.1]) (alpha_nonneg n)
    rw [Real.mul_rpow ha'.le (by norm_num)] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha'.le _))
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (alpha_lt_one n).le).trans_eq (Real.rpow_one _)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ha' (alpha n))
  rw [← mul_assoc]
  exact (monotonicity P hf hD u ⟨ha',ha.2⟩ ⟨ht,le_rfl⟩ ha.2).trans
    (mul_le_mul_of_nonneg_right hs (speed_pos P t u).le)

/-- The support loss on the last half of the interval controls the
speed at its right endpoint. -/
theorem integrated (ht : 0 < t) (hD : Ioc 0 t ⊆ interior D) (u : Directions n) :
    (P.star (t/2) u - P.star t u) / t ≤ (P.star t u ^ (n + 1) * P.density t u)⁻¹ := by
  have ht' : t/2 ≤ t := half_le_self ht.le
  have hI : uIcc (t/2) t ⊆ interior D := by
    rw [uIcc_of_le ht']
    exact fun s hs => hD ⟨(half_pos ht).trans_le hs.1,hs.2⟩
  have hc : ContinuousOn (fun s => speed P s u) (uIcc (t/2) t) :=
    fun s hs => (speed_derivative P hf (hI hs) u).continuousAt.continuousWithinAt
  have hs (s) (ha : s ∈ uIcc (t/2) t) :
      HasDerivAt (fun r => -P.star r u) (speed P s u) s := by
    rw [speed, ← Trace.speed_eq P u hf (hI ha)]
    exact (has_dt (g:=P.b) ((P.smooth_b (hI ha) u).differentiableAt (by simp))).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hs hc.intervalIntegrable
  have hb := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ht'
    hc.intervalIntegrable (intervalIntegrable_const (c:=2 * speed P t u))
    (fun s ha => late_speed P hf ht hD u ha)
  rw [he,intervalIntegral.integral_const,smul_eq_mul] at hb
  change _ ≤ speed P t u
  rw [div_le_iff₀ ht]
  linarith only [hb]

end GaussFlow.Harnack

