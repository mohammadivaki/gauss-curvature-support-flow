module
public import UnifiedFlow.ImagePassage
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-! # The cap estimate at the endpoint in Lemma 3.1 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}


private theorem cap_ray (r : ℝ) (u v : Sphere n)
    {t : ℝ} (ht : 0 < t)
    (h : t • u.val ∈ Metric.ball ((1/2:ℝ) • v.val) (r/16)) :
    t ∈ Ioo (1/2-r/16) (1/2+r/16) ∧ u ∈ Metric.ball v (r/4) := by
  have h₁ := (abs_norm_sub_norm_le (t • u.val) ((1/2:ℝ) • v.val)).trans_lt
    (show ‖t • u.val - (1/2:ℝ) • v.val‖ < r/16 by rwa [← dist_eq_norm])
  rw [norm_smul,norm_smul,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    mul_one,mul_one] at h₁
  refine ⟨⟨by linarith [(abs_lt.mp h₁).1], by linarith [(abs_lt.mp h₁).2]⟩,?_⟩
  have hu := dist_triangle ((1/2:ℝ) • u.val) (t • u.val) ((1/2:ℝ) • v.val)
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    dist_comm ((1/2:ℝ) • u.val) (t • u.val),dist_eq_norm (t • u.val) ((1/2:ℝ) • u.val),
    ← sub_smul,norm_smul,Real.norm_eq_abs,norm_eq_of_mem_sphere,mul_one] at hu
  rw [mem_ball,Subtype.dist_eq]
  linarith only [hu,h₁,mem_ball.mp h]

private def capVolume (n : ℕ) :=
  (1/16:ℝ)^n / 2 * volume.real (Metric.ball (0 : Ambient n) 1)

private theorem cap_volume_pos (n : ℕ) : 0 < capVolume n := by
  have hp : 0 < volume.real (Metric.ball (0 : Ambient n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold capVolume
  positivity

private theorem cap_estimate (hr : 0 < r) (hr' : r ≤ 1) (v : Sphere n) :
    capVolume n ≤ (dω n).real (Metric.ball v (r/4)) * (r^n)⁻¹ := by
  let B := Metric.ball ((1/2:ℝ) • v.val) (r/16)
  let A := Metric.ball v (r/4)
  let I := Ioo (1/2-r/16) (1/2+r/16)
  let f := B.indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  let F (u : Sphere n) := fun t : ℝ => t^n * f (t • u.val)
  have hn (u : Sphere n) : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) n) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hb (u : Sphere n) :
      (∫ t in Ioi (0 : ℝ), F u t) ≤ A.indicator (fun _ => r/8) u := by
    by_cases hu : u ∈ A
    · rw [indicator_of_mem hu]
      have hI : I ⊆ Ioi (0:ℝ) := fun t ht => show 0 < t by linarith [ht.1]
      have he : (∫ t in Ioi (0 : ℝ), I.indicator (fun _ => (1:ℝ)) t) = r/8 := by
        rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hI,
          setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rw [← he]
      have hint : Integrable (I.indicator (fun _ => (1:ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by
          exact (measure_Ioo_lt_top).ne))
      refine integral_mono_of_nonneg (hn u) hint.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      unfold F f
      by_cases hw : t • u.val ∈ B
      · have ht' := (cap_ray r u v ht hw).1
        rw [indicator_of_mem hw,indicator_of_mem (show t ∈ I from ht'),mul_one]
        exact pow_le_one₀ (le_of_lt ht) (by linarith [ht'.2])
      rw [indicator_of_notMem hw,mul_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [indicator_of_notMem hu]
      refine le_of_eq (setIntegral_eq_zero_of_forall_eq_zero ?_)
      intro t ht
      unfold F f
      rw [indicator_of_notMem (show t • u.val ∉ B from
        fun hw => hu (cap_ray r u v ht hw).2),mul_zero]
  have hv : volume.real B ≤ (dω n).real A * (r/8) := by
    have he := TauCeti.integral_eq_integral_toSphere_integral_Ioi f hi
    simp only [show Module.finrank ℝ (Ambient n) = n+1 by simp,Nat.add_sub_cancel,smul_eq_mul] at he
    have hu := integral_mono_of_nonneg (μ := dω n)
      (Eventually.of_forall fun u => integral_nonneg_of_ae (hn u))
      ((integrable_const _).indicator measurableSet_ball)
      (Eventually.of_forall hb)
    change (∫ u, ∫ t in Ioi (0 : ℝ), F u t ∂volume ∂dω n) ≤ _ at hu
    change (∫ x, f x) = (∫ u, ∫ t in Ioi (0 : ℝ), F u t ∂volume ∂dω n) at he
    rw [← he] at hu
    simpa only [f,A,B,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one] using hu
  unfold B at hv
  rw [Measure.real,Measure.addHaar_ball_of_pos _ _ (by positivity),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin] at hv
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r/8)
  unfold capVolume
  unfold A Measure.real at *
  convert hv using 1
  rw [pow_succ,show r/16 = r*(1/16) by ring,mul_pow]
  ring


private def kernel (r : ℝ) (v u : Sphere n) : ℝ :=
  ((r + dist u v) ^ n)⁻¹

private theorem kernel_cont {r : ℝ} (hr : 0 < r) (v : Sphere n) :
    Continuous (kernel r v) := by
  have hc : Continuous (fun u : Sphere n => r + dist u v) :=
    continuous_const.add (continuous_id.dist continuous_const)
  exact (hc.pow n).inv₀ (fun u => pow_ne_zero _ (by positivity : r + dist u v ≠ 0))

private theorem kernel_step (hn : 0 < n) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (v : Sphere n) :
    capVolume n + (∫ u, kernel r v u ∂dω n) ≤ ∫ u, kernel (r/4) v u ∂dω n := by
  let B := Metric.ball v (r/4)
  have hh : Integrable (B.indicator (fun _ => (r^n)⁻¹)) (dω n) :=
    (integrable_const _).indicator measurableSet_ball
  apply le_trans (add_le_add_left (cap_estimate hr hr₁ v) _)
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator measurableSet_ball,
    ← integral_add hh (int_of_cont (kernel_cont hr v))]
  refine integral_mono (hh.add (int_of_cont (kernel_cont hr v)))
    (int_of_cont (kernel_cont (by positivity) v)) fun u => ?_
  dsimp only [kernel]
  by_cases hu : u ∈ B
  · rw [indicator_of_mem hu]
    have h₁ : ((r + dist u v) ^ n)⁻¹ ≤ (r^n)⁻¹ := by
      gcongr
      exact le_add_of_nonneg_right dist_nonneg
    have h₂ : (r/4 + dist u v) ^ n ≤ (r/2)^n := by
      gcongr
      linarith [mem_ball.mp hu]
    apply le_trans (add_le_add_right h₁ _)
    rw [← two_mul,← div_eq_mul_inv,← one_div ((r / 4 + dist u v) ^ n),
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans (mul_le_mul_of_nonneg_left h₂ zero_le_two)
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  · rw [indicator_of_notMem hu,zero_add]
    gcongr
    linarith

/-- At the borderline exponent the integral gains a positive constant on
each change of scale. This also handles p = −n in Lemma 3.1. -/
private theorem kernel_unbounded (hn : 0 < n) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Sphere n, C < ∫ u, kernel r v u ∂dω n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C / capVolume n)
  have h (k : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ v : Sphere n, k * capVolume n ≤ ∫ u, kernel r v u ∂dω n := by
    induction k with
    | zero =>
      refine ⟨1,one_pos,le_rfl,fun v => ?_⟩
      rw [Nat.cast_zero,zero_mul]
      exact integral_nonneg (fun _ => by unfold kernel; positivity)
    | succ k ih =>
      obtain ⟨r,hr,hr₁,hv⟩ := ih
      refine ⟨r/4,by positivity,by linarith,fun v => ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (add_le_add_right (hv v) _).trans (kernel_step hn hr hr₁ v)
  obtain ⟨r,hr,_,hv⟩ := h m
  exact ⟨r,hr,fun v => ((div_lt_iff₀ (cap_volume_pos n)).mp hm).trans_le (hv v)⟩


/-- A common Lipschitz bound and a bound on the integral of the negative
sphere-dimensional power give a common positive lower bound. -/
theorem endpoint_lower (hn : 0 < n) {R : ℝ} (hR : 0 < R) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : Profile n, Continuous s → (∀ u, 0 < s u) →
      (∀ u v, s u - s v ≤ R * dist u v) →
      (∫ u, s u ^ (-(n:ℝ)) ∂dω n) ≤ C → ∀ u, r ≤ s u := by
  obtain ⟨r,hr,h⟩ := kernel_unbounded hn (R^n * C)
  refine ⟨R*r,mul_pos hR hr,?_⟩
  intro s hc hp hs hC v
  by_contra! hsmall
  have hi : Integrable (fun u => s u ^ (-(n:ℝ))) (dω n) :=
    int_of_cont (hc.rpow_const (fun u => Or.inl (hp u).ne'))
  apply (h v).not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_left hC (pow_nonneg hR.le n))
  rw [← integral_const_mul]
  refine integral_mono (int_of_cont (kernel_cont hr v)) (hi.const_mul _) (fun u => ?_)
  dsimp only [kernel]
  rw [Real.rpow_neg (hp u).le,Real.rpow_natCast,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (pow_pos (hp u) _),one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (hp u).le (by linarith [hs u v]) _

end GaussFlow.Entropy
