import UnifiedFlow.Balls
import UnifiedFlow.Volume
import RadiiFlow.EntropyWeight
import CurvatureImageIterations.ConvexGeometry.VolumeAndBlaschke

/-!
# The logarithmic entropy in Definition 3.8

The printed denominator gives a scale invariant quantity precisely
when the mass of 1/φ is the area of the sphere. With a constant weight
equal to 1/2, even a family of expanding disks disproves the unrestricted
monotonicity assertion. A positive constant multiple of the weight
changes only the time parameter in (1.2).
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow

namespace GaussFlow.Logarithmic
open Real

variable {n : ℕ} {p a b : ℝ} {φ h : Profile n}

/-- The printed logarithmic entropy when the entropy point is the origin. -/
def printed (n : ℕ) (φ h : Profile n) (v : ℝ) :=
  v * exp (-logMoment (dω n) φ h / UnifiedFlow.ball n)

/-- Equivalently, use the weight with normalized reciprocal integral. -/
def invariant (n : ℕ) (φ h : Profile n) (v : ℝ) :=
  v * exp (-((n:ℝ)+1) * logMoment (dω n) φ h / mass (dω n) φ)

theorem sphere_mass (n : ℕ) :
    (dω n).real univ = ((n:ℝ)+1) * UnifiedFlow.ball n := by
  have h := CurvatureImageIterations.sphereMeasure_real_univ (Nat.succ_pos n)
  rw [Nat.cast_succ] at h
  exact h

theorem normalized (hg : Continuous φ) (hp : ∀ u, 0 < φ u) (h : Profile n) (v : ℝ) :
    printed n (unitWeight φ) h v = invariant n φ h v := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hv := UnifiedFlow.ball_pos n
  have hm := mass_pos (dω n) hg hp
  have ht : logMoment (dω n) (unitWeight φ) h =
      logMoment (dω n) φ h / (mass (dω n) φ / (dω n).real univ) := by
    unfold logMoment unitWeight
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [div_div,mul_comm (φ u)]
  unfold printed invariant
  rw [ht,sphere_mass]
  congr 2
  field_simp

theorem dilation (hg : Continuous φ) (hp : ∀ u, 0 < φ u) (hh : Continuous h)
    (h₀ : ∀ u, 0 < h u) (ha : 0 < a) (v : ℝ) :
    invariant n φ (fun u => a * h u) (a^(n+1)*v) = invariant n φ h v := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) hg hp
  unfold invariant
  rw [logMoment_mul hg hp hh h₀ ha,
    show -((n:ℝ)+1)*(log a * mass (dω n) φ + logMoment (dω n) φ h) / mass (dω n) φ =
      -((n:ℝ)+1)*logMoment (dω n) φ h / mass (dω n) φ -
        ((n+1:ℕ):ℝ)*log a by push_cast; field_simp; ring,
    exp_sub,exp_natCast_mul,exp_log ha]
  field_simp

theorem time_change {D : Set ℝ} {H S : ℝ → Profile n} (c : ℝ)
    (F : ExpandsOn n p φ D H S) :
    ExpandsOn n p (fun u => c * φ u) ((fun t => c*t) ⁻¹' D)
      (fun t => H (c*t)) (fun t => S (c*t)) := by
  intro t ht
  obtain ⟨hd,hv⟩ := F (c*t) ht
  refine ⟨hd,fun u => ⟨(hv u).1,?_⟩⟩
  have he : HasDerivWithinAt (fun s => c*s) c ((fun s => c*s) ⁻¹' D) t := by
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt
  have hh := (hv u).2.comp t he (fun _ hs => hs)
  apply hh.congr_deriv
  unfold RadiiFlow.speed
  ring

theorem disk (hr : 0 < a) :
    printed 1 (fun _ => 1/2) (fun _ => a) (a^2 * UnifiedFlow.ball 1) =
      UnifiedFlow.ball 1 / a^2 := by
  have hb := UnifiedFlow.ball_pos 1
  unfold printed logMoment
  rw [integral_const,smul_eq_mul,sphere_mass]
  rw [show -(((↑(1:ℕ):ℝ)+1) * UnifiedFlow.ball 1 * (log a / (1 / 2))) / UnifiedFlow.ball 1 =
      -((4:ℕ) * log a) by push_cast; field_simp; ring,exp_neg,exp_natCast_mul,exp_log hr]
  field_simp

/-- An actual solution of (1.2) with the opposite strict inequality. -/
theorem counterexample :
    ∃ r : ℝ → ℝ, r 0 = 1 ∧
      ExpandsOn 1 0 (fun _ : Sphere 1 => 1/2) (Icc 0 (1/2))
        (fun t _ => r t) (fun t _ => r t ^ 1) ∧
      StrictAntiOn (fun t => printed 1 (fun _ => 1/2) (fun _ => r t)
        (r t ^ 2 * UnifiedFlow.ball 1)) (Icc 0 (1/2)) := by
  let r := UnifiedFlow.radius (-2) 1 (1/2)
  have he (t : ℝ) (ht : t ∈ Icc 0 (1/2:ℝ)) :
      0 < (1:ℝ)^(-2:ℝ) + t * (-2) * (1/2) := by
    rw [one_rpow]
    linarith [ht.2]
  have hr t ht : 0 < r t := radius_pos one_pos (he t ht)
  have hmono : StrictMonoOn r (Icc 0 (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (radius_cont one_pos he)
    intro t ht
    have hh := interior_subset ht
    rw [show deriv r t = _ from (radius_deriv one_pos (he t hh)).deriv]
    exact mul_pos (by norm_num) (rpow_pos_of_pos (hr t hh) _)
  refine ⟨r,radius_zero one_pos,round_flow one_pos he (by norm_num),?_⟩
  intro t ht u hu htu
  dsimp only
  rw [disk (hr t ht),disk (hr u hu)]
  exact div_lt_div_of_pos_left (UnifiedFlow.ball_pos 1) (sq_pos_of_pos (hr t ht))
    (pow_lt_pow_left₀ (hmono ht hu htu) (hr t ht).le (by decide))

end GaussFlow.Logarithmic
