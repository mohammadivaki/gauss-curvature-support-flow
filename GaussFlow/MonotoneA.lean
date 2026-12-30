module
public import GaussFlow.MonotoneVolume

/-!
# Lemma 5.3 for A

The shifted support function equals h by Lemma 5.1. Without this
centering the speed still contains h^(2-p), and replacing h there
by the shifted support function changes the equation.

At p = 0 we distinguish the printed logarithmic entropy from the
one obtained by normalizing the mass of 1/φ.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}


/-- At p = 0 this is precisely the normalization needed in Definition 3.8. -/
def LogNormalization (p : ℝ) (φ : Profile n) : Prop :=
  p = 0 → mass (dω n) φ = ((n:ℝ)+1) * omega n

theorem LogNormalization.of_ne {p : ℝ} (hp : p ≠ 0) (φ : Profile n) : LogNormalization p φ :=
  fun h => (hp h).elim

theorem LogNormalization.one (p : ℝ) (n : ℕ) :
    LogNormalization p (fun _ : Sphere n => 1) := by
  intro _
  have h := CurvatureImageIterations.sphereMeasure_real_univ (Nat.succ_pos n)
  rw [Nat.cast_succ] at h
  rw [mass,integral_const,smul_eq_mul,div_one,mul_one]
  exact h

def invariantA (p : ℝ) (φ : Profile n) (J : ConvexBody (Ambient n)) :=
  if p = 0 then
    vol J * Real.exp (-((n:ℝ)+1) * logMoment (dω n) φ (shifted p φ J) / mass (dω n) φ)
  else vol J * moment (dω n) φ p (shifted p φ J) ^ (-((n:ℝ)+1) / p)

def invariantB (p : ℝ) (φ : Profile n) (J : ConvexBody (Ambient n)) :=
  invariantA p φ J * (vol J / vol (image p φ J)) ^ n

theorem invariantA_eq (h : LogNormalization p φ) : invariantA p φ = A p φ := by
  funext J
  unfold invariantA A
  split
  · next hp =>
      rw [h hp]
      congr 2
      have hw := omega_pos n
      field_simp
  · rfl

theorem invariantB_eq (h : LogNormalization p φ) : invariantB p φ = B p φ := by
  funext J
  rw [invariantB,B,invariantA_eq h]

namespace Trajectory

def rateA (p : ℝ) (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n) (t : ℝ) :=
  U p φ K S t / vol (K t) - ((n:ℝ)+1)^2 * vol (K t) / M p φ K t

variable (F : Trajectory p φ D K S)
include F

theorem invariantA_pos (ht : t ∈ D) (ha : Admissible p φ (K 0)) :
    0 < invariantA p φ (K t) := by
  have hm := shifted_moment_pos F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)
  have hv := F.volume_pos ht
  unfold invariantA
  split <;> positivity

theorem invariantA_cont (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    ContinuousOn (fun s => invariantA p φ (K s)) D := by
  have hv := UnifiedFlow.Image.continuous_vol.comp_continuousOn F.continuous
  by_cases hp : p = 0
  · have hL : ContinuousOn (fun s => logMoment (dω n) φ (shifted p φ (K s))) D :=
      (F.flow.cont_logMoment (μ := dω n)).congr fun s hs => by rw [F.shifted_eq ha hc hs]; rfl
    simp only [invariantA,ite_eq_left hp]
    exact hv.mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hL).div_const _))
  · rw [invariantA_eq (LogNormalization.of_ne hp φ)]
    exact (A_continuous p F.dim F.weight F.pos).comp F.continuous (F.maps ha)

theorem invariantA_deriv (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ interior D) : HasDerivAt (fun s => invariantA p φ (K s))
      (invariantA p φ (K t) * rateA p φ K S t) t := by
  have hu := interior_subset ht
  have hv := F.volume_pos hu
  have hm := F.M_pos hu
  have hD := mem_interior_iff_mem_nhds.mp ht
  by_cases hp : p = 0
  · subst p
    have dh := F.flow.diff_logMoment (μ := dω n) ht
    rw [zero_mul,sub_zero] at dh
    have h := (F.volume_deriv ht).mul (((dh.const_mul (-((n:ℝ)+1))).div_const
      (mass (dω n) φ)).exp)
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) ?_
    · change U 0 φ K S t * Real.exp _ + vol (K t) *
        (Real.exp _ * (-((n:ℝ)+1) * mixed (dω n) (profile (K t)) (S t) / mass (dω n) φ)) = _
      rw [invariantA,ite_eq_left rfl,F.shifted_eq ha hc hu,F.mixed_eq hu,rateA,M,moment_zero]
      unfold M at hm
      rw [moment_zero] at hm
      unfold supports
      field_simp
      ring
    · filter_upwards [hD] with s hs
      rw [invariantA,ite_eq_left rfl,F.shifted_eq ha hc hs]
      rfl
  · have h := (F.volume_deriv ht).mul ((F.M_deriv ht).rpow_const
      (p := -((n:ℝ)+1)/p) (Or.inl hm.ne'))
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) ?_
    · rw [invariantA,ite_eq_right hp,F.shifted_eq ha hc hu,rateA,Real.rpow_sub_one hm.ne']
      unfold M at *
      field_simp
      ring
    · filter_upwards [hD] with s hs
      rw [invariantA,ite_eq_right hp,F.shifted_eq ha hc hs]
      rfl

theorem rateA_eq (ht : t ∈ D) : rateA p φ K S t =
    (U p φ K S t * M p φ K t - (((n:ℝ)+1) * vol (K t))^2) / (vol (K t) * M p φ K t) := by
  have hv := F.volume_pos ht
  have hm := F.M_pos ht
  unfold rateA
  field_simp

theorem rateA_nonneg (ht : t ∈ D) : 0 ≤ rateA p φ K S t := by
  rw [F.rateA_eq ht]
  exact div_nonneg (sub_nonneg.mpr (F.holder ht)) (mul_pos (F.volume_pos ht) (F.M_pos ht)).le

theorem invariantA_nonneg (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ interior D) : 0 ≤ deriv (fun s => invariantA p φ (K s)) t := by
  rw [(F.invariantA_deriv ha hc ht).deriv]
  exact mul_nonneg (F.invariantA_pos (interior_subset ht) ha).le (F.rateA_nonneg (interior_subset ht))

theorem invariantA_monotone (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    MonotoneOn (fun s => invariantA p φ (K s)) D :=
  monotoneOn_of_deriv_nonneg F.interval (F.invariantA_cont ha hc)
    (fun _ hs => (F.invariantA_deriv ha hc hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => F.invariantA_nonneg ha hc hs)

theorem invariantA_eq_zero (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ interior D) :
    deriv (fun s => invariantA p φ (K s)) t = 0 ↔
      ∃ c : ℝ, ∀ u, φ u * profile (K t) u ^ (1-p) * S t u = c := by
  have hu := interior_subset ht
  rw [(F.invariantA_deriv ha hc ht).deriv,mul_eq_zero,
    or_iff_right (F.invariantA_pos hu ha).ne',F.rateA_eq hu,div_eq_zero_iff,
    or_iff_left (mul_pos (F.volume_pos hu) (F.M_pos hu)).ne',sub_eq_zero,F.holder_eq hu]

/-- Lemma 5.3 for Definition 3.8, under the centering and the logarithmic
normalization above. -/
theorem lemma_5_3_A (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (h : LogNormalization p φ) :
    MonotoneOn (fun s => A p φ (K s)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => A p φ (K s)) t := by
  rw [← invariantA_eq h]
  exact ⟨F.invariantA_monotone ha hc,fun _ ht => F.invariantA_nonneg ha hc ht⟩

end Trajectory
end GaussFlow.Entropy
