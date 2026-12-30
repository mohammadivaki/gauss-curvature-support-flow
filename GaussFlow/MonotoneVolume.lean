module
public import GaussFlow.MonotoneCenter
public import UnifiedFlow.ImageVariation
public import UnifiedFlow.Volume
public import ChristoffelMinkowski.SupportBody
public import PaperLib.Geometry.Convex.Blaschke

/-! # The volume and moment derivatives in Lemmas 5.2 and 5.3 -/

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

namespace Trajectory

open ChristoffelMinkowski.Introduction

/-- The denominator of the last two terms in Lemma 5.2. -/
def M (p : ℝ) (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (t : ℝ) :=
  moment (dω n) φ p (profile (K t))

/-- The integral of φ h^(2-p) divided by the square of the Gauss curvature. -/
def U (p : ℝ) (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n) (t : ℝ) :=
  RadiiFlow.Entropy.energy (dω n) φ p (profile (K t)) (S t)

/-- The time-dependent factor in the curvature image. -/
def multiplier (p : ℝ) (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (t : ℝ) :=
  ((n:ℝ)+1) * vol (K t) / M p φ K t

variable (F : Trajectory p φ D K S)
include F

theorem M_pos (ht : t ∈ D) : 0 < M p φ K t := by
  let : Nonempty (Sphere n) := directions_nonempty _
  exact moment_pos (dω n) F.weight F.pos (slice_cont F.flow.conth ht) (F.flow.posh t ht) p

theorem multiplier_pos (ht : t ∈ D) : 0 < multiplier p φ K t :=
  div_pos (mul_pos (by positivity) (F.volume_pos ht)) (F.M_pos ht)

theorem slice_integral (ht : t ∈ D) (f : C(Sphere n,ℝ)) :
    (∫ u, f u ∂ConvexBody.areaMeasure n (K t)) = ∫ u, f u * S t u ∂dω n := by
  obtain ⟨z,_,_,he⟩ := F.path
  obtain ⟨A,hA,hH,hS⟩ := support_of_profile ⟨z t,he t ht⟩
    (F.flow.posh t ht) (F.expands t ht).1
  have heq : supportBody A = K t :=
    ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr
      fun u => (supportBody_sphere A hA u).trans (congrFun hH u)
  rw [← heq,← hS]
  exact integral_areaMeasure A hA (le_refl n) f

theorem mixed_eq (ht : t ∈ D) :
    mixed (dω n) (profile (K t)) (S t) = ((n:ℝ)+1) * vol (K t) := by
  have he := F.slice_integral ht (WeakRescale.sh (K t))
  change (∫ u : Sphere n, (K t).innerSupportFun u.val ∂ConvexBody.areaMeasure n (K t)) =
      mixed (dω n) (profile (K t)) (S t) at he
  rw [← UnifiedFlow.Image.mix_self (K t),mix,he,mul_div_cancel₀ _ (by positivity)]

theorem volume_deriv (ht : t ∈ interior D) :
    HasDerivAt (fun s => vol (K s)) (U p φ K S t) t := by
  have h := sphere_variation F.dim le_rfl F.path F.flow
    (fun s hs => (F.expands s hs).1) t ht
  rw [F.flow.integral_rate (interior_subset ht),zero_mul,sub_zero] at h
  have h' := h.div_const ((n:ℝ)+1)
  rw [mul_div_cancel_left₀ _ (by positivity)] at h'
  apply h'.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
  change vol (K s) = mixed (dω n) (profile (K s)) (S s) / ((n:ℝ)+1)
  rw [F.mixed_eq hs,mul_div_cancel_left₀ _ (by positivity)]

theorem M_deriv (ht : t ∈ interior D) :
    HasDerivAt (M p φ K) (p * (((n:ℝ)+1) * vol (K t))) t := by
  have h := F.flow.diff_moment (μ := dω n) ht
  apply h.congr_deriv
  rw [zero_mul,sub_zero]
  exact congrArg (p * ·) (F.mixed_eq (interior_subset ht))

theorem multiplier_deriv (ht : t ∈ interior D) :
    HasDerivAt (multiplier p φ K)
      (multiplier p φ K t * (U p φ K S t / vol (K t) - p * multiplier p φ K t)) t := by
  have hv := F.volume_pos (interior_subset ht)
  have hm := F.M_pos (interior_subset ht)
  apply (((F.volume_deriv ht).const_mul ((n:ℝ)+1)).div (F.M_deriv ht) hm.ne').congr_deriv
  unfold multiplier
  field_simp

theorem holder (ht : t ∈ D) :
    (((n:ℝ)+1) * vol (K t))^2 ≤ U p φ K S t * M p φ K t := by
  let : Nonempty (Sphere n) := directions_nonempty _
  rw [← F.mixed_eq ht]
  exact sub_nonneg.mp (RadiiFlow.Entropy.gap_nonneg (μ := dω n)
    F.weight F.pos (slice_cont F.flow.conth ht) (F.flow.posh t ht) (slice_cont F.flow.contσ ht) p)

theorem holder_eq (ht : t ∈ D) :
    U p φ K S t * M p φ K t = (((n:ℝ)+1) * vol (K t))^2 ↔
      ∃ c : ℝ, ∀ u, φ u * profile (K t) u ^ (1-p) * S t u = c := by
  let : Nonempty (Sphere n) := directions_nonempty _
  rw [← F.mixed_eq ht,← sub_eq_zero]
  exact RadiiFlow.Entropy.gap_eq_zero_iff (μ := dω n)
    F.weight F.pos (slice_cont F.flow.conth ht) (F.flow.posh t ht) (slice_cont F.flow.contσ ht) p

end Trajectory
end GaussFlow.Entropy
