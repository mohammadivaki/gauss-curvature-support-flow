module
public import GaussFlow.MonotoneDensity

/-! # Lemma 5.2 in the time variable of (1.2) -/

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

variable (F : Trajectory p φ D K S)
include F

theorem image_full (ha : Admissible p φ (K 0)) (ht : t ∈ D) :
    (interior (image p φ (K t) : Set (Ambient n))).Nonempty :=
  (image_spec F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)).full

theorem image_pos (ha : Admissible p φ (K 0)) (ht : t ∈ D) :
    0 < vol (image p φ (K t)) :=
  UnifiedFlow.Image.vol_pos (F.image_full ha ht)

/-- First equality in the proof of Lemma 5.2. The first variation of
volume follows from Minkowski's inequality in `UnifiedFlow.Image.variation`. -/
theorem first_variation (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ interior D) :
    HasDerivAt (fun s => vol (image p φ (K s)))
      ((∫ u, profile (image p φ (K t)) u * F.rateArea t u ∂dω n) / (n:ℝ)) t := by
  have he := mem_interior_iff_mem_nhds.mp ht
  exact UnifiedFlow.Image.variation F.dim ((F.image_cont ha).continuousAt he)
    (Filter.eventually_of_mem he fun _ h => F.image_full ha h)
    (Filter.eventually_of_mem he fun _ h => F.area_pos h)
    (Filter.eventually_of_mem he fun _ h => F.image_area ha hc h) (F.area_deriv ht)

theorem rate_integral (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ D) (J : ConvexBody (Ambient n)) :
    (∫ u, profile J u * F.rateArea t u ∂dω n) =
      (U p φ K S t / vol (K t) - p * multiplier p φ K t)
        * (((n:ℝ)+1) * mix (image p φ (K t)) J) +
      (p-1)*multiplier p φ K t * (((n:ℝ)+1) * mix (K t) J) := by
  have hcJ : Continuous (profile J) := Convex.continuous_innerSupportFun_sphere J
  have hi : Integrable (fun u : Sphere n => J.innerSupportFun u.val * F.area t u) (dω n) :=
    int_of_cont (hcJ.mul (F.area t).continuous)
  have hi' : Integrable (fun u => profile J u * S t u) (dω n) :=
    int_of_cont (hcJ.mul (slice_cont F.flow.contσ ht))
  have he := F.slice_integral ht (WeakRescale.sh J)
  change (∫ u : Sphere n, J.innerSupportFun u.val ∂ConvexBody.areaMeasure n (K t)) =
      ∫ u, profile J u * S t u ∂dω n at he
  rw [UnifiedFlow.Image.mix_integral J (F.area_pos ht) (F.image_area ha hc ht),mix,he,
    mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity),
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hi'.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [F.rateArea_apply ht]
  unfold profile
  ring

/-- Lemma 5.2. This single formula covers the unweighted, weighted and
origin-symmetric cases. The centering in the last case is `even_center`. -/
theorem lemma_5_2 (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ interior D) :
    HasDerivAt (fun s => vol (image p φ (K s)))
      ((((n:ℝ)+1)/n) * (vol (image p φ (K t)) / vol (K t)) * U p φ K S t
        - (1-p)*((n:ℝ)+1)^2/n * (vol (K t)*mix (K t) (image p φ (K t)) / M p φ K t)
        - ((n:ℝ)+1)^2*p/n * (vol (K t)*vol (image p φ (K t)) / M p φ K t)) t := by
  apply (F.first_variation ha hc ht).congr_deriv
  rw [F.rate_integral ha hc (interior_subset ht),UnifiedFlow.Image.mix_self]
  unfold multiplier
  ring

end Trajectory
end GaussFlow.Entropy
