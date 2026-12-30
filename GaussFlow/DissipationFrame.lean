import GaussFlow.Dissipation
import GaussFlow.DissipationPolar

/-! # The volume derivative in a fixed special linear frame

The time variable fixes the polar volume. In each frame the angular
measure of the polar has mass one, and the mean of the centro-affine
rate with respect to this measure is E.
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
include P

omit P in
theorem rho_continuous (hn : 0 < n) : Continuous (rho z t) := by
  have hc : Continuous (supp z t) := (Spherical.Space.S n (z t)).continuous
  have hd : Continuous (dens n z t) := Orbit.density_cont (Orbit.Model n hn) (z t)
  exact (hc.pow _).mul hd

theorem height_positive (ht : 0 ≤ t) (u : Directions n) : 0 < height T C t u := by
  rw [height_eq P T ht]
  exact mul_pos (Transform.length_pos T u) (((P.flow.motion t ht).2 _).1)

include hT

theorem mean_frame (ht : 0 ≤ t) {g : ℝ → ℝ} (hg : Continuous g) :
    mean (fun u => (height T C t u ^ (n+1))⁻¹ * g (rate T C t u)) =
    mean (fun u => (supp z t u ^ (n+1))⁻¹ * g (rho z t u)) := by
  obtain ⟨B,hB,h,_⟩ := slice P ht
  simp_rw [rate_eq P T hT ht]
  rw [mean,mean]
  apply congrArg (· / (dω n).real univ)
  have he : height T C t = (Transform.body T B).h := by
    unfold height
    rw [← hB]
    rfl
  rw [he,← h]
  exact angular_frame T B hT (hg.comp (rho_continuous hn))

theorem weight_one (ht : 0 ≤ t) :
    mean (fun u => (height T C t u ^ (n+1))⁻¹) = 1 := by
  have hf := mean_frame P T hT ht (g:=fun _ => 1) continuous_const
  simp only [mul_one] at hf
  have he : RadiiFlow.Entropy.moment (dω n) (one n) (index n) (supp z t) =
      RadiiFlow.Entropy.mass (dω n) (one n) := P.flow.conserved ht
  rw [Critical.mass_one,RadiiFlow.Entropy.moment] at he
  have hp (u) : supp z t u ^ index n = (supp z t u ^ (n+1))⁻¹ := by
    rw [index,Real.rpow_neg (show 0 ≤ supp z t u from ((P.flow.motion t ht).2 u).1.le),Real.rpow_natCast]
  simp only [hp,one,div_one] at he
  rw [hf,mean,he,div_self (Critical.mass_pos_one n).ne']

theorem mean_rate (ht : 0 ≤ t) :
    mean (fun u => (height T C t u ^ (n+1))⁻¹ * rate T C t u) = E C t := by
  rw [mean_frame P T hT ht (g:=fun r => r) continuous_id,eq_eta P ht,Image.eta,Critical.mass_one,mean]
  apply congrArg (· / (dω n).real univ)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hp : 0 < supp z t u := ((P.flow.motion t ht).2 u).1
  change (supp z t u ^ (n+1))⁻¹ * (supp z t u ^ (n+2) * dens n z t u) = supp z t u * dens n z t u
  rw [pow_succ _ (n+1),mul_assoc,inv_mul_cancel_left₀ (pow_pos hp _).ne']

theorem derivative_frame (ht : 0 < t) :
    HasDerivAt (E C)
      (((n:ℝ)+1) * mean (fun u => (height T C t u ^ (n+1))⁻¹ * (rate T C t u - E C t)^2)) t := by
  rw [mean_frame P T hT ht.le (g:=fun r => (r - E C t)^2) (by fun_prop)]
  exact derivative P ht

end GaussFlow.Dissipation
