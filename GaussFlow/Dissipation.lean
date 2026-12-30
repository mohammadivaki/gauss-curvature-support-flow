import GaussFlow.CriticalLimit
import GaussFlow.Logarithmic
import GaussFlow.TransformFlow

/-! # The volume derivative in the normalization of §8.2

The polar volume equals the volume of the unit ball. Write E for the
ratio of the volume to that of the ball. The normalized velocity of
the support function is h(ρ − E). The entropy identity expresses the
derivative of E as a weighted square.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open UnifiedFlow
open CurvatureImageIterations (linearImage)
open GaussFlow.Critical (one index)

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ}

def E (C : ℝ → ConvexBody (Ambient n)) (t : ℝ) :=
  Image.vol (C t) / UnifiedFlow.ball n

def mean (f : Profile n) := (∫ u, f u ∂dω n) / (dω n).real univ

def rho (z : ℝ → Spherical.Space n) (t : ℝ) (u : Directions n) :=
  supp z t u ^ (n+2) * dens n z t u

def height (T : Ambient n ≃ₗ[ℝ] Ambient n) (C : ℝ → ConvexBody (Ambient n)) (t : ℝ)
    (u : Directions n) := (linearImage T.toLinearMap (C t)).innerSupportFun u.val

def rate (T : Ambient n ≃ₗ[ℝ] Ambient n) (C : ℝ → ConvexBody (Ambient n)) (t : ℝ)
    (u : Directions n) :=
  height T C t u ^ (n+2) * ((linearImage T.toLinearMap (C t)).gaussCurvature u)⁻¹

variable {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n} {t : ℝ}
    (P : Image.Family hn (index n) (one n) z C L)
include P

theorem eq_eta (ht : 0 ≤ t) : E C t = Image.eta n (one n) z t := by
  rw [Image.eta_volume P.flow ht (P.support _ ht),Critical.mass_one,Logarithmic.sphere_mass,
    mul_div_mul_left _ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  rfl

theorem positive (ht : 0 ≤ t) : 0 < E C t := by
  rw [eq_eta P ht]
  exact Image.eta_pos P.flow ht

theorem monotone : MonotoneOn (E C) (Ici 0) := by
  intro t ht s hs hts
  rw [eq_eta P ht,eq_eta P hs]
  exact Image.eta_mono P.flow ht hs hts

theorem tendsto_one : Tendsto (E C) atTop (𝓝 1) := by
  have H := (Critical.product_limit P).1.div_const (UnifiedFlow.ball n)
  rw [div_self (UnifiedFlow.ball_pos n).ne'] at H
  exact H

theorem le_one (ht : 0 ≤ t) : E C t ≤ 1 := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_one P)
  filter_upwards [eventually_ge_atTop t] with s hs using monotone P ht (ht.trans hs) hs

theorem support_derivative (ht : 0 < t) (u : Directions n) :
    HasDerivAt (fun s => supp z s u) (supp z t u * (rho z t u - E C t)) t := by
  apply ((((P.flow.motion t ht.le).2 u).2).hasDerivAt (Ici_mem_nhds ht)).congr_deriv
  rw [eq_eta P ht.le]
  change RadiiFlow.speed (index n) 1 (supp z t u) (dens n z t u) -
    supp z t u * Image.eta n (one n) z t = _
  rw [RadiiFlow.speed,show 2 - index n = ((↑((n+2)+1)):ℝ) by
    unfold index; push_cast; ring,Real.rpow_natCast,pow_succ,rho]
  ring

theorem derivative (ht : 0 < t) :
    HasDerivAt (E C)
      (((n:ℝ)+1) * mean (fun u => (supp z t u ^ (n+1))⁻¹ * (rho z t u - E C t)^2)) t := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have h := Image.eta_deriv P.flow ht
  have hc : Continuous (supp z t) := (Spherical.Space.S n (z t)).continuous
  have hd : Continuous (dens n z t) := Orbit.density_cont (Orbit.Model n hn) (z t)
  have he : RadiiFlow.Entropy.moment (dω n) (one n) (index n) (supp z t) =
      RadiiFlow.Entropy.mass (dω n) (one n) := P.flow.conserved ht.le
  rw [RadiiFlow.Entropy.gap_identity P.flow.contφ P.flow.posφ hc
    (fun u => ((P.flow.motion t ht.le).2 u).1) hd,he] at h
  have hm := Critical.mass_pos_one n
  have hi : E C =ᶠ[𝓝 t] Image.eta n (one n) z := by
    filter_upwards [Ici_mem_nhds ht] with r hr using eq_eta P hr
  apply (h.congr_of_eventuallyEq hi).congr_deriv
  rw [eq_eta P ht.le,Image.eta,mean,← Critical.mass_one]
  have hp (u) : supp z t u ^ index n = (supp z t u ^ (n+1))⁻¹ := by
    rw [index,Real.rpow_neg (show 0 ≤ supp z t u from ((P.flow.motion t ht.le).2 u).1.le),Real.rpow_natCast]
  simp only [hp,show 1 - index n = (↑(n+2:ℕ):ℝ) by unfold index; push_cast; ring,
    Real.rpow_natCast,show ∀ u, one n u = 1 from fun _ => rfl,one_mul,div_one,rho]
  rw [Critical.mass_one]
  generalize (dω n).real univ = w at hm ⊢
  rw [mul_left_comm,mul_div_cancel_left₀ _ hm.ne',mul_div_assoc]

theorem slice (ht : 0 ≤ t) :
    ∃ B : Polar.Body n, B.K = C t ∧ B.h = supp z t ∧ B.S = dens n z t := by
  obtain ⟨K,h₀,hs,h⟩ := Rigidity.body_of_density ⟨z t,rfl⟩
    (fun u => ((P.flow.motion t ht).2 u).1) (P.flow.motion t ht).1
  let B : Polar.Body n := ⟨K,hn,h₀,hs⟩
  have he : WeakRescale.sh K = WeakRescale.sh (C t) :=
    ContinuousMap.ext fun u => (h u).1.trans (P.support _ ht u).symm
  refine ⟨B,dist_eq_zero.mp ?_,funext fun u => (h u).1,funext fun u => ?_⟩
  · rw [← WeakRescale.metric]
    exact dist_eq_zero.mpr he
  change (K.gaussCurvature u)⁻¹ = (Orbit.density (Orbit.Model n hn) (z t)) u
  rw [(h u).2,inv_inv]

theorem height_eq (T : Ambient n ≃ₗ[ℝ] Ambient n) (ht : 0 ≤ t) (u : Directions n) :
    height T C t u = ‖Transform.transpose T u.val‖ * supp z t (Transform.direction T u) := by
  obtain ⟨B,hB,h,_⟩ := slice P ht
  rw [height,← hB,← h]
  exact Transform.height T B u

theorem rate_eq (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)
    (ht : 0 ≤ t) (u : Directions n) :
    rate T C t u = rho z t (Transform.direction T u) := by
  obtain ⟨B,hB,h,d⟩ := slice P ht
  rw [rate,height,← hB,rho,← h,← d]
  exact Transform.centroaffine T B u hT

theorem height_derivative (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)
    (ht : 0 < t) (u : Directions n) :
    HasDerivAt (fun s => height T C s u) (height T C t u * (rate T C t u - E C t)) t := by
  rw [height_eq P T ht.le,rate_eq P T hT ht.le,mul_assoc]
  apply ((support_derivative P ht (Transform.direction T u)).const_mul _).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds ht] with r hr using height_eq P T hr u

end GaussFlow.Dissipation
