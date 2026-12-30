module

public import GaussFlow.CircleIntegral
public import UnifiedFlow.ImageFlowBasic

/-!
# The angular equations for the normalized flow and its stationary limits

The function v is the support function in the angular coordinate.
Its first derivative is the ambient differential applied to the
unit tangent. We write the flow and the stationary equation with
the same density v″ + v.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow.Circle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {p c t : ℝ} {g : Profile 1} {x : Spherical.Space 1} {z : ℝ → Spherical.Space 1}

def v (x : Spherical.Space 1) := Spherical.Space.S 1 x ∘ u

theorem smooth_v (x : Spherical.Space 1) : ContDiff ℝ ∞ (v x) := by
  have he : v x = Spherical.extend (Spherical.Space.S 1 x) ∘ (fun t => (u t).val) :=
    funext fun _ => (Spherical.extend_dir _ _).symm
  rw [he,contDiff_iff_contDiffAt]
  intro t
  exact (Spherical.Space.smooth x (u t)).comp t smooth_u.contDiffAt

theorem dv (x : Spherical.Space 1) (t : ℝ) :
    HasDerivAt (v x) (Spherical.Space.first 1 x (u t) (tangent t).val) t := by
  have he : v x = Spherical.extend (Spherical.Space.S 1 x) ∘ (fun t => (u t).val) :=
    funext fun _ => (Spherical.extend_dir _ _).symm
  rw [he,Spherical.Space.first_apply]
  exact ((Spherical.Space.smooth x (u t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t (du t)

theorem v_periodic (x : Spherical.Space 1) : Function.Periodic (v x) (2*π) :=
  value_periodic _

theorem dv_periodic (x : Spherical.Space 1) : Function.Periodic (deriv (v x)) (2*π) :=
  deriv_periodic _

theorem half_periodic {f : Profile 1} (h : ∀ w : Sphere 1, f (-w) = f w) :
    Function.Periodic (f ∘ u) π := by
  intro t
  rw [Function.comp_apply,Function.comp_apply,show u (t+π) = -u t from
    Subtype.ext (antipodal t),h]

theorem double_periodic : Function.Periodic (fun t => u (2*t)) π := by
  intro t
  change u (2 * (t + π)) = u (2*t)
  rw [mul_add]
  exact periodic _

theorem double_derivative (t : ℝ) :
    HasDerivAt (fun x => (u (2*x)).val) ((2:ℝ) • (tangent (2*t)).val) t := by
  simpa only [mul_one,Function.comp_def] using
    (du (2*t)).scomp t ((hasDerivAt_id' t).const_mul 2)

theorem stationary (h : Soliton 1 p g (Spherical.Space.S 1 x) c) (θ : ℝ) :
    deriv (deriv (v x)) θ + v x θ = c * (v x θ)^(p-1) / g (u θ) := by
  obtain ⟨hp,hc,S,hd,hr⟩ := h
  have hh : 0 < v x θ := hp _
  have H := hr (u θ)
  change g (u θ) * (v x θ) ^ (1-p) * S (u θ) = c at H
  have hg : g (u θ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_mul] at H
    exact hc.ne H
  have he : deriv (deriv (v x)) θ + v x θ = S (u θ) := ode hd θ
  rw [he,eq_div_iff hg,← H,mul_right_comm,mul_assoc (g (u θ)),← Real.rpow_add hh,
    show 1 - p + (p - 1) = 0 by ring,Real.rpow_zero]
  ring

theorem flow_radius (F : RadiiFlow.Orbit.Evolution one_pos p g z) (ht : 0 ≤ t) (θ : ℝ) :
    deriv (deriv (v (z t))) θ + v (z t) θ = dens 1 z t (u θ) :=
  ode (F.motion t ht).1 θ

theorem flow (F : RadiiFlow.Orbit.Evolution one_pos p g z) (ht : 0 < t) (θ : ℝ) :
    HasDerivAt (fun s => v (z s) θ)
      (g (u θ) * (v (z t) θ)^(2-p) * (deriv (deriv (v (z t))) θ + v (z t) θ) -
        v (z t) θ * Image.eta 1 g z t) t := by
  rw [flow_radius F ht.le]
  exact (((F.motion t ht.le).2 (u θ)).2).hasDerivAt (Ici_mem_nhds ht)

end GaussFlow.Circle
