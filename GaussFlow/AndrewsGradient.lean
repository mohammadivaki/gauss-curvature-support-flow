import GaussFlow.CircleResidual
import GaussFlow.AndrewsLimit
import GaussFlow.Shooting

/-!
# The local gradient inequality at the stationary limits of the planar flow

We apply the inequality for the angular action near a stationary
support function. The conservation laws and the dissipation formula
then yield the estimate for the multiplier.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Motion RadiiFlow.Parabolic UnifiedFlow GaussFlow.Shooting

namespace GaussFlow.Andrews

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

theorem gradient (p : ℝ) (g : Profile 1) (Z : Surface 1) :
    Inequality p g Z := by
  intro φ s z _ _ _ F x c hx hlim hs
  let _ : Nonempty (Sphere 1) := directions_nonempty _
  have E := F.started.evolution
  have hc := E.contφ.comp Circle.continuous_u
  have hp (θ : ℝ) := E.posφ (Circle.u θ)
  have hw (θ : ℝ) : 0 < Circle.v x θ := hx.1 _
  obtain ⟨θ,hθ,M,hM,ε,hε,h⟩ :=
    Shooting.inequality hx.2.1 hc hp (Circle.smooth_v x) (Circle.v_periodic x) hw (Circle.stationary hx)
  obtain ⟨N,hN,hres⟩ := residual_estimate F c
  let m := Entropy.mass (dω 1) (restrictSphere φ) / 2
  have hm : 0 < m := half_pos (Entropy.mass_pos (dω 1) E.contφ E.posφ)
  obtain ⟨U,hU,hsmall⟩ := Circle.multiplier_near hlim hs hθ.2 hm (M*N)
  have hclose := Circle.close x hε
  refine ⟨θ,2*M*N/m^θ,hθ.1,hθ.2,by positivity,_,inter_mem hU hclose,?_⟩
  intro t ht hnear
  have he : Image.eta 1 (restrictSphere φ) z t ≤ c := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with r hr
    exact Image.eta_mono E ht.le (ht.le.trans hr) hr
  have hh := h (Circle.v (z t)) (Circle.smooth_v (z t)) (Circle.v_periodic _)
    (fun θ => ((E.motion t ht.le).2 (Circle.u θ)).1) (fun θ _ => hnear.2 θ)
  rw [Circle.action_gap E hx hlim hs ht.le] at hh
  have h₀ := hres t ht
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at h₀
  exact Circle.absorb hm (sub_nonneg.mpr he) hθ.2
    (hh.trans (mul_le_mul_of_nonneg_left h₀ hM.le)) (hsmall t hnear.1)

end GaussFlow.Andrews
