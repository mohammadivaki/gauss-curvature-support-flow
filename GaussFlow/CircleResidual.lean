import GaussFlow.CircleAction
import GaussFlow.AndrewsResidual

/-!
# From the angular action to the gradient inequality

The change in the action equals half the mass times the change
in the multiplier. The residual estimate contains a term linear
in the deficit. Since the exponent is less than one, we absorb
that term in a neighborhood of each stationary limit.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic UnifiedFlow GaussFlow.Shooting

namespace GaussFlow.Circle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000

variable {p c t a θ : ℝ} {g : Profile 1} {x : Spherical.Space 1} {z : ℝ → Spherical.Space 1}

theorem absorb {m M N d e : ℝ} (hm : 0 < m)
    (hd : 0 ≤ d) (hθ : θ < 1)
    (hl : (m*d)^θ ≤ M*(N*(d + e)))
    (hs : M*N*d^(1-θ) < m^θ / 2) :
    d^θ ≤ 2*M*N/m^θ * e := by
  have he : d^(1-θ) * d^θ = d := by
    rcases hd.eq_or_lt with rfl|hd
    · rw [Real.zero_rpow (sub_pos.mpr hθ).ne',zero_mul]
    rw [← Real.rpow_add hd,sub_add_cancel,Real.rpow_one]
  rw [Real.mul_rpow hm.le hd] at hl
  have h := mul_le_mul_of_nonneg_right hs.le (Real.rpow_nonneg hd θ)
  rw [mul_assoc (M*N),he] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
  linarith only [h,hl]

theorem multiplier_near
    (hlim : Tendsto (Image.eta 1 g z) atTop (𝓝 c))
    (hs : ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (z ∘ s) atTop (𝓝 x))
    (hθ : θ < 1) {m : ℝ} (hm : 0 < m) (A : ℝ) :
    ∃ U ∈ 𝓝 x, ∀ t, z t ∈ U →
      A * (c - Image.eta 1 g z t) ^ (1-θ) < m^θ / 2 := by
  let f (y : Spherical.Space 1) :=
    RadiiFlow.Orbit.volume (RadiiFlow.Orbit.Model 1 one_pos) y / Entropy.mass (dω 1) g
  have hc : Continuous f :=
    (continuousOn_univ.mp (RadiiFlow.Orbit.volume_cont _ univ)).div_const _
  obtain ⟨s,hτ,hx⟩ := hs
  have he : f x = c := tendsto_nhds_unique ((hc.tendsto x).comp hx) (hlim.comp hτ)
  have ht := ((tendsto_const_nhds (x := c)).sub (hc.tendsto x)).rpow_const
    (p := 1-θ) (Or.inr (sub_pos.mpr hθ).le)
  rw [he,sub_self,Real.zero_rpow (sub_pos.mpr hθ).ne'] at ht
  have hl := ht.const_mul A
  rw [mul_zero] at hl
  exact ⟨_,hl.eventually (gt_mem_nhds (half_pos (Real.rpow_pos_of_pos hm θ))),fun _ h => h⟩

end GaussFlow.Circle
