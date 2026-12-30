import GaussFlow.PinchingStability
import GaussFlow.WindowFinal

/-!
# From near equality to estimates on a common time interval

Choose the radii once, as in [27, (3.1)]. At every sufficiently late
time the volume product gives these two ball barriers after an SL map.
Keep this same map throughout the comparison interval. We work on the
expanding side of the polar correspondence, so the common interval
starts at zero and the estimates are taken at its right endpoint.
-/
noncomputable section

open Set Metric Filter Topology ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
open CurvatureImageIterations (linearImage unitBall supportOnSphere_unitBall
  supportOnSphere_eq_innerSupportFun)
open RadiiFlow.Parabolic

namespace GaussFlow.Window

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D)
    {hn : 0 < n} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    (F : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (U : Unscale n (Critical.index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (he : Escapes P)


open Dissipation

include F in
theorem late_frames {x y : ℝ} (hx : x < 1) (hy : 1 < y) :
    ∀ᶠ τ : ℝ in atTop, ∃ T : Ambient n ≃ₗ[ℝ] Ambient n,
      LinearMap.det T.toLinearMap = 1 ∧ ∀ u, height T C τ u ∈ Icc x y := by
  obtain ⟨ε,hε,h⟩ := Critical.pinching_stability hn hx hy
  filter_upwards [Critical.near_equality F hε,eventually_ge_atTop (0:ℝ)] with τ hτ ht
  exact h _ _ (F.image τ ht) (hτ ht)

include F U H hf he in
/-- Uniform derivative bounds on the final slices. As in [27, §§4–5]
and [29, §6], the lower speed bound uses Harnack and the separation
of the two spherical solutions at distinct times. -/
theorem pinched_intervals :
    ∃ (w : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < w i) ∧ Tendsto w atTop atTop ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      ∀ j : ℕ, ∃ M ≥ 0, ∀ i, ∀ u : Sphere n,
        ‖iteratedFDeriv ℝ j (linearImage (T i).toLinearMap (C (w i))).innerSupportFun u.val‖ ≤ M := by
  obtain ⟨b,x,y,hb⟩ := choose_balls (negative (n := n))
  have hs := late_frames F hb.2.2.1 hb.2.2.2.1
  have hstart (i : ℕ) : ∃ t ∈ D, (i:ℝ) < r t ∧
      ∃ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 ∧
        ∀ u, height T C (r t) u ∈ Icc x y := by
    obtain ⟨τ,hτ,ht⟩ := ((eventually_gt_atTop (i:ℝ)).and hs).exists
    have hu : τ ∈ r '' D := by
      rw [U.range]
      exact (Nat.cast_nonneg i).trans hτ.le
    obtain ⟨t,ht',rfl⟩ := hu
    exact ⟨t,ht',hτ,ht⟩
  choose t ht ht' T hT hi using hstart
  let v (i : ℕ) := shifted a r n b (t i)
  have hv (i : ℕ) : v i ∈ D :=
    ((estimates P F U H (T i) (hT i) hf he hb (ht i) (hi i)).2.2.1 ⟨hb.1.le,le_rfl⟩).2
  have hl (i : ℕ) : (i:ℝ) < r (v i) := by
    apply (ht' i).trans_le
    exact U.mono.monotoneOn (ht i) (hv i) (le_add_of_nonneg_right
      (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr (U.pos _)) _) hb.1).le)
  refine ⟨r ∘ v,T,fun i => (Nat.cast_nonneg i).trans_lt (hl i),
    tendsto_atTop_mono (fun i => (hl i).le) tendsto_natCast_atTop_atTop,hT,?_⟩
  intro j
  obtain ⟨M,hM,h⟩ := interior_estimates P F U H hf he hb j
  refine ⟨M,hM,fun i u => ?_⟩
  exact (recover P F U H (T i) (ht i) (hv i) hb.1 j u).trans
    ((h (T i) (hT i) _ (ht i) (hi i)).2 u)

end GaussFlow.Window
