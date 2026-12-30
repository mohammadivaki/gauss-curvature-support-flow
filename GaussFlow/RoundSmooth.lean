import GaussFlow.WindowBounds
import GaussFlow.CompactSmoothFrame

/-!
# Smooth convergence to the unit ball along the comparison times in §8.2

In the coordinates of the John subsequence, the initial supports
converge uniformly to one. The two spherical solutions enclose
the rescaled flows up to a common positive time b. At time b
the supports converge uniformly to the radius of the limiting
sphere and all their spatial derivatives are uniformly bounded.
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

theorem atBall_limit {B : ℕ → Polar.Body n} {R : ℝ} (hR : 0 < R)
    (h : AtBall R (fun i => (B i).h)) :
    Tendsto (fun i => (B i).K) atTop (𝓝 (R • unitBall (n+1))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε)] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [← WeakRescale.metric,ContinuousMap.dist_le (half_pos hε).le]
  intro u
  have hu : (unitBall (n+1)).innerSupportFun u.val = 1 :=
    (supportOnSphere_eq_innerSupportFun _ u).symm.trans (supportOnSphere_unitBall u)
  rw [Real.dist_eq]
  change |(B i).h u - (R • unitBall (n+1)).innerSupportFun u.val| ≤ ε/2
  rw [innerSupportFun_eq_supportFun_toDual,supportFun_smul_eq_mul_of_nonneg hR.le,
    ← innerSupportFun_eq_supportFun_toDual,hu,mul_one]
  exact (hi u).le

include F U H hf he in
theorem round_smooth :
    ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      Tendsto s atTop atTop ∧ (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => normalized (Contract.support (linearImage (T i).toLinearMap (C (s i)))))
        (Contract.support (unitBall (n+1))) := by
  obtain ⟨b,x,y,hb⟩ := choose_balls (negative (n := n))
  obtain ⟨τ,T,hτ,hτ',hT,hJ⟩ := Critical.round_sequence F
  have hpre (i : ℕ) : ∃ t ∈ D, r t = τ i := by
    change τ i ∈ r '' D
    rw [U.range]
    exact (hτ i).le
  choose t ht ht' using hpre
  let v (i : ℕ) := shifted a r n b (t i)
  let Q (i : ℕ) := rescaled n P (T i) (t i) a r U.pos
  have hi : AtBall 1 (fun i => (Q i).h 0) := by
    intro ε hε
    filter_upwards [uniform hJ ε hε] with i hi u
    rw [show (Q i).h 0 u = _ from at_zero P F U H (T i) (ht i) u, ht' i]
    exact hi u
  have hi' : ∀ᶠ i in atTop, ∀ u, Dissipation.height (T i) C (r (t i)) u ∈ Icc x y := by
    have hε := lt_min (sub_pos.mpr hb.2.2.1) (sub_pos.mpr hb.2.2.2.1)
    filter_upwards [hi _ hε] with i hi u
    have hh := abs_lt.mp (hi u)
    rw [← at_zero P F U H (T i) (ht i) u]
    change (Q i).h 0 u ∈ Icc x y
    constructor
    · linarith [hh.1,min_le_left (1-x) (y-1)]
    · linarith [hh.2,min_le_right (1-x) (y-1)]
  have hv : ∀ᶠ i in atTop, v i ∈ D := hi'.mono fun i hi =>
    ((estimates P F U H (T i) (hT i) hf he hb (ht i) hi).2.2.1 ⟨hb.1.le,le_rfl⟩).2
  refine ⟨fun i => r (v i),T,?_,hT,?_⟩
  · refine tendsto_atTop.2 fun A => ?_
    filter_upwards [hτ'.eventually (eventually_ge_atTop A),hv] with i hi hv
    refine le_trans (show A ≤ τ i from hi) ?_
    rw [← ht' i]
    exact U.mono.monotoneOn (ht i) hv (le_add_of_nonneg_right
      (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr (U.pos _)) _) hb.1).le)
  have hc (i : ℕ) := inv_pos.mpr (U.pos (r (t i)))
  have hd (i : ℕ) := Real.rpow_pos_of_pos (hc i) (-exponent n)
  have hlim := endpoint Q (fun i => domain (hd i) U.domain (ht i))
    (fun i => late (Transform.family (T i) P) U.domain (moved P (T i) he)
      (ht i) (hd i) (hc i))
    (fun i => expand (Transform.family (T i) P) (hc i) (t i)
      (Transform.expands (T i) P (hT i) hf)) hb hi
  have hR : 0 < radius (exponent n) 1 1 b :=
    radius_pos zero_lt_one (hb.2.2.2.2.1.trans_le (add_le_add_left
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hb.2.2.2.1.le negative.le) _))
  have h₀ := atBall_limit (B := fun i => (Q i).B b) hR hlim
  refine Contract.smooth_ball_rescaled hn hR h₀ ?_ ?_
  · intro j
    obtain ⟨M,hM,h⟩ := interior_estimates P F U H hf he hb j
    exact ⟨M,hM,hi'.mono fun i h₀ => (h (T i) (hT i) (t i) (ht i) h₀).2⟩
  filter_upwards [hv] with i h
  exact ⟨_,mul_pos (hc i) (U.pos (r (v i))),value P F U H (T i) (v := b) (t := t i) h⟩

end GaussFlow.Window
