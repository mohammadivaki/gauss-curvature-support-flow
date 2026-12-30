import GaussFlow.PinchingEquality
import GaussFlow.RoundSequence

/-!
# The ball inclusions in [27, §3], at the Santaló point

The rescaling in §8.2 fixes the volume of the polar. We need the
qualitative part of stability, with a prescribed pair of radii. John
normalization and Blaschke selection reduce it to equality in the
Blaschke–Santaló inequality. No symmetry is assumed.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Image
open CurvatureImageIterations (linearImage unitBall coe_linearImage continuous_linearImage
  supportOnSphere_unitBall supportOnSphere_eq_innerSupportFun polarBody)

namespace GaussFlow.Critical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K J : ConvexBody (Ambient n)}

/-- In the normalization of §8.2 the polar has volume ω. -/
theorem pinched_volume (hn : 0 < n) (I : IsImage (index n) (one n) K J) {ε : ℝ}
    (h : UnifiedFlow.ball n ^ 2 / (1 + ε) < vol K * vol (polarBody K I.inside)) :
    UnifiedFlow.ball n / (1 + ε) < vol K := by
  rw [polar_volume hn I,sq,mul_div_right_comm] at h
  exact lt_of_mul_lt_mul_right h (UnifiedFlow.ball_pos n).le

theorem compose_frame (T U : Ambient n ≃ₗ[ℝ] Ambient n)
    (hT : LinearMap.det T.toLinearMap = 1) (hU : LinearMap.det U.toLinearMap = 1) :
    LinearMap.det (T.trans U).toLinearMap = 1 ∧
      ∀ A : ConvexBody (Ambient n), linearImage U.toLinearMap (linearImage T.toLinearMap A) =
        linearImage (T.trans U).toLinearMap A := by
  constructor
  · change LinearMap.det (U.toLinearMap.comp T.toLinearMap) = 1
    rw [LinearMap.det_comp,hU,hT,mul_one]
  intro A
  apply ConvexBody.ext
  simp only [coe_linearImage,Set.image_image]
  rfl

theorem volume_at_limit {v : ℕ → ℝ} {a : ℝ} (hv : Tendsto v atTop (𝓝 a))
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (h : ∀ i : ℕ, UnifiedFlow.ball n / (1 + 1/((l i:ℝ)+1)) < v i) :
    UnifiedFlow.ball n ≤ a := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := (tendsto_const_nhds (x:=UnifiedFlow.ball n)).div ht (by norm_num)
  rw [add_zero,div_one] at hu
  exact le_of_tendsto_of_tendsto (hu.comp hl) hv (Eventually.of_forall fun i => (h i).le)

/-- The conclusion of [27, Corollary 12] needed on p. 2157.
The two balls are concentric at the Santaló point. -/
theorem pinching_stability (hn : 0 < n) {x y : ℝ} (hx : x < 1) (hy : 1 < y) :
    ∃ ε > (0:ℝ), ∀ (A B : ConvexBody (Ambient n)) (I : IsImage (index n) (one n) A B),
      UnifiedFlow.ball n ^ 2 / (1 + ε) < vol A * vol (polarBody A I.inside) →
      ∃ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 ∧
        ∀ u : Sphere n, (linearImage T.toLinearMap A).innerSupportFun u.val ∈ Icc x y := by
  by_contra! h
  choose A B I hpin hbad using fun i : ℕ =>
    h (1/((i:ℝ)+1)) (by positivity)
  obtain ⟨T,_,K,J,l,ml,hT,_,_,hK,_,H⟩ := select hn I
  have hv : Tendsto (fun i => vol (A (l i))) atTop (𝓝 (vol K)) :=
    (continuous_vol.continuousAt.tendsto.comp hK).congr'
      (Eventually.of_forall fun i => volume_map _ (hT (l i)) _)
  have he := equality_image hn H (volume_at_limit hv ml.tendsto_atTop
    (fun i => pinched_volume hn (I (l i)) (hpin (l i))))
  subst J
  obtain ⟨U,hU,hu⟩ := round_frame hn H
  have hc := ((continuous_linearImage U.toLinearMap).tendsto _).comp hK
  rw [hu] at hc
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hc (min (1-x) (y-1))
    (lt_min (by linarith) (by linarith))).exists
  obtain ⟨hd,heq⟩ := compose_frame (T (l i)) U (hT _) hU
  obtain ⟨u,hout⟩ := hbad (l i) _ hd
  rw [← WeakRescale.metric] at hi
  have hh := (ContinuousMap.dist_apply_le_dist u).trans_lt hi
  rw [Real.dist_eq] at hh
  change |(linearImage U.toLinearMap (linearImage (T (l i)).toLinearMap (A (l i)))).innerSupportFun u.val -
    (unitBall (n+1)).innerSupportFun u.val| < _ at hh
  have hunit : (unitBall (n+1)).innerSupportFun u.val = 1 :=
    (supportOnSphere_eq_innerSupportFun _ u).symm.trans (supportOnSphere_unitBall u)
  rw [hunit,heq] at hh
  apply hout
  exact ⟨by linarith [(abs_lt.mp (lt_min_iff.mp hh).1).1],
    by linarith [(abs_lt.mp (lt_min_iff.mp hh).2).2]⟩

end GaussFlow.Critical
