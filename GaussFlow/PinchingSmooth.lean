import GaussFlow.CompactSmoothFrame
import GaussFlow.TransformBody
import GaussFlow.Position

/-!
# Smooth convergence in a fixed frame

A single change of frame preserves the uniform bounds for each derivative
of the homogeneous support functions. We apply the smooth compactness
argument to the transformed bodies.
-/

noncomputable section

open Set Metric Filter Topology ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar UnifiedFlow
open CurvatureImageIterations (linearImage unitBall)
open GaussFlow.Transform (transpose)

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ}

theorem smooth_fixed_frame (hn : 0 < n) (U : Ambient n ≃ₗ[ℝ] Ambient n)
    {A : ℕ → ConvexBody (Ambient n)}
    (hs : ∀ i, (A i).IsSmoothStrictlyConvex)
    (hi : ∀ i, (0 : Ambient n) ∈ interior (A i : Set (Ambient n)))
    (h : Tendsto (fun i => linearImage U.toLinearMap (A i)) atTop (𝓝 (unitBall (n+1))))
    (hb : ∀ j : ℕ, ∃ M ≥ 0, ∀ i, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (A i).innerSupportFun u.val‖ ≤ M) :
    UnifiedFlow.SmoothLimit atTop (fun i => normalized (support (linearImage U.toLinearMap (A i))))
      (support (unitBall (n+1))) := by
  let B (i : ℕ) := Transform.body U ⟨A i,hn,hi i,hs i⟩
  have ht : Tendsto (fun i => (B i).K) atTop (𝓝 ((1 : ℝ) • unitBall (n+1))) := by
    rw [one_smul]
    exact h
  refine smooth_ball (K := B) hn one_pos ht ?_
  intro j
  obtain ⟨M,hM,hM'⟩ := hb j
  refine ⟨‖transpose U‖ * (M * (‖transpose U.symm‖ * ‖transpose U‖)^j),
    by positivity,Eventually.of_forall (fun i => ?_)⟩
  apply original_derivative U.symm (B i) hM
  change ∀ u : Sphere n, ‖iteratedFDeriv ℝ j
    (linearImage U.symm.toLinearMap (linearImage U.toLinearMap (A i))).innerSupportFun u.val‖ ≤ M
  rw [Affine.inv_image]
  exact hM' i

end GaussFlow.Contract
