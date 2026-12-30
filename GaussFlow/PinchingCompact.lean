import GaussFlow.PinchingStability
import GaussFlow.PinchingSmooth

/-!
# Compactness after the rescaled estimates in [27, §5]

We take a Hausdorff limit in the coordinates in which the derivatives
are bounded. Near equality in the volume product identifies the limit
as an ellipsoid. One fixed special linear map then takes this ellipsoid
to the unit ball.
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

/-- At the comparison times the choice of coordinates is already fixed.
The zeroth order estimate gives the outer radius. The fixed polar
volume gives the inner radius. -/
theorem compact_pinched (hn : 0 < n) {A B : ℕ → ConvexBody (Ambient n)}
    (I : ∀ i, IsImage (index n) (one n) (A i) (B i))
    (hs : ∀ i, (A i).IsSmoothStrictlyConvex)
    (hv : Tendsto (vol ∘ A) atTop (𝓝 (UnifiedFlow.ball n)))
    (hb : ∀ j : ℕ, ∃ M ≥ 0, ∀ i, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (A i).innerSupportFun u.val‖ ≤ M) :
    ∃ (l : ℕ → ℕ) (U : Ambient n ≃ₗ[ℝ] Ambient n), StrictMono l ∧
      LinearMap.det U.toLinearMap = 1 ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => normalized (Contract.support (linearImage U.toLinearMap (A (l i)))))
        (Contract.support (unitBall (n+1))) := by
  obtain ⟨M,hM,h₀⟩ := hb 0
  have hR : 0 < M+1 := by positivity
  have hh (i : ℕ) : (A i : Set (Ambient n)) ⊆ closedBall 0 (M+1) := by
    apply (CurvatureImageIterations.subset_closedBall_iff_supportOnSphere_le hR.le).mpr
    intro u
    have hu := h₀ i u
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hu
    rw [supportOnSphere_eq_innerSupportFun]
    exact (le_abs_self _).trans (hu.trans (by linarith))
  have hc := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) (M+1))
  obtain ⟨K,_,l,ml,hK⟩ := hc.tendsto_subseq (x:=A) hh
  obtain ⟨r,hr,h⟩ := radius n hR
  have hi := WeakMeasure.limit_inside hK hr (fun i => h (I (l i)) (hh (l i)))
  obtain ⟨J,H,_⟩ := limit_image hn (one_cont n) (one_pos n) hi (E:=B ∘ l)
    (fun i => I (l i)) hK
  have he : vol K = UnifiedFlow.ball n :=
    tendsto_nhds_unique (continuous_vol.continuousAt.tendsto.comp hK) (hv.comp ml.tendsto_atTop)
  have heq := equality_image hn H he.ge
  subst J
  obtain ⟨U,hU,hu⟩ := round_frame hn H
  have ht := ((continuous_linearImage U.toLinearMap).tendsto _).comp hK
  rw [hu] at ht
  refine ⟨l,U,ml,hU,Contract.smooth_fixed_frame hn U (A:=A ∘ l) (fun i => hs (l i))
    (fun i => (I (l i)).inside) ht ?_⟩
  intro j
  obtain ⟨R,hR',hR''⟩ := hb j
  exact ⟨R,hR',fun i => hR'' (l i)⟩

end GaussFlow.Critical
