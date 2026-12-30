module

public import GaussFlow.HolderChart
public import GaussFlow.HolderBoundary

/-! # Fact 8.1. Regularity of the support function and of the boundary -/

public section
noncomputable section

open scoped RealInnerProductSpace NNReal ContDiff Gradient
open Set Metric TauCeti InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d k : ℕ} {α : ℝ≥0} {p : ℝ}
  {L : ConvexBody (E (d + 2))} {f_L : PosContSphere (d + 2)} {w : Sphere (d + 2) → ℝ}

local notation "Qd" => (E (d + 2) ≃ₗᵢ[ℝ] E (d + 2))


/-- Fact 8.1, p. 2155. If the curvature function times `h^(1-p)` is positive and
`C^{k,α}`, then the support function is `C^{k+2,α}` with positive tangential Hessian.
The same exponent holds for its homogeneous extension away from the origin. -/
theorem fact_8_1_support
    (hL : HasOriginInInterior L)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ d + 2)).HasCurvatureFn L f_L)
    (ha : 0 < α) (ha1 : α < 1)
    (hw : ∀ v, 0 < w v)
    (hkw : ∀ Q : Qd, IsLocHolderContDiff α k
      (fun y => w (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))) univ)
    (hsol : ∀ v, f_L v * supportOnSphere L v ^ (1 - p) = w v) :
    (∀ Q : Qd, IsLocHolderContDiff α (k + 2)
      (fun y => supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)))
      univ) ∧
    L.IsC2Plus ∧
    IsLocHolderContDiff α (k + 2) L.innerSupportFun ({0}ᶜ : Set (E (d + 2))) ∧
    (∀ Q : Qd, ∀ y v : E (d + 1), v ≠ 0 →
      0 < ⟪fderiv ℝ (∇ (gnomonicSupportFn L Q)) y v, v⟫) ∧
    (∀ x : Sphere (d + 2), L.gaussCurvature x = (f_L x)⁻¹) := by
  have hc := regularity_chart hL hfL ha ha1 hw hkw hsol
  obtain ⟨hhom, hC2, hcurv⟩ := patch ha1 hc
  exact ⟨fun Q => of_gnomonic ha1.le (hc Q).1, hC2, hhom, fun Q => (hc Q).2.1, hcurv⟩

/-- Fact 8.1 in the boundary formulation on pp. 2139 and 2155. The boundary
has class `C^{k+2,α}` and the outer Gauss map is a `C^{k+1}` diffeomorphism. -/
theorem fact_8_1
    (hL : HasOriginInInterior L)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ d + 2)).HasCurvatureFn L f_L)
    (ha : 0 < α) (ha1 : α < 1)
    (hw : ∀ v, 0 < w v)
    (hkw : ∀ Q : Qd, IsLocHolderContDiff α k
      (fun y => w (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))) univ)
    (hsol : ∀ v, f_L v * supportOnSphere L v ^ (1 - p) = w v) :
    RegularBoundary L k α := by
  have hs := fact_8_1_support hL hfL ha ha1 hw hkw hsol
  exact (support_iff_boundary hL ha1).mp ⟨hs.1, hs.2.1⟩

end GaussFlow.Holder

