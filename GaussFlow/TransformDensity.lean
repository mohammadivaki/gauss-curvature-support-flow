import GaussFlow.TransformBody

/-! # The centro-affine curvature under a special linear map -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
open CurvatureImageIterations (linearImage coe_linearImage supportFn supportFn_eq_innerSupportFun)
namespace GaussFlow.Transform
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} (T : Ambient n ≃ₗ[ℝ] Ambient n) (A : Body n)
    {x : Ambient n} (u : Directions n) 

def Q (x : Ambient n) := A.K.innerSupportFun x • gradient A.K.innerSupportFun x

theorem Q_diff (hx : x ≠ 0) : DifferentiableAt ℝ (Q A) x :=
  ((A.smooth.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt
    (by simp)).smul ((Paper.gradient_c1 A.smooth.isC2Plus hx).differentiableAt one_ne_zero)

theorem Q_radial {c : ℝ} (hc : 0 < c) (hx : x ≠ 0) :
    fderiv ℝ (Q A) (c • x) = fderiv ℝ (Q A) x := by
  let L : Ambient n →L[ℝ] Ambient n := c • ContinuousLinearMap.id ℝ _
  have he : Q A ∘ L =ᶠ[𝓝 x] c • Q A := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    change A.K.innerSupportFun (c • y) • gradient A.K.innerSupportFun (c • y) = c • Q A y
    rw [gradient_smul_of_pos (isC2Plus_iff.mp A.smooth.isC2Plus).1
      (fun z _ hz => A.K.innerSupportFun_smul_of_nonneg z hz) hy hc,
      A.K.innerSupportFun_smul_of_nonneg _ hc.le,Q,smul_smul]
  have h₁ := (Q_diff A (smul_ne_zero hc.ne' hx)).hasFDerivAt.comp (f:=L) x L.hasFDerivAt
  have h₂ := (Q_diff A hx).hasFDerivAt.const_smul c
  have h := h₁.unique (h₂.congr_of_eventuallyEq he)
  apply ContinuousLinearMap.ext
  intro v
  have he' := DFunLike.congr_fun h v
  change fderiv ℝ (Q A) (c • x) (c • v) = c • fderiv ℝ (Q A) x v at he'
  rw [map_smul] at he'
  exact (smul_right_injective _ hc.ne' he')

theorem Q_comp (hx : x ≠ 0) :
    fderiv ℝ (Q (body T A)) x =
      (direct T).comp ((fderiv ℝ (Q A) (transpose T x)).comp (transpose T)) := by
  have he : Q (body T A) =ᶠ[𝓝 x] direct T ∘ Q A ∘ transpose T := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    change (image T A).innerSupportFun y • gradient (image T A).innerSupportFun y =
      direct T (Q A (transpose T y))
    rw [grad T A hy,support,Function.comp_apply,Q,map_smul]
  rw [he.fderiv_eq]
  exact ((direct T).hasFDerivAt.comp x ((Q_diff A (nonzero T hx)).hasFDerivAt.comp
    x (transpose T).hasFDerivAt)).fderiv

theorem determinant :
    LinearMap.det (fderiv ℝ (Q A) u.val).toLinearMap = A.h u ^ (n+2) * A.S u := by
  unfold Q
  rw [A.smooth.isC2Plus.det_fderiv_innerSupportFun_smul_gradient u,
    finrank_euclideanSpace_fin,div_eq_mul_inv]
  rfl

theorem centroaffine (hd : LinearMap.det T.toLinearMap = 1) :
    (body T A).h u ^ (n+2) * (body T A).S u =
      A.h (direction T u) ^ (n+2) * A.S (direction T u) := by
  rw [← determinant,← determinant,Q_comp T A (EvolutionTensor.unit_ne u),
    radial T u,Q_radial A (length_pos T u) (EvolutionTensor.unit_ne _)]
  change LinearMap.det (T.toLinearMap.comp ((fderiv ℝ (Q A) (direction T u).val).toLinearMap.comp
    (LinearMap.adjoint T.toLinearMap))) = _
  rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_adjoint,hd,star_one,one_mul,mul_one]

end GaussFlow.Transform
