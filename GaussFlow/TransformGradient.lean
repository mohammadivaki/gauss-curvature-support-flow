import GaussFlow.RoundSequence

/-! # The support function and its gradient under linear transformations -/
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

open CurvatureImageIterations (E)
abbrev transpose := (LinearMap.adjoint T.toLinearMap).toContinuousLinearMap
abbrev direct := T.toLinearMap.toContinuousLinearMap
abbrev image := linearImage T.toLinearMap A.K

private lemma linear_eq {n : ℕ} (A : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) (u : E n) :
    supportFn (linearImage A K) u = supportFn K (LinearMap.adjoint A u) := by
  rw [supportFn, supportFn]
  congr 1; ext t
  simp only [Set.mem_image, coe_linearImage]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, LinearMap.adjoint_inner_right A x u⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, (LinearMap.adjoint_inner_right A x u).symm⟩


theorem nonzero (hx : x ≠ 0) : transpose T x ≠ 0 := by
  intro h
  apply hx
  apply Affine.adjoint_injective T
  rw [map_zero]
  exact h

theorem support : (image T A).innerSupportFun = A.K.innerSupportFun ∘ transpose T := by
  funext y
  rw [Function.comp_apply,← supportFn_eq_innerSupportFun,← supportFn_eq_innerSupportFun]
  exact linear_eq _ _ _

theorem smooth : ContDiffOn ℝ ∞ (image T A).innerSupportFun {0}ᶜ := by
  rw [support]
  exact A.smooth.contDiffOn.comp (transpose T).contDiff.contDiffOn (fun _ hx => nonzero T hx)

theorem grad (hx : x ≠ 0) :
    gradient (image T A).innerSupportFun x = direct T (gradient A.K.innerSupportFun (transpose T x)) := by
  have hc : ContDiffAt ℝ ∞ A.K.innerSupportFun (transpose T x) :=
    A.smooth.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (nonzero T hx))
  rw [support]
  apply ext_inner_right ℝ
  intro v
  rw [← show _ = ⟪direct T (gradient A.K.innerSupportFun (transpose T x)),v⟫ from
    LinearMap.adjoint_inner_right T.toLinearMap (gradient A.K.innerSupportFun (transpose T x)) v]
  rw [← toDual_apply_apply,← toDual_apply_apply,toDual_gradient,toDual_gradient,
    fderiv_comp _ (hc.differentiableAt (by simp)) (transpose T).differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  rfl

theorem hessian (hx : x ≠ 0) :
    fderiv ℝ (gradient (image T A).innerSupportFun) x =
    (direct T).comp ((fderiv ℝ (gradient A.K.innerSupportFun) (transpose T x)).comp (transpose T)) := by
  have he : gradient (image T A).innerSupportFun =ᶠ[𝓝 x]
      direct T ∘ gradient A.K.innerSupportFun ∘ transpose T :=
    (eventually_ne_nhds hx).mono fun _ hy => grad T A hy
  have hc := ((Paper.gradient_c1 A.smooth.isC2Plus (nonzero T hx)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x (transpose T).hasFDerivAt
  rw [he.fderiv_eq]
  exact ((direct T).hasFDerivAt.comp x hc).fderiv

end GaussFlow.Transform
