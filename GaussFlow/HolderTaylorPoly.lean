module

public import CurvatureImageIterations.PDE.CaffarelliC11

/-!
# The comparison polynomial in Fact 8.1

We subtract an arbitrary quadratic polynomial from the solution.
The Taylor remainder at zero is unchanged.
-/

@[expose] public section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Matrix.Norms.Operator Convolution Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

noncomputable section
namespace GaussFlow.Holder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Md" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ

def polynomial (a : ℝ) (b : Ed) (A : Ed →L[ℝ] Ed) (z : Ed) :=
  a + ⟪b,z⟫ + (1/2:ℝ) * ⟪A z,z⟫

variable {a : ℝ} {b : EuclideanSpace ℝ (Fin (d + 1))} {A : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))} {w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {z : EuclideanSpace ℝ (Fin (d + 1))}

theorem polynomial_smooth (a : ℝ) (b : Ed) (A : Ed →L[ℝ] Ed) :
    ContDiff ℝ ∞ (polynomial a b A) :=
  (contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).add
    (contDiff_const.mul (A.contDiff.inner ℝ contDiff_id))

theorem polynomial_gradient (a : ℝ) (b : Ed)
    (hs : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫) (z : Ed) : ∇ (polynomial a b A) z = b + A z := by
  have H := ((hasFDerivAt_const a z).add ((hasFDerivAt_const b z).inner ℝ
    (hasFDerivAt_id z))).add ((A.hasFDerivAt.inner ℝ (hasFDerivAt_id z)).const_mul (1/2:ℝ))
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,show fderiv ℝ (polynomial a b A) z = _ from H.fderiv]
  simp [inner_add_left,hs v z,real_inner_comm v (A z)]
  ring

theorem polynomial_hessian (a : ℝ) (b : Ed) (hs : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫)
    (z : Ed) : fderiv ℝ (∇ (polynomial a b A)) z = A := by
  rw [show ∇ (polynomial a b A) = fun v => b + A v from funext (polynomial_gradient a b hs)]
  exact (A.hasFDerivAt.const_add b).fderiv

theorem hess_sub {q : Ed → ℝ} (hw : ContDiffAt ℝ 2 w z) (hq : ContDiffAt ℝ 2 q z)
    (v u : Ed) :
    fderiv ℝ (fderiv ℝ (w - q)) z v u =
      fderiv ℝ (fderiv ℝ w) z v u - fderiv ℝ (fderiv ℝ q) z v u := by
  have hf : fderiv ℝ (w - q) =ᶠ[𝓝 z] fderiv ℝ w - fderiv ℝ q := by
    filter_upwards [hw.eventually (by norm_num),hq.eventually (by norm_num)] with x hw' hq'
    exact ((hw'.differentiableAt two_ne_zero).hasFDerivAt.sub
      (hq'.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have h₁ := ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [hf.fderiv_eq,(h₁.sub h₂).fderiv]
  rfl

theorem taylor_sub (a : ℝ) (b : Ed) (hs : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫)
    (hw : ContDiffAt ℝ 2 w 0) (y : Ed) :
    let e := w - polynomial a b A
    e y - e 0 - fderiv ℝ e 0 y - (2:ℝ)⁻¹ * fderiv ℝ (fderiv ℝ e) 0 y y =
      w y - (w 0 + ⟪∇ w 0,y⟫ + (1/2:ℝ) * ⟪fderiv ℝ (∇ w) 0 y,y⟫) := by
  intro e
  have hq : ContDiffAt ℝ 2 (polynomial a b A) 0 :=
    (polynomial_smooth a b A).contDiffAt.of_le (by simp)
  have he : fderiv ℝ e 0 y = ⟪∇ w 0,y⟫ - ⟪b,y⟫ := by
    have H := ((hw.differentiableAt two_ne_zero).hasFDerivAt.sub
      (hq.differentiableAt two_ne_zero).hasFDerivAt).fderiv
    rw [show fderiv ℝ e 0 = _ from H]
    change fderiv ℝ w 0 y - fderiv ℝ (polynomial a b A) 0 y = _
    rw [← inner_gradient_left,← inner_gradient_left,polynomial_gradient _ _ hs,map_zero,add_zero]
  have H : fderiv ℝ (fderiv ℝ e) 0 y y = ⟪fderiv ℝ (∇ w) 0 y,y⟫ - ⟪A y,y⟫ := by
    rw [show fderiv ℝ (fderiv ℝ e) 0 y y = _ from hess_sub hw hq y y]
    conv_rhs => rw [← polynomial_hessian a b hs 0]
    simp only [TauCeti.fderiv_gradient,TauCeti.inner_hessianOperator_left]
  rw [he,H]
  simp only [e,Pi.sub_apply,polynomial,map_zero,inner_zero_right]
  ring

end GaussFlow.Holder
