import GaussFlow.ShootingMap
import GaussFlow.ShootingResidual
import GaussFlow.Reduction

/-! # The analytic gradient inequality for the planar stationary equation

The independent variables are the initial support value and the velocity
on one period. The analytic inverse for the integrated equation leaves
only the initial value and initial velocity as finite-dimensional data.
Periodicity removes the boundary term in the first variation. -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace GaussFlow.Shooting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

theorem inequality {p c : ℝ} {g w : ℝ → ℝ} (_hc : 0 < c) (hg : Continuous g)
    (hg₀ : ∀ t, 0 < g t) (hw : ContDiff ℝ ∞ w) (hper : Function.Periodic w (2*Real.pi))
    (hw₀ : ∀ t, 0 < w t)
    (hode : ∀ t, deriv (deriv w) t + w t = c*w t ^(p-1)/g t) :
    ∃ θ ∈ Ico (1/2:ℝ) 1, ∃ M > (0:ℝ), ∃ ε > (0:ℝ), ∀ v : ℝ → ℝ,
      ContDiff ℝ ∞ v → Function.Periodic v (2*Real.pi) → (∀ t, 0 < v t) →
      (∀ t ∈ Icc 0 (2*Real.pi), |v t - w t| < ε ∧ |deriv v t - deriv w t| < ε) →
      |action p c g v - action p c g w|^θ ≤ M * residual p c g v := by
  let f := coeff c g hg hg₀
  let x := datum w hw
  have hx : ∀ s, 0 < H x s := by
    intro s
    rw [show x = datum w hw from rfl, H_datum]
    exact hw₀ _
  have bound (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hv₀ : ∀ t, 0 < v t) :
      ‖A f p (datum v hv) - B (P (datum v hv))‖ ≤ residual p c g v := by
    rw [error_norm]
    exact datum_bound p c g hg hg₀ v hv hv₀
  have he : A f p x = B (P x) := by
    have hr : residual p c g w = 0 := by simp [residual,hode]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((bound w hw hw₀).trans_eq hr))
  have hk : 0 < 1 + 2 * period := by have := pos; positivity
  obtain ⟨θ,hθ,M,hM,V,hV,hu⟩ := Reduction.gradient P B (analytic_A f p hx)
    (analytic_U f p hx) (invertible_A f p hx) he hk
  obtain ⟨ε,hε,hδ⟩ := datum_close w hw V hV
  refine ⟨θ,hθ,M,hM,ε,hε,?_⟩
  intro v hv hπ hv₀ hdist
  have hy : ∀ s, 0 < H (datum v hv) s := by
    intro s
    rw [H_datum]
    exact hv₀ _
  have hb := bound v hv hv₀
  have hd := derivative_U f p hy (datum_right v hv hπ) (datum_deriv v hv hπ)
  have h := hu _ (hδ v hv hdist) _ ((norm_nonneg _).trans hb) hb
  rw [error_norm] at hb
  rw [← U_datum p c g hg hg₀ v hv hπ hv₀,← U_datum p c g hg hg₀ w hw hper hw₀]
  exact h (hd.trans (mul_le_mul_of_nonneg_left hb hk.le))

end GaussFlow.Shooting
