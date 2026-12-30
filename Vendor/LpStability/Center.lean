import LpStability.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import GaussFlow.MonotonePole

/-!
# Negative widths and the displacement of the center

For Lemma 3.1 parametrize the segment from e to s by e + t (s - e) for
0 ≤ t ≤ 1. Thus the spherical second moment includes the factor ‖s - e‖².
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ} {e s : E n}

def c₀ (n : ℕ) (p : ℝ) : ℝ := 2 * (n:ℝ) / (p * (p - 1))

def c₁ (n : ℕ) (p : ℝ) : ℝ := max ((n:ℝ) / (p + n)) (-(n:ℝ) / p)

namespace Negative

theorem int {F : Type*} [NormedAddCommGroup F] {f : Sphere n → F} (hf : Continuous f) : Integrable f (sphereMeasure n) := by
  let : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mono {f g : Sphere n → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ u, f u ≤ g u) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (integral_mono (int hf) (int hg) h) measureReal_nonneg

theorem const (hn : 0 < n) (a : ℝ) : avg (n := n) (fun _ ↦ a) = a := by
  rw [avg, integral_const, smul_eq_mul, mul_div_cancel_left₀ _ (sphereMeasure_real_univ_pos hn).ne']

theorem mul (a : ℝ) (f : Sphere n → ℝ) : avg (fun u ↦ a * f u) = a * avg f := by
  rw [avg, integral_const_mul, avg, mul_div_assoc]

theorem add {f g : Sphere n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u ↦ f u + g u) = avg f + avg g := by
  rw [avg, integral_add (int hf) (int hg), add_div]
  rfl

theorem sub {f g : Sphere n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u ↦ f u - g u) = avg f - avg g := by
  rw [avg, integral_sub (int hf) (int hg), sub_div]
  rfl

theorem pos (hn : 0 < n) (p : ℝ) (hK : HasOriginInInterior K) : 0 < powerMean p K := by
  apply div_pos _ (sphereMeasure_real_univ_pos hn)
  simpa [lpSupportIntegral, PosContSphere.one_apply] using
    lpSupportIntegral_pos hn p (PosContSphere.one n) hK

end Negative
end LpStability
