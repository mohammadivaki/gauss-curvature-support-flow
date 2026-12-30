module

public import CurvatureImageIterations.Functionals.HolderJensen
public import GaussFlow.CapGeometry

@[expose] public section
noncomputable section

open Set Real MeasureTheory Metric
open CurvatureImageIterations (Sphere sphereMeasure)

namespace GaussFlow.Entropy

/-- Hölder's inequality on the circle, applied to the support function
and the constant function 1 in Lemma 10.3. -/
theorem holder_circle {p : ℝ} (hp : 1 < p) {f : Sphere 2 → ℝ}
    (hc : Continuous f) (hf : ∀ u, 0 < f u) :
    (∫ u, f u ∂sphereMeasure 2) / (2 * π) ≤
      (∫ u, f u ^ p ∂sphereMeasure 2) ^ (1 / p) / (2 * π) ^ (1 / p) := by
  let q := p / (p - 1)
  have hq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    unfold q
    field_simp [show 0 < p by linarith, show 0 < p - 1 by linarith]
    ring
  have hh := CurvatureImageIterations.integral_mul_le_rpow_mul_rpow hq hc
    (fun u => (hf u).le) (continuous_const (y := (1:ℝ))) (fun _ => zero_le_one)
  have hv : (sphereMeasure 2).real univ = 2 * π := by
    rw [CurvatureImageIterations.sphereMeasure_real_univ (by decide)]
    change (2:ℕ) * volume.real (closedBall (0 : CurvatureImageIterations.E 2) 1) = _
    rw [plane_closedBall_area zero_le_one, one_pow, mul_one]
    norm_num
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hv] at hh
  have ha : 0 < 2 * π := by positivity
  have hi : 1 / q + 1 / p = 1 := by
    simpa only [one_div] using hq.symm.inv_add_inv_eq_one
  rw [div_le_div_iff₀ ha (Real.rpow_pos_of_pos ha _)]
  refine (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ha.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add ha, hi, Real.rpow_one]

private theorem inverse_square {a : ℝ} (ha : 0 < a) (p : ℝ) :
    a ^ (-2 / p) = ((a ^ (1 / p)) ^ 2)⁻¹ := by
  rw [neg_div, Real.rpow_neg ha.le, ← Real.rpow_mul_natCast ha.le]
  push_cast
  ring_nf

theorem width_comparison {p V J M W : ℝ}
    (hV : 0 < V) (hJ : 0 ≤ J) (hM : 0 < M) (hW : 0 < W)
    (h102 : π * (2 * π) ^ (-2 / p) * J / V ≤ V * M ^ (-2 / p))
    (hh : W ≤ M ^ (1 / p) / (2 * π) ^ (1 / p)) :
    π * J / V ≤ V / W ^ 2 := by
  have ha : 0 < 2 * π := by positivity
  have hb := Real.rpow_pos_of_pos ha (1 / p)
  have hc := Real.rpow_pos_of_pos hM (1 / p)
  rw [inverse_square ha, inverse_square hM] at h102
  rw [le_div_iff₀ (sq_pos_of_pos hW)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le hh 2)
    (div_nonneg (mul_nonneg pi_pos.le hJ) hV.le)).trans ?_
  field_simp at h102 ⊢
  linarith only [h102]

theorem width_ratio {V J m ε : ℝ}
    (hV : 0 < V) (hJ : 0 < J) (hm : 0 < m)
    (hw : π * J / V ≤ V / (m / π)^2)
    (hr : V / J ≤ 1 + ε) :
    m ^ 2 ≤ π * V * (1 + ε) := by
  calc
    m ^ 2 ≤ π * V * (V / J) := by
      have := pi_pos
      field_simp at hw ⊢
      linarith only [hw]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (mul_pos pi_pos hV).le

end GaussFlow.Entropy
