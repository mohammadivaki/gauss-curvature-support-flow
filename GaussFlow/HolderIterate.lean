module

public import GaussFlow.HolderStep

/-! # Iteration with the exponent of the density -/

@[expose] public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal Real RealInnerProductSpace
open PaperLib.MongeAmpere
namespace GaussFlow.Holder

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

variable {α β c ρ l U C₃ C H M r s r₀ L : ℝ} {F : ChartSpace m → ℝ}

theorem first_scale (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hl : 0 < l) (hU : l ≤ U)
    (hL : 0 < L) (hr : 0 < r)
    (hbound : L + U ≤ M * r^α) (hF : ∀ y, 0 ≤ F y ∧ F y ≤ L/2*‖y‖^2)
    {w : ChartSpace m → ℝ} (hw : Model c ρ l U C₃ w) :
    Near F c l U ρ M α r := by
  let A := fderiv ℝ (∇ w) 0
  have hA := hw.center hρ
  refine ⟨0,0,A,hA,?_⟩
  intro z hz
  have hnorm := mem_ball_zero_iff.mp hz
  have hz' : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hU' := hl.trans_le hU
  have h₁ : F (r • z) / r^2 ≤ L/2 := by
    rw [div_le_iff₀ (by positivity)]
    apply (hF _).2.trans
    rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ L * r^2)]
  have h₂ : ⟪A z,z⟫_ℝ ≤ U := (hA.pos z).2.trans (by nlinarith)
  have h₃ : 0 ≤ ⟪A z,z⟫_ℝ := (mul_nonneg hl.le (sq_nonneg _)).trans (hA.pos z).1
  simp only [inner_zero_left,zero_add]
  rw [abs_le]
  constructor <;> linarith [div_nonneg (hF (r • z)).1 (sq_nonneg r)]

theorem all_scales (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hl : 0 < l) (hU : l ≤ U)
    (ha : 0 < α) (hβ : 0 < β) (hC : 0 < C) (hH : 0 < H) (hM : C ≤ M)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hr₀ : 0 < r₀) (hL : 0 < L)
    (hsmall : s^(β-α) ≤ 1/(4*H)) (hlarge : 2*C / s^(2+α) ≤ M)
    (hbase : (L + U) / (s*r₀)^α ≤ M)
    (hT : Taylor m ρ l U C₃ H β)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ L/2*‖y‖^2)
    (hmodel : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ w : E → ℝ, Model c ρ l U C₃ w ∧
      ∀ z ∈ Metric.ball (0:E) 1, |w z - F (r • z) / r^2| ≤ C * r^α)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ r₀) : Near F c l U ρ M α r := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hr hr₀) (by linarith : s < 1)
  have hk' : s^k * r₀ ≤ r := ((lt_div_iff₀ hr₀).mp hk).le
  clear hk
  induction k generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hk'
    obtain ⟨w,hw,_⟩ := hmodel r hr hr'
    refine first_scale hρ hρ' hl hU hL hr ?_ hF hw
    apply ((div_le_iff₀ (by positivity : 0 < (s*r₀)^α)).mp hbase).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by nlinarith) ha.le)
      (hC.trans_le hM).le
  | succ k ih =>
    by_cases h : s*r₀ ≤ r
    · obtain ⟨w,hw,_⟩ := hmodel r hr hr'
      refine first_scale hρ hρ' hl hU hL hr ?_ hF hw
      apply ((div_le_iff₀ (by positivity : 0 < (s*r₀)^α)).mp hbase).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h ha.le)
        (hC.trans_le hM).le
    have hr₁ : 0 < r / s := div_pos hr hs
    have hr₂ : r / s ≤ r₀ := (div_le_iff₀ hs).mpr (by linarith)
    have hr₃ : s^k * r₀ ≤ r/s := by
      rw [le_div_iff₀ hs,mul_right_comm,← pow_succ]
      exact hk'
    obtain ⟨w,hw,hc⟩ := hmodel _ hr₁ hr₂
    have h' := improve hρ hρ' hβ hC hH hM hs hs' hr₁ hsmall hlarge hT hw hc
      (ih _ hr₁ hr₂ hr₃)
    rwa [mul_div_cancel₀ _ hs.ne'] at h'

end GaussFlow.Holder
