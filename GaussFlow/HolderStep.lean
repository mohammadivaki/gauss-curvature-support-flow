module

public import GaussFlow.HolderComparison

/-! # Improvement of the quadratic approximation at a smaller radius -/

@[expose] public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal Real RealInnerProductSpace
open PaperLib.MongeAmpere
namespace GaussFlow.Holder

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
abbrev ChartSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

variable {m : ℕ}

variable {α β c ρ l U C₃ C H M r s : ℝ} {w F : (ChartSpace m) → ℝ} {A : (ChartSpace m) →L[ℝ] (ChartSpace m)}

structure Elliptic (c l U : ℝ) (A : (ChartSpace m) →L[ℝ] (ChartSpace m)) : Prop where
  symm : ∀ v u, ⟪A v,u⟫_ℝ = ⟪v,A u⟫_ℝ
  pos : ∀ v, l * ‖v‖^2 ≤ ⟪A v,v⟫_ℝ ∧ ⟪A v,v⟫_ℝ ≤ U * ‖v‖^2
  det : A.det = c

theorem Model.center (hw : Model c ρ l U C₃ w) (hρ : 0 < ρ) :
    Elliptic c l U (fderiv ℝ (∇ w) 0) := by
  refine ⟨?_,hw.bounds _ (Metric.mem_ball_self hρ),hw.det _ (Metric.mem_ball_self hρ)⟩
  have hcd2 : ContDiffAt ℝ 2 w 0 :=
    (hw.smooth.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  have hgrad : ContDiffAt ℝ 1 (∇ w) 0 :=
    (toDual ℝ (ChartSpace m)).symm.contDiff.contDiffAt.comp 0 (hcd2.fderiv_right (m := 1) (by norm_num))
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hcd2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    (hgrad.differentiableAt one_ne_zero).hasFDerivAt

def Taylor (m : ℕ) (ρ l U C₃ H β : ℝ) : Prop :=
  ∀ {w : (ChartSpace m) → ℝ} {a : ℝ} {b : (ChartSpace m)} {A : (ChartSpace m) →L[ℝ] (ChartSpace m)} {D c : ℝ},
    0 ≤ D → Model c ρ l U C₃ w → Elliptic c l U A →
    (∀ z ∈ Metric.ball (0:(ChartSpace m)) ρ, |w z - (a + ⟪b,z⟫_ℝ + (1/2:ℝ)*⟪A z,z⟫_ℝ)| ≤ D) →
    ∀ y ∈ Metric.closedBall (0:(ChartSpace m)) (ρ/2),
      |w y - (w 0 + ⟪∇ w 0,y⟫_ℝ + (1/2:ℝ)*⟪fderiv ℝ (∇ w) 0 y,y⟫_ℝ)| ≤
        H * D * ‖y‖ ^ (2 + β)

def Near (F : (ChartSpace m) → ℝ) (c l U ρ M α r : ℝ) : Prop :=
  ∃ (a : ℝ) (b : (ChartSpace m)) (A : (ChartSpace m) →L[ℝ] (ChartSpace m)), Elliptic c l U A ∧
    ∀ z ∈ Metric.ball (0:(ChartSpace m)) ρ,
      |F (r • z) / r^2 - (a + ⟪b,z⟫_ℝ + (1/2:ℝ)*⟪A z,z⟫_ℝ)| ≤ M * r^α

private theorem balance (hC : 0 < C) (hH : 0 < H) (hM : C ≤ M)
    (hs : 0 < s) (hr : 0 < r)
    (hsmall : s^(β-α) ≤ 1/(4*H)) (hlarge : 2*C / s^(2+α) ≤ M) :
    (C*r^α + H * ((C+M)*r^α) * s^(2+β)) / s^2 ≤ M * (s*r)^α := by
  have h₁ := (le_div_iff₀ (by positivity : 0 < 4*H)).mp hsmall
  have h₂ := (div_le_iff₀ (by positivity : 0 < s^(2+α))).mp hlarge
  have h₃ : H * (C+M) * s^(β-α) ≤ M/2 := by
    have hh := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ M)
    nlinarith [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ H*s^(β-α))]
  have hh : H * (C+M) * s^(2+β) ≤ M/2 * s^(2+α) := by
    rw [show 2 + β = (β-α) + (2+α) by ring,Real.rpow_add hs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  have he : s^(2+α) = s^2*s^α := by rw [Real.rpow_add hs,Real.rpow_two]
  rw [div_le_iff₀ (sq_pos_of_pos hs),Real.mul_rpow hs.le hr.le]
  have h : C + H * (C+M) * s^(2+β) ≤ M * s^(2+α) := by linarith
  rw [he] at h
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^α)]

theorem improve (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hβ : 0 < β)
    (hC : 0 < C) (hH : 0 < H) (hM : C ≤ M)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hr : 0 < r)
    (hsmall : s^(β-α) ≤ 1/(4*H)) (hlarge : 2*C / s^(2+α) ≤ M)
    (hT : Taylor m ρ l U C₃ H β) (hw : Model c ρ l U C₃ w)
    (hclose : ∀ z ∈ Metric.ball (0:(ChartSpace m)) 1, |w z - F (r • z) / r^2| ≤ C * r^α)
    (hf : Near F c l U ρ M α r) : Near F c l U ρ M α (s*r) := by
  obtain ⟨a,b,A,hA,hq⟩ := hf
  have hM' := hC.trans_le hM
  have ht := hT (a:=a) (b:=b) (D:=(C+M)*r^α) (by positivity) hw hA (by
    intro z hz
    rw [add_mul]
    exact (abs_sub_le _ (F (r • z) / r^2) _).trans (add_le_add
      (hclose z (Metric.ball_subset_ball (by linarith) hz)) (hq z hz)))
  let B := fderiv ℝ (∇ w) 0
  refine ⟨w 0/s^2,s⁻¹ • ∇ w 0,B,hw.center hρ,?_⟩
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  have hy : ‖s • z‖ ≤ ρ/2 := by rw [norm_smul,Real.norm_of_nonneg hs.le]; nlinarith
  have hy' : ‖s • z‖ ≤ s := by rw [norm_smul,Real.norm_of_nonneg hs.le]; nlinarith
  have hh := ht (s • z) (mem_closedBall_zero_iff.mpr hy)
  have hc := hclose (s • z) (mem_ball_zero_iff.mpr (by linarith))
  rw [abs_sub_comm] at hc
  have h := (abs_sub_le _ (w (s • z)) _).trans (add_le_add hc (hh.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy'
      (by linarith : 0 ≤ 2+β)) (by positivity))))
  have he : F ((s*r) • z) / (s*r)^2 -
        (w 0/s^2 + ⟪s⁻¹ • ∇ w 0,z⟫_ℝ + (1/2:ℝ)*⟪B z,z⟫_ℝ) =
      (F (r • (s • z)) / r^2 - (w 0 + ⟪∇ w 0, s • z⟫_ℝ +
        (1/2:ℝ)*⟪B (s • z),s • z⟫_ℝ)) / s^2 := by
    rw [smul_smul,mul_comm r s,map_smul,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_right]
    field_simp
  rw [he,abs_div,abs_of_nonneg (sq_nonneg s)]
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans
    (balance hC hH hM hs hr hsmall hlarge)

end GaussFlow.Holder
