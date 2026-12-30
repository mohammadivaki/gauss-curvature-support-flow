/-
Adapted from Google DeepMind PaperLib, Analysis/PDE/MongeAmpere,
via the copy in unified-even-lp-minkowski, commit 296a144d.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license. See Vendor/GaussVendor/LICENSE.
-/
module

public import GaussFlow.HolderPogorelov
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.ConstantDetApproximation
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Constant determinant comparison for Hölder data

We use the comparison from InteriorHolderRegularity at every radius r,
with density error of order r^α. Uniform ellipticity of the comparison
solutions will let us retain α in the subsequent Taylor estimate. -/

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

structure Model (c ρ l U C₃ : ℝ) (w : E → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ w (Metric.ball 0 1)
  det : ∀ z ∈ Metric.ball 0 ρ, (fderiv ℝ (∇ w) z).det = c
  bounds : ∀ z ∈ Metric.ball 0 ρ, ∀ v, l * ‖v‖^2 ≤ ⟪fderiv ℝ (∇ w) z v,v⟫_ℝ ∧
    ⟪fderiv ℝ (∇ w) z v,v⟫_ℝ ≤ U * ‖v‖^2
  third : ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃

theorem small_power {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ r ≤ b ∧ r^a ≤ d := by
  refine ⟨min b (d ^ a⁻¹),lt_min hb (by positivity),min_le_left _ _,?_⟩
  have he : (d ^ a⁻¹) ^ a = d := by
    rw [← Real.rpow_mul hd.le,inv_mul_cancel₀ ha.ne',Real.rpow_one]
  exact (Real.rpow_le_rpow (le_min hb.le (by positivity)) (min_le_right _ _) ha.le).trans_eq he

theorem compare_at_radii {u f : E → ℝ} {x₀ : E} {R L lam₀ Λ₀ c₀ : ℝ} {α Kf : ℝ≥0}
    (ha : 0 < α) (hR : 0 < R) (hL : 0 < L)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hMA : TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    (hf_lip4 : HolderOnWith Kf α f (Metric.closedBall x₀ (4*R)))
    (hf_bounds : ∀ z ∈ Metric.closedBall x₀ (4 * R), lam₀ ≤ f z ∧ f z ≤ Λ₀)
    (hquad_low' : ∀ x ∈ Metric.ball x₀ (2 * R), ∀ z ∈ Metric.ball x (2 * R),
      c₀ * ‖z - x‖ ^ 2 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ)
    (hquad_up : ∀ x z : E, u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ (L/2)*‖z-x‖^2) :
    ∃ ρ l U C₃ C r₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < l ∧ l ≤ U ∧ 0 ≤ C₃ ∧
      0 < C ∧ 0 < r₀ ∧ ∀ x ∈ Metric.ball x₀ R, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ w : E → ℝ, Model (f x) ρ l U C₃ w ∧
          ∀ z ∈ Metric.ball (0:E) 1,
            |w z - (u (x + r • z) - u x - ⟪∇ u x, r • z⟫_ℝ) / r^2| ≤ C * r^(α:ℝ) := by
  obtain ⟨ρ₀,δ₀,C₃,l,U,hρ₀_pos,hρ₀_le,hδ₀_pos,hC₃_nn,hl,hU,hC3_bound⟩ :=
    constant_bounds (n:=m+1) (Nat.succ_pos m) hc₀ hL hlam₀
  let K_ratio := (Kf : ℝ) / lam₀
  have hKr_nn : 0 ≤ K_ratio := div_nonneg (NNReal.coe_nonneg Kf) hlam₀.le
  let C_comp := (L / 2 + 1 + Λ₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + 1) * K_ratio + 1
  have hΛ₀ : 0 < Λ₀ := hlam₀.trans_le (le_trans
    (hf_bounds x₀ (Metric.mem_closedBall_self (by positivity))).1
    (hf_bounds x₀ (Metric.mem_closedBall_self (by positivity))).2)
  have hC_comp_pos : 0 < C_comp := by unfold C_comp; positivity
  have ha' : 0 < (α:ℝ) := by exact_mod_cast ha
  obtain ⟨r₀,hr₀,hR₀,hsmall⟩ := small_power ha' hR
    (show 0 < min 1 (min (1 / (2 * (K_ratio + 1))) (δ₀ / C_comp)) by positivity)
  refine ⟨ρ₀,l,U,C₃,C_comp,r₀,hρ₀_pos,hρ₀_le,hl,hU,hC₃_nn,hC_comp_pos,hr₀,?_⟩
  intro x hx r hr_pos hr
  have hquad_low := hquad_low' x (Metric.ball_subset_ball (by linarith) hx)
  specialize hquad_up x
  have hr_le_R := hr.trans hR₀
  let t := r^(α:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht₀ := (Real.rpow_le_rpow hr_pos.le hr ha'.le).trans hsmall
  have ht₁ : t ≤ 1 := ht₀.trans (min_le_left _ _)
  have ht₂ : K_ratio * t ≤ 1/2 := by
    have hh : t ≤ 1 / (2 * (K_ratio+1)) :=
      ht₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (K_ratio+1))).mp hh]
  have ht₃ : C_comp * t ≤ δ₀ := by
    rw [mul_comm,← le_div_iff₀ hC_comp_pos]
    exact ht₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  set c : ℝ := f x
  have hx_4R : x ∈ Metric.closedBall x₀ (4 * R) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
  have hc_lo : lam₀ ≤ c := (hf_bounds x hx_4R).1
  have hc_hi : c ≤ Λ₀ := (hf_bounds x hx_4R).2
  have hc_pos : 0 < c := hlam₀.trans_le hc_lo
  let u_r : E → ℝ := fun y ↦ (u (x + r • y) - u x - ⟪∇ u x, r • y⟫_ℝ) / r ^ 2
  have hu_r_cont : Continuous u_r := by
    have h1 : Continuous fun y : E ↦ u (x + r • y) :=
      hu_cd.continuous.comp (continuous_const.add (continuous_id.const_smul r))
    have h2 : Continuous fun y : E ↦ ⟪∇ u x, r • y⟫_ℝ :=
      continuous_const.inner (continuous_id.const_smul r)
    exact ((h1.sub continuous_const).sub h2).div_const (r ^ 2)
  have hu_r_quad : ∀ y ∈ Metric.closedBall (0 : E) 1,
      c₀ * ‖y‖ ^ 2 ≤ u_r y ∧ u_r y ≤ (L / 2) * ‖y‖ ^ 2 := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy_ball : x + r • y ∈ Metric.ball x (2 * R) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le]
      calc r * ‖y‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hy hr_pos.le
        _ < 2 * R := by linarith
    have hlow := hquad_low (x + r • y) hy_ball
    have hup := hquad_up (x + r • y)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow] at hlow hup
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    exact ⟨(le_div_iff₀ hr2).2 (by linarith), (div_le_iff₀ hr2).2 (by linarith)⟩
  have hf_bnd_r : ∀ y ∈ Metric.ball (0 : E) 1,
      (1 - K_ratio * t) * c ≤ f (x + r • y) ∧ f (x + r • y) ≤ (1 + K_ratio * t) * c := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hmem4 : x + r • y ∈ Metric.closedBall x₀ (4 * R) := by
      rw [Metric.mem_closedBall]
      calc dist (x + r • y) x₀ ≤ dist (x + r • y) x + dist x x₀ := dist_triangle _ _ _
        _ ≤ r * ‖y‖ + R := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
            exact add_le_add le_rfl (Metric.mem_ball.1 hx).le
        _ ≤ R * 1 + R := by gcongr
        _ ≤ 4 * R := by linarith
    have hlip := hf_lip4.dist_le hmem4 hx_4R
    rw [Real.dist_eq, dist_eq_norm,add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le] at hlip
    have hkf : (Kf:ℝ) * (r * ‖y‖)^(α:ℝ) ≤ K_ratio * t * c := by
      have h1 : (Kf:ℝ) * (r * ‖y‖)^(α:ℝ) ≤ (Kf:ℝ) * t :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by nlinarith : r * ‖y‖ ≤ r) ha'.le) Kf.coe_nonneg
      have h2 : (Kf:ℝ) * t = K_ratio * t * lam₀ := by dsimp only [K_ratio]; field_simp
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hc_lo (mul_nonneg hKr_nn ht.le))
    have habs := abs_le.1 (hlip.trans hkf)
    constructor <;> linarith
  have hMA_r := mongeAmpereMeasure_rescale_bounds hr_pos hMA hf_bnd_r
  obtain ⟨w, hw_cd, hw_conv, hw_pd, hw_det, hw_close⟩ :=
    exists_smooth_const_det_approx hL hc_pos hc_hi ht ht₁ hKr_nn ht₂
      (convexOn_rescale hr_pos hu_conv) hu_r_cont
      (fun y hy ↦ by
        have hq := hu_r_quad y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hsq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        exact ⟨(mul_nonneg hc₀.le (sq_nonneg _)).trans hq.1, hq.2.trans (by nlinarith)⟩)
      hMA_r.1 hMA_r.2
  have H := hC3_bound hc_lo hw_cd hw_conv hw_pd hw_det
    (fun z hz ↦ hu_r_quad z (Metric.ball_subset_closedBall hz))
    (fun z hz ↦ (hw_close z hz).trans ht₃)
  exact ⟨w,⟨hw_cd,fun z hz => hw_det z (Metric.ball_subset_ball (by linarith) hz),
    fun z hz => (H z hz).2,fun z hz => (H z hz).1⟩,hw_close⟩

end GaussFlow.Holder
