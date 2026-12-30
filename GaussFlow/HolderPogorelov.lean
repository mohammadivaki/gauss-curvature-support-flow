/-
Adapted from Google DeepMind PaperLib, Analysis/PDE/MongeAmpere,
via the copy in unified-even-lp-minkowski, commit 296a144d.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license. See Vendor/GaussVendor/LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Basic

import ExtraPaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus
import ExtraPaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.InteriorThirdOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ExtraTauCeti.Analysis.Convex.MongeAmpere.Affine
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.ConstantRhsPogorelov

/-! # The uniform ellipticity constants in the Pogorelov and Calabi estimates

Keep the two constants obtained in the proof of the third derivative
estimate in ConstantRhsPogorelov for use in the Schauder estimate. -/

public section
noncomputable section
open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

open PaperLib.MongeAmpere
namespace GaussFlow.Holder
set_option maxHeartbeats 1600000
section
variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma isSymmetric_hessian_of_contDiffAt {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric := by
  have hgrad : ContDiffAt ℝ 1 (∇ u) x :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) (by norm_num))
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    (hgrad.differentiableAt one_ne_zero).hasFDerivAt

end
section ConvexGradientHelpers

private lemma inner_gradient_le_sub_of_convexOn {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ s f) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hy : y ∈ s)
    (hdiff : DifferentiableAt ℝ f x) :
    ⟪∇ f x, y - x⟫_ℝ ≤ f y - f x := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hgd : HasDerivAt g ⟪∇ f x, y - x⟫_ℝ 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hdiff.hasFDerivAt
    have hval : (fderiv ℝ f x) (y - x) = ⟪∇ f x, y - x⟫_ℝ :=
      TauCeti.dirDeriv_eq_inner_gradient (y - x) f x
    rw [← hval]
    exact hf'.comp_hasDerivAt 0 hlin
  have hsec : ∀ t ∈ Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ f y - f x := fun t ht ↦ by
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv := hf.2 hx hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    simp only [g, zero_smul, add_zero, hpt, smul_eq_mul] at hconv ⊢
    rw [div_le_iff₀ ht.1]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 ⟪∇ f x, y - x⟫_ℝ) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hgd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun t ht ↦ ne_of_gt ht)
    simpa [smul_eq_mul, div_eq_inv_mul] using h1
  exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hsec)

private lemma gradient_norm_le_of_convexOn_ball {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {M r₁ r₂ : ℝ}
    (hr : 0 < r₂ - r₁) (hw_conv : ConvexOn ℝ (Metric.ball 0 r₂) w)
    (hw_diff : ∀ z ∈ Metric.ball 0 r₂, DifferentiableAt ℝ w z)
    (hw_bd : ∀ z ∈ Metric.ball 0 r₂, |w z| ≤ M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.ball 0 r₁) :
    ‖∇ w z‖ ≤ (2 * M) / (r₂ - r₁) := by
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
    Metric.ball_subset_ball (by linarith) hz
  have hM : 0 ≤ M := (abs_nonneg (w z)).trans (hw_bd z hz_ball)
  by_cases h0 : ∇ w z = 0
  · rw [h0, norm_zero]; positivity
  have hz_lt : ‖z‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  set e : EuclideanSpace ℝ (Fin n) := ‖∇ w z‖⁻¹ • ∇ w z
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hstep : ∀ δ : ℝ, 0 < δ → δ < r₂ - r₁ → ‖∇ w z‖ ≤ 2 * M / δ := fun δ hδ hδlt ↦ by
    have hy : z + δ • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z + δ • e‖ ≤ ‖z‖ + ‖δ • e‖ := norm_add_le _ _
        _ = ‖z‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le, he_norm, mul_one]
        _ < r₂ := by linarith
    have hineq := inner_gradient_le_sub_of_convexOn hw_conv hz_ball hy (hw_diff z hz_ball)
    have hinner : ⟪∇ w z, z + δ • e - z⟫_ℝ = δ * ‖∇ w z‖ := by
      rw [add_sub_cancel_left, real_inner_smul_right]; dsimp only [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr h0]
    have hdiff_le : w (z + δ • e) - w z ≤ 2 * M := by
      linarith [(abs_le.mp (hw_bd (z + δ • e) hy)).2, (abs_le.mp (hw_bd z hz_ball)).1]
    rw [hinner] at hineq; rw [le_div_iff₀ hδ]; linarith
  by_contra hgt; push Not at hgt
  have hnorm_pos : 0 < ‖∇ w z‖ := norm_pos_iff.mpr h0
  have hlt : 2 * M < ‖∇ w z‖ * (r₂ - r₁) := (div_lt_iff₀ hr).mp hgt
  have hq_lt : 2 * M / ‖∇ w z‖ < r₂ - r₁ := (div_lt_iff₀ hnorm_pos).mpr (by linarith)
  set δ := (2 * M / ‖∇ w z‖ + (r₂ - r₁)) / 2
  have hδ_pos : 0 < δ := by positivity
  have hle := hstep δ hδ_pos (by dsimp only [δ]; linarith)
  have hmul := (le_div_iff₀ hδ_pos).mp hle
  have hmul' := (div_lt_iff₀ hnorm_pos).mp (show 2 * M / ‖∇ w z‖ < δ by dsimp only [δ]; linarith)
  nlinarith

end ConvexGradientHelpers

theorem constant_bounds {n : ℕ} (hn : 1 ≤ n)
    {c₀ L c_lo : ℝ} (hc₀ : 0 < c₀) (hL : 0 < L) (hclo : 0 < c_lo) :
    ∃ (ρ₀ δ₀ C₃ l U : ℝ), 0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 0 < δ₀ ∧ 0 ≤ C₃ ∧ 0 < l ∧ l ≤ U ∧
      ∀ {w u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ},
        c_lo ≤ c →
        ContDiffOn ℝ ∞ w (Metric.ball 0 1) →
        ConvexOn ℝ (Metric.ball 0 1) w →
        (∀ z ∈ Metric.ball 0 1, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
          0 < ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ) →
        (∀ z ∈ Metric.ball 0 1, (fderiv ℝ (∇ w) z).det = c) →
        (∀ z ∈ Metric.ball 0 1, c₀ * ‖z‖ ^ 2 ≤ u₀ z ∧ u₀ z ≤ (L / 2) * ‖z‖ ^ 2) →
        (∀ z ∈ Metric.ball 0 1, |w z - u₀ z| ≤ δ₀) →
        ∀ z ∈ Metric.ball 0 ρ₀, ‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃ ∧
          ∀ v, l * ‖v‖^2 ≤ ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ ∧
            ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ ≤ U * ‖v‖^2 := by
  let δ₀ : ℝ := c₀ / 8
  let ρ₁ : ℝ := min (1 / 2 : ℝ) (Real.sqrt (c₀ / (4 * L)))
  let ρ₀ : ℝ := ρ₁ / 2
  let M₀ : ℝ := L / 2 + c₀ / 8
  let M₁ : ℝ := (2 * M₀) / (1 - (7 / 8 : ℝ))
  let Λ₂ : ℝ := (4 / c₀) * Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * ((n : ℝ) + 3 * M₁ ^ 2)
  let lam₂ : ℝ := c_lo / Λ₂ ^ (n - 1)
  let Lam : ℝ := max Λ₂ lam₂
  let C_cal : ℝ := TauCeti.calabiConst n lam₂ (ρ₁ ^ 2) (2 * ρ₁) 2 0 0 0
  let C₃ : ℝ := Lam * Real.sqrt Lam * Real.sqrt ((16 / (9 * ρ₁ ^ 4)) * C_cal)
  have hρ₁_pos : 0 < ρ₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hρ₁_le : ρ₁ ≤ 1 / 2 := min_le_left _ _
  have hΛ₂_pos : 0 < Λ₂ := by
    have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [Λ₂]; positivity
  have hlam₂_pos : 0 < lam₂ := by dsimp only [lam₂]; positivity
  have hLam_ge : lam₂ ≤ Lam := le_max_right _ _
  refine ⟨ρ₀, δ₀, C₃, lam₂, Lam, by dsimp only [ρ₀]; linarith, by dsimp only [ρ₀]; linarith,
    by dsimp only [δ₀]; positivity, by dsimp only [C₃]; positivity, hlam₂_pos, hLam_ge, ?_⟩
  intro w u₀ c hc_lo hw_cd hw_conv hpd hpde hu₀ hw_close z hz
  have hc_pos : 0 < c := hclo.trans_le hc_lo
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ Metric.ball 0 1 | w y < c₀ / 2}
  have hS_open : IsOpen S := hw_cd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hS_sub_78 : S ⊆ Metric.ball 0 (7 / 8 : ℝ) := by
    intro y hy; rw [Metric.mem_ball, dist_zero_right]; by_contra hge; push Not at hge
    have hu_ge : c₀ * (7 / 8 : ℝ) ^ 2 ≤ u₀ y := by
      have h1 := (hu₀ y hy.1).1; have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      nlinarith
    have hw_ge : u₀ y - δ₀ ≤ w y := by linarith [(abs_le.mp (hw_close y hy.1)).1]
    dsimp only [δ₀] at hw_ge; nlinarith [hy.2]
  have hS_cl : closure S ⊆ Metric.ball 0 1 :=
    (closure_mono hS_sub_78).trans (closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by norm_num)))
  have hS_fr : ∀ y ∈ frontier S, w y = c₀ / 2 := by
    intro y hy
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hS_cl hy.1
    have hle : w y ≤ c₀ / 2 := by
      obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hy.1
      have hcont : ContinuousAt w y :=
        hw_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hy_ball)
      exact le_of_tendsto (hcont.tendsto.comp hseq_lim)
        (Filter.Eventually.of_forall fun k ↦ (hseq_mem k).2.le)
    have hge : c₀ / 2 ≤ w y := by
      by_contra hlt; push Not at hlt
      exact hy.2 (hS_open.interior_eq.symm ▸ ⟨hy_ball, hlt⟩)
    linarith
  have hρ₁_sq : ρ₁ ^ 2 ≤ c₀ / (4 * L) := by
    have h1 := mul_self_le_mul_self hρ₁_pos.le (min_le_right (1 / 2 : ℝ) _)
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at h1
  have hball_ρ₁_le : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ₁,
      y ∈ Metric.ball 0 1 ∧ w y ≤ c₀ / 4 := by
    intro y hy
    have hy_norm : ‖y‖ ≤ ρ₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hu_le : u₀ y ≤ c₀ / 8 := by
      have h1 := (hu₀ y hy_ball).2
      have hsq : ‖y‖ ^ 2 ≤ ρ₁ ^ 2 := by nlinarith [norm_nonneg y]
      have h2 : (L / 2) * ρ₁ ^ 2 ≤ c₀ / 8 := by
        have hm := mul_le_mul_of_nonneg_left hρ₁_sq (by positivity : (0 : ℝ) ≤ L / 2)
        have heq : (L / 2) * (c₀ / (4 * L)) = c₀ / 8 := by field_simp [hL.ne']; ring
        linarith
      nlinarith
    have h1 := (abs_le.mp (hw_close y hy_ball)).2; dsimp only [δ₀] at h1
    exact ⟨hy_ball, by linarith⟩
  have hw_abs : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |w y| ≤ M₀ := by
    intro y hy
    have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hsq_le : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hu_lo : 0 ≤ u₀ y := by nlinarith [(hu₀ y hy).1, sq_nonneg ‖y‖]
    have hu_hi : u₀ y ≤ L / 2 := by nlinarith [(hu₀ y hy).2]
    have hcl := abs_le.mp (hw_close y hy)
    rw [abs_le]; dsimp only [M₀, δ₀] at hcl ⊢; constructor <;> linarith
  have hw_grad_bd : ∀ y ∈ S, ‖∇ w y‖ ≤ M₁ := fun y hy ↦
    gradient_norm_le_of_convexOn_ball (r₁ := 7 / 8) (r₂ := 1) (by norm_num) hw_conv
      (fun x hx ↦ (hw_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      hw_abs (hS_sub_78 hy)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y - c₀ / 2
  have hgrad_v : ∇ v = ∇ w := by
    ext y
    have hfv : fderiv ℝ v y = fderiv ℝ w y := by
      change fderiv ℝ (fun x ↦ w x + -(c₀ / 2)) y = fderiv ℝ w y; exact fderiv_add_const _
    simp [gradient, hfv]
  have hpog := pogorelov_hessian_bound_of_const_det hn isOpen_ball hS_open
    (Metric.isBounded_ball.subset hS_sub_78) hS_cl (v := v) (c := c) (M₁ := M₁)
    (hw_cd.sub contDiffOn_const) hc_pos (by dsimp only [M₁, M₀]; positivity)
    (fun y hy ↦ by simp only [v]; linarith [hy.2])
    (fun y hy ↦ by simp only [v]; linarith [hS_fr y hy])
    (fun y hy ξ hξ ↦ by rw [hgrad_v]; exact hpd y hy.1 ξ hξ)
    (fun y hy ↦ by rw [hgrad_v]; exact hpde y hy.1)
    (fun y hy ↦ by rw [hgrad_v]; exact hw_grad_bd y hy)
  have hHess_bounds : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam₂ * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ w) y ξ, ξ⟫_ℝ ∧
        ⟪fderiv ℝ (∇ w) y ξ, ξ⟫_ℝ ≤ Lam * ‖ξ‖ ^ 2 := by
    intro y hy ξ
    have hy_prop := hball_ρ₁_le y (Metric.ball_subset_closedBall hy)
    have hyS : y ∈ S := ⟨hy_prop.1, by linarith [hy_prop.2]⟩
    have hup_Λ₂ : ∀ ζ : EuclideanSpace ℝ (Fin n), ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ ≤ Λ₂ * ‖ζ‖ ^ 2 := by
      intro ζ
      have hp := hpog y hyS ζ; rw [hgrad_v] at hp
      have hgap : c₀ / 4 ≤ -v y := by simp only [v]; linarith [hy_prop.2]
      have hpos : 0 ≤ ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ := by
        by_cases hζ : ζ = 0
        · subst hζ; simp
        · exact (hpd y hyS.1 ζ hζ).le
      have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hgap hpos).trans hp)
        (show (0 : ℝ) ≤ 4 / c₀ by positivity)
      have hlhs : (4 / c₀) * ((c₀ / 4) * ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ) =
          ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ := by field_simp [hc₀.ne']
      rw [hlhs] at h2; dsimp only [Λ₂]; linarith
    have hlow : lam₂ * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ w) y ξ, ξ⟫_ℝ :=
      TauCeti.hessian_lower_bound_of_upper_and_det hn
        (isSymmetric_hessian_of_contDiffAt
          ((hw_cd.contDiffAt (isOpen_ball.mem_nhds hyS.1)).of_le (by norm_num)))
        (fun ζ hζ ↦ hpd y hyS.1 ζ hζ) hΛ₂_pos hup_Λ₂ hclo (by rw [hpde y hyS.1]; exact hc_lo) ξ
    exact ⟨hlow, (hup_Λ₂ ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  refine ⟨?_,hHess_bounds z (ball_subset_ball (show ρ₀ ≤ ρ₁ by dsimp [ρ₀]; linarith) hz)⟩
  have hcal := TauCeti.calabi_ball_bound_of_mongeAmpere hn isOpen_ball hρ₁_pos
    (Metric.closedBall_subset_ball (by linarith : ρ₁ < 1))
    (u := w) (f := fun _ ↦ Real.log c)
    (hw_cd.of_le (by norm_num)) contDiffOn_const hpd
    (fun y hy ↦ by rw [hpde y (Metric.ball_subset_ball (by linarith) hy)])
    (lam := lam₂) (Lam := Lam) (M_f2 := 0) (M_f3 := 0)
    hlam₂_pos hLam_ge le_rfl le_rfl hHess_bounds
    (fun y _ ↦ by rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp)
    (fun y _ ↦ by rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp)
    z hz
  simpa only [C₃, C_cal, mul_zero] using hcal.2

end GaussFlow.Holder
