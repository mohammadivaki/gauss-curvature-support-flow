-- Adapted from ExtraPaperLib.Analysis.PDE.MongeAmpere.InteriorHolderRegularity in UnifiedFlow.
-- The Hölder exponent is arbitrary and positive.
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Holder
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Basic

import ExtraPaperLib.Analysis.PDE.MongeAmpere.ConstantDetApproximation
import ExtraPaperLib.Analysis.PDE.MongeAmpere.ConstantRhsPogorelov
import ExtraPaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal Real RealInnerProductSpace

open PaperLib.MongeAmpere

namespace GaussFlow.Holder

section SingleShotAndDyadic

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Dyadic `C^{2, α}` iteration: given a uniform `O(t^{2+α})` symmetric quadratic approximation
at every scale `0 < t ≤ t_*`, extract the limiting symmetric Hessian `A_∞` with uniform
`O(‖h‖^{2+α})` Taylor remainder. -/
lemma exists_limit_hessian_of_single_shot {u : E → ℝ} {x : E} {L t_star C_q : ℝ} {α : ℝ} (hα : 0 < α)
    (hL : 0 < L) (ht_star : 0 < t_star) (hC_q : 0 ≤ C_q)
    (hquad_upper : ∀ h : E, |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ| ≤ (L / 2) * ‖h‖ ^ 2)
    (happrox : ∀ t : ℝ, 0 < t → t ≤ t_star →
      ∃ (a : ℝ) (b : E) (A : E →L[ℝ] E),
        (∀ v w : E, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) ∧
        ∀ h : E, ‖h‖ ≤ t →
          |(u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
            (a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ)| ≤ C_q * t ^ (2 + α)) :
    ∃ A_inf : E →L[ℝ] E,
      (∀ v w : E, ⟪A_inf v, w⟫_ℝ = ⟪v, A_inf w⟫_ℝ) ∧
      ∀ h : E, ‖h‖ ≤ t_star →
        |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ| ≤
          ((2 + 4 / (1 - (2 : ℝ) ^ (-(1 + α))) +
            16 / (1 - (2 : ℝ) ^ (-α))) * C_q * (2 : ℝ) ^ (2 + α)) *
            ‖h‖ ^ (2 + α) := by
  let t : ℕ → ℝ := fun k ↦ t_star / (2 : ℝ) ^ k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp only [t]; positivity
  have ht_le : ∀ k, t k ≤ t_star := fun k ↦
    div_le_self ht_star.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have ht_succ : ∀ k, t (k + 1) = t k / 2 := fun k ↦ by dsimp only [t]; rw [pow_succ, div_div]
  have ht_tend0 : Tendsto t atTop (𝓝 0) := by
    have : t = fun k ↦ t_star * ((1 / 2 : ℝ) ^ k) := funext fun k ↦ by
      simp [t, div_eq_mul_inv, inv_pow]
    rw [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul t_star
  choose a b A hAsymm hP using fun k ↦ happrox (t k) (ht_pos k) (ht_le k)
  have hdiff : ∀ k : ℕ,
      |a k - a (k + 1)| ≤ 2 * C_q * (t k) ^ (2 + α) ∧
      ‖b k - b (k + 1)‖ ≤ 4 * C_q * (t k) ^ (1 + α) ∧
      ‖A k - A (k + 1)‖ ≤ 32 * C_q * (t k) ^ α := fun k ↦ by
    have htk := ht_pos k
    have htk1 := ht_pos (k + 1)
    have htk1_le : t (k + 1) ≤ t k := by rw [ht_succ]; linarith
    have hbound : ∀ h : E, ‖h‖ ≤ t (k + 1) →
        |(a k - a (k + 1)) + ⟪b k - b (k + 1), h⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(A k - A (k + 1)) h, h⟫_ℝ| ≤
        2 * C_q * (t k) ^ (2 + α) := fun h hh ↦ by
      have h1 := hP k h (hh.trans htk1_le)
      have h2 := hP (k + 1) h hh
      have hrpow_le : (t (k + 1)) ^ (2 + α) ≤ (t k) ^ (2 + α) :=
        Real.rpow_le_rpow htk1.le htk1_le (by linarith)
      have hcomb : (a k - a (k + 1)) + ⟪b k - b (k + 1), h⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(A k - A (k + 1)) h, h⟫_ℝ =
          ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
            (a (k + 1) + ⟪b (k + 1), h⟫_ℝ + (1 / 2 : ℝ) * ⟪A (k + 1) h, h⟫_ℝ)) -
          ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
            (a k + ⟪b k, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k h, h⟫_ℝ)) := by
        simp only [inner_sub_left, sub_apply]; ring
      rw [hcomb]
      exact (abs_sub _ _).trans (by nlinarith)
    have hsymm_diff : ∀ v w : E, ⟪(A k - A (k + 1)) v, w⟫_ℝ = ⟪v, (A k - A (k + 1)) w⟫_ℝ :=
      fun v w ↦ by
        simp only [sub_apply, inner_sub_left, inner_sub_right]
        rw [hAsymm k v w, hAsymm (k + 1) v w]
    have hq := quadratic_poly_norm_bounds htk1 (by positivity) hsymm_diff hbound
    refine ⟨hq.1, hq.2.1.trans (le_of_eq ?_), hq.2.2.trans (le_of_eq ?_)⟩
    · rw [ht_succ, show (t k) ^ (2 + α) = (t k) ^ (1 + α) * t k by
        rw [← Real.rpow_add_one htk.ne']; congr 1; ring]; field_simp; ring
    · rw [ht_succ, show (t k) ^ (2 + α) = (t k) ^ α * (t k) ^ (2 : ℝ) by
        rw [← Real.rpow_add htk]; congr 1; ring, Real.rpow_two]; field_simp; ring
  set rA : ℝ := (2 : ℝ) ^ (-α)
  set rb : ℝ := (2 : ℝ) ^ (-(1 + α))
  have hrA_lt1 : rA < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrb_lt1 : rb < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht_rpow : ∀ (p : ℝ) (k : ℕ), (t k) ^ p = (t_star ^ p) * ((2 : ℝ) ^ (-p)) ^ k := fun p k ↦ by
    dsimp only [t]
    rw [Real.div_rpow ht_star.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-p)), ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hA_step : ∀ k : ℕ, dist (A k) (A (k + 1)) ≤
      (32 * C_q * t_star ^ α) * rA ^ k := fun k ↦ by
    rw [dist_eq_norm]
    exact (hdiff k).2.2.trans (le_of_eq (by rw [ht_rpow α k]; ring))
  obtain ⟨A_inf, hA_tend⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric rA _ hrA_lt1 hA_step)
  have hA_inf_symm : ∀ v w : E, ⟪A_inf v, w⟫_ℝ = ⟪v, A_inf w⟫_ℝ := fun v w ↦ by
    have h1 : Tendsto (fun k ↦ ⟪A k v, w⟫_ℝ) atTop (𝓝 ⟪A_inf v, w⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ E v).continuous.tendsto A_inf).comp hA_tend).inner
        tendsto_const_nhds
    have h2 : Tendsto (fun k ↦ ⟪v, A k w⟫_ℝ) atTop (𝓝 ⟪v, A_inf w⟫_ℝ) :=
      tendsto_const_nhds.inner
        (((ContinuousLinearMap.apply ℝ E w).continuous.tendsto A_inf).comp hA_tend)
    rw [show (fun k ↦ ⟪A k v, w⟫_ℝ) = fun k ↦ ⟪v, A k w⟫_ℝ from funext fun k ↦ hAsymm k v w] at h1
    exact tendsto_nhds_unique h1 h2
  have hA_tail : ∀ k : ℕ, ‖A k - A_inf‖ ≤
      (32 * C_q / (1 - rA)) * (t k) ^ α := fun k ↦ by
    have h := dist_le_of_le_geometric_of_tendsto rA _ hrA_lt1 hA_step hA_tend k
    rw [dist_eq_norm] at h
    exact h.trans (le_of_eq (by rw [ht_rpow α k]; ring))
  have hb_tend0 : Tendsto b atTop (𝓝 0) := by
    have hb_crude : ∀ k : ℕ, ‖b k‖ ≤ C_q * (t k) ^ (1 + α) + (L / 2) * t k := fun k ↦ by
      have htk := ht_pos k
      have hinner : ∀ h : E, ‖h‖ ≤ t k →
          |⟪b k, h⟫_ℝ| ≤ C_q * (t k) ^ (2 + α) + (L / 2) * (t k) ^ 2 := fun h hh ↦ by
        have h1 := hP k h hh
        have h2 := hP k (-h) (by simpa using hh)
        have hu1 : |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ| ≤ (L / 2) * (t k) ^ 2 :=
          (hquad_upper h).trans (by gcongr)
        have hu2 : |u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ| ≤ (L / 2) * (t k) ^ 2 := by
          refine (hquad_upper (-h)).trans ?_
          rw [norm_neg]
          gcongr
        set e1 : ℝ := (u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
          (a k + ⟪b k, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k h, h⟫_ℝ)
        set e2 : ℝ := (u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) -
          (a k + ⟪b k, -h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k (-h), -h⟫_ℝ)
        have hcomb : 2 * ⟪b k, h⟫_ℝ =
            ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) - e1) -
            ((u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) - e2) := by
          dsimp only [e1, e2]; simp only [inner_neg_right, map_neg, inner_neg_left, neg_neg]; ring
        have h2b : |2 * ⟪b k, h⟫_ℝ| ≤ 2 * (C_q * (t k) ^ (2 + α) + (L / 2) * (t k) ^ 2) := by
          rw [hcomb]
          have := abs_sub ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) - e1)
            ((u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) - e2)
          have := abs_sub (u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) e1
          have := abs_sub (u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) e2
          linarith
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2b
        linarith
      by_cases hbk : b k = 0
      · rw [hbk, norm_zero]; positivity
      · have hbn : 0 < ‖b k‖ := norm_pos_iff.2 hbk
        have hi := hinner ((t k / ‖b k‖) • b k) (by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg htk.le hbn.le), div_mul_cancel₀ _ hbn.ne'])
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          show t k / ‖b k‖ * ‖b k‖ ^ 2 = t k * ‖b k‖ by field_simp,
          abs_of_nonneg (mul_nonneg htk.le hbn.le)] at hi
        have hdiv : ‖b k‖ ≤ (C_q * (t k) ^ (2 + α) + (L / 2) * (t k) ^ 2) / t k :=
          (le_div_iff₀ htk).2 (by linarith)
        refine hdiv.trans (le_of_eq ?_)
        rw [show (t k) ^ (2 + α) = (t k) ^ (1 + α) * t k by
          rw [← Real.rpow_add_one htk.ne']; congr 1; ring]; field_simp
    have hrhs_tend0 : Tendsto (fun k ↦ C_q * (t k) ^ (1 + α) + (L / 2) * t k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (t k) ^ (1 + α)) atTop (𝓝 ((0 : ℝ) ^ (1 + α))) :=
        ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 + α)).tendsto 0).comp ht_tend0
      rw [Real.zero_rpow (by linarith)] at h1
      simpa using (h1.const_mul C_q).add (ht_tend0.const_mul (L / 2))
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun k ↦ norm_nonneg _) hb_crude hrhs_tend0)
  have hb_step : ∀ k : ℕ, dist (b k) (b (k + 1)) ≤
      (4 * C_q * t_star ^ (1 + α)) * rb ^ k := fun k ↦ by
    rw [dist_eq_norm]
    exact (hdiff k).2.1.trans (le_of_eq (by rw [ht_rpow (1 + α) k]; ring))
  have hb_tail : ∀ k : ℕ, ‖b k‖ ≤ (4 * C_q / (1 - rb)) * (t k) ^ (1 + α) := fun k ↦ by
    have h := dist_le_of_le_geometric_of_tendsto rb _ hrb_lt1 hb_step hb_tend0 k
    rw [dist_zero_right] at h
    exact h.trans (le_of_eq (by rw [ht_rpow (1 + α) k]; ring))
  have ha_bound : ∀ k : ℕ, |a k| ≤ C_q * (t k) ^ (2 + α) := fun k ↦ by
    simpa [abs_neg] using hP k 0 (by simp [(ht_pos k).le])
  refine ⟨A_inf, hA_inf_symm, fun h hh ↦ ?_⟩
  by_cases hh0 : h = 0
  · subst hh0; simp [Real.zero_rpow (by linarith : (2 + α) ≠ 0)]
  · have hhn : 0 < ‖h‖ := norm_pos_iff.2 hh0
    have hex_lt : ∃ N : ℕ, t N < ‖h‖ := (ht_tend0.eventually (gt_mem_nhds hhn)).exists
    classical
    let N := Nat.find hex_lt
    have hN_lt : t N < ‖h‖ := Nat.find_spec hex_lt
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0] at hN_lt; simp only [t, pow_zero, div_one] at hN_lt; linarith
    set k : ℕ := N - 1
    have hle_k : ‖h‖ ≤ t k := not_lt.1 (Nat.find_min hex_lt (Nat.sub_lt hN_pos one_pos))
    have hgt_k1 : t (k + 1) < ‖h‖ := by rwa [show k + 1 = N from Nat.sub_add_cancel hN_pos]
    have htk_lt : t k < 2 * ‖h‖ := by rw [ht_succ] at hgt_k1; linarith
    have htk := ht_pos k
    have hstep1 := hP k h hle_k
    have hb_term : |⟪b k, h⟫_ℝ| ≤ (4 * C_q / (1 - rb)) * (t k) ^ (2 + α) := by
      have : 0 < 1 - rb := sub_pos.2 hrb_lt1
      calc |⟪b k, h⟫_ℝ| ≤ ‖b k‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ ((4 * C_q / (1 - rb)) * (t k) ^ (1 + α)) * t k :=
            mul_le_mul (hb_tail k) hle_k hhn.le (by positivity)
        _ = (4 * C_q / (1 - rb)) * (t k) ^ (2 + α) := by
            rw [mul_assoc, ← Real.rpow_add_one htk.ne']; congr 2; ring
    have hA_term : |(1 / 2 : ℝ) * ⟪(A k - A_inf) h, h⟫_ℝ| ≤
        (16 * C_q / (1 - rA)) * (t k) ^ (2 + α) := by
      have h1 : |⟪(A k - A_inf) h, h⟫_ℝ| ≤ ‖A k - A_inf‖ * ‖h‖ ^ 2 := by
        calc |⟪(A k - A_inf) h, h⟫_ℝ| ≤ ‖(A k - A_inf) h‖ * ‖h‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A k - A_inf‖ * ‖h‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right ((A k - A_inf).le_opNorm h) hhn.le
          _ = ‖A k - A_inf‖ * ‖h‖ ^ 2 := by ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1rA : 0 < 1 - rA := sub_pos.2 hrA_lt1
      have hsq : ‖h‖ ^ 2 ≤ (t k) ^ 2 := by nlinarith
      calc (1 / 2 : ℝ) * |⟪(A k - A_inf) h, h⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (((32 * C_q / (1 - rA)) * (t k) ^ α) * (t k) ^ 2) := by
            have := mul_le_mul (hA_tail k) hsq (sq_nonneg _) (by positivity); linarith
        _ = (16 * C_q / (1 - rA)) * (t k) ^ (2 + α) := by
            have : (t k) ^ α * (t k) ^ 2 = (t k) ^ (2 + α) := by
              rw [← Real.rpow_two, ← Real.rpow_add htk]; congr 1; ring
            rw [mul_assoc, this]; ring
    set e_k : ℝ := (u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
      (a k + ⟪b k, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k h, h⟫_ℝ)
    have hsplit : u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ =
        ((e_k + a k) + ⟪b k, h⟫_ℝ) + (1 / 2 : ℝ) * ⟪(A k - A_inf) h, h⟫_ℝ := by
      dsimp only [e_k]; simp only [sub_apply, inner_sub_left]; ring
    have htri : |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ| ≤
        (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (t k) ^ (2 + α) := by
      rw [hsplit]
      have h1 := abs_add_le ((e_k + a k) + ⟪b k, h⟫_ℝ) ((1 / 2 : ℝ) * ⟪(A k - A_inf) h, h⟫_ℝ)
      have h2 := abs_add_le (e_k + a k) ⟪b k, h⟫_ℝ
      have h3 := abs_add_le e_k (a k)
      have ha_k := ha_bound k
      have hek : |e_k| ≤ C_q * (t k) ^ (2 + α) := hstep1
      have hsum : C_q * (t k) ^ (2 + α) + C_q * (t k) ^ (2 + α) +
          (4 * C_q / (1 - rb)) * (t k) ^ (2 + α) +
          (16 * C_q / (1 - rA)) * (t k) ^ (2 + α) =
          (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (t k) ^ (2 + α) := by ring
      linarith
    have hpow_le : (t k) ^ (2 + α) ≤ (2 : ℝ) ^ (2 + α) * ‖h‖ ^ (2 + α) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hhn.le]
      exact Real.rpow_le_rpow htk.le htk_lt.le (by linarith)
    have hcoeff_nn : 0 ≤ (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q := by
      have : 0 < 1 - rb := sub_pos.2 hrb_lt1
      have : 0 < 1 - rA := sub_pos.2 hrA_lt1
      positivity
    calc |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ|
        ≤ (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (t k) ^ (2 + α) := htri
      _ ≤ (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q *
            ((2 : ℝ) ^ (2 + α) * ‖h‖ ^ (2 + α)) :=
          mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
      _ = ((2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (2 : ℝ) ^ (2 + α)) *
            ‖h‖ ^ (2 + α) := by ring

/-- Two-point comparison from a uniform `O(‖h‖^{2+α})` symmetric quadratic Taylor expansion
on `ball x₀ R`, yielding `HasFDerivAt (∇ u) (A x) x` and `α`-Hölder continuity of `A`. -/
lemma two_point_grad_hessian_of_quad_taylor {u : E → ℝ} {A : E → (E →L[ℝ] E)}
    {x₀ : E} {R t_star C_7 : ℝ} {α : ℝ} (hα : 0 < α) (ht_star : 0 < t_star) (hC_7 : 0 ≤ C_7)
    (hA_symm : ∀ x ∈ Metric.ball x₀ R, ∀ v w : E, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hA_tay : ∀ x ∈ Metric.ball x₀ R, ∀ h : E, ‖h‖ ≤ t_star →
      |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A x h, h⟫_ℝ| ≤
        C_7 * ‖h‖ ^ (2 + α)) :
    (∀ x ∈ Metric.ball x₀ R, HasFDerivAt (∇ u) (A x) x) ∧
    (∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, ‖y - x‖ ≤ t_star / 2 →
      ‖A y - A x‖ ≤ 4 * (C_7 * (1 + (2 : ℝ) ^ (2 + α))) * ‖y - x‖ ^ α) := by
  set C_two : ℝ := C_7 * (1 + (2 : ℝ) ^ (2 + α))
  have htwo : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, ‖y - x‖ ≤ t_star / 2 →
      ‖∇ u y - ∇ u x - A x (y - x)‖ ≤ C_two * ‖y - x‖ ^ (1 + α) ∧
      ‖A y - A x‖ ≤ 4 * C_two * ‖y - x‖ ^ α := by
    intro x hx y hy hdist
    by_cases hyx : y = x
    · subst hyx
      simp [Real.zero_rpow (by linarith : (1 + α) ≠ 0), Real.zero_rpow hα.ne']
    · set v : E := y - x
      set d : ℝ := ‖v‖
      have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have hbound : ∀ z : E, ‖z‖ ≤ d →
          |(u y - u x - ⟪∇ u x, v⟫_ℝ - (1 / 2 : ℝ) * ⟪A x v, v⟫_ℝ) +
            ⟪∇ u y - ∇ u x - A x v, z⟫_ℝ +
            (1 / 2 : ℝ) * ⟪(A y - A x) z, z⟫_ℝ| ≤ C_two * d ^ (2 + α) := by
        intro z hz
        have h1 := hA_tay y hy z (hz.trans (by linarith))
        have h2 := hA_tay x hx (v + z) ((norm_add_le v z).trans (by linarith))
        rw [show x + (v + z) = y + z by dsimp only [v]; abel] at h2
        have hsymm_x : ⟪A x z, v⟫_ℝ = ⟪A x v, z⟫_ℝ := by rw [hA_symm x hx z v, real_inner_comm]
        have hcomb : (u y - u x - ⟪∇ u x, v⟫_ℝ - (1 / 2 : ℝ) * ⟪A x v, v⟫_ℝ) +
            ⟪∇ u y - ∇ u x - A x v, z⟫_ℝ +
            (1 / 2 : ℝ) * ⟪(A y - A x) z, z⟫_ℝ =
            (u (y + z) - u x - ⟪∇ u x, v + z⟫_ℝ - (1 / 2 : ℝ) * ⟪A x (v + z), v + z⟫_ℝ) -
            (u (y + z) - u y - ⟪∇ u y, z⟫_ℝ - (1 / 2 : ℝ) * ⟪A y z, z⟫_ℝ) := by
          simp only [map_add, sub_apply, inner_add_left, inner_add_right, inner_sub_left]; linarith
        rw [hcomb]
        have hz_pow : ‖z‖ ^ (2 + α) ≤ d ^ (2 + α) :=
          Real.rpow_le_rpow (norm_nonneg _) hz (by linarith)
        have hvz_pow : ‖v + z‖ ^ (2 + α) ≤ (2 : ℝ) ^ (2 + α) * d ^ (2 + α) := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le]
          exact Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le v z).trans (by linarith))
            (by linarith)
        exact (abs_sub _ _).trans <| (add_le_add h2 h1).trans (by dsimp only [C_two]; nlinarith)
      have hsymm_diff : ∀ w₁ w₂ : E, ⟪(A y - A x) w₁, w₂⟫_ℝ = ⟪w₁, (A y - A x) w₂⟫_ℝ :=
        fun w₁ w₂ ↦ by
          simp only [sub_apply, inner_sub_left, inner_sub_right]
          rw [hA_symm y hy w₁ w₂, hA_symm x hx w₁ w₂]
      have hq := quadratic_poly_norm_bounds hd_pos (by positivity) hsymm_diff hbound
      refine ⟨hq.2.1.trans (le_of_eq ?_), hq.2.2.trans (le_of_eq ?_)⟩
      · rw [show d ^ (2 + α) = d ^ (1 + α) * d by
          rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring]; field_simp
      · rw [show d ^ (2 + α) = d ^ α * d ^ (2 : ℝ) by
          rw [← Real.rpow_add hd_pos]; congr 1; ring, Real.rpow_two]; field_simp
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hdist ↦ (htwo x hx y hy hdist).2⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  have hpow_tend : Tendsto (fun h : E ↦ C_two * ‖h‖ ^ α) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : E ↦ ‖h‖ ^ α) (𝓝 0) (𝓝 ((0 : ℝ) ^ α)) :=
      ((Real.continuous_rpow_const (hα.le)).tendsto 0).comp
        (by simpa using continuous_norm.tendsto (0 : E))
    rw [Real.zero_rpow (by linarith)] at h1
    simpa using h1.const_mul C_two
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ₁ (half_pos ht_star)),
    hpow_tend.eventually (gt_mem_nhds hε)] with h hh hεh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hxh : x + h ∈ Metric.ball x₀ R := hsub₁ <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_le (min_le_left _ _)
  have hbound := (htwo x hx (x + h) hxh (by
    rw [add_sub_cancel_left]; exact (hh.trans_le (min_le_right _ _)).le)).1
  rw [add_sub_cancel_left] at hbound
  by_cases hh0 : h = 0
  · simp [hh0]
  · have hhn : 0 < ‖h‖ := norm_pos_iff.2 hh0
    rw [show ‖h‖ ^ (1 + α) = ‖h‖ ^ α * ‖h‖ by
      rw [← Real.rpow_add_one hhn.ne']; congr 1; ring] at hbound
    calc ‖∇ u (x + h) - ∇ u x - A x h‖
        ≤ (C_two * ‖h‖ ^ α) * ‖h‖ := by linarith
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hεh.le hhn.le

end SingleShotAndDyadic

end GaussFlow.Holder
