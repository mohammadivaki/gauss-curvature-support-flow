/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxiang Hu, Mohammad N. Ivaki,
   "Stability of the cone-volume measure with near constant density", arXiv:2408.06172v2,
   https://arxiv.org/abs/2408.06172, DOI: https://doi.org/10.1093/imrn/rnaf062. Original paper
   copyright (c) 2024–2025 the author(s). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

/-
Copyright (c) 2026 Formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalization contributors
-/
module

public import GaussPaper.Geometry.Riemannian.HessianStructuralInequality
public import Papers.arxiv_2408_06172.SphereMoments

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GaussPaper.Geometry.Riemannian.HessianBochnerIdentities
import GaussTau.Analysis.Calculus.BumpFunction.DerivativeApproximation
import GaussTau.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import GaussTau.Geometry.Manifold.Riemannian.Sphere.Curvature

public section

noncomputable section

namespace Papers.arxiv_2408_06172

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix


attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

private lemma riemannian_int_add {n : ℕ} (f g : Sph n → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x : Sph n, (f x + g x) ∂riemannianVolume (𝓡 n) (Sph n) =
      (∫ x : Sph n, f x ∂riemannianVolume (𝓡 n) (Sph n)) +
        ∫ x : Sph n, g x ∂riemannianVolume (𝓡 n) (Sph n) :=
  integral_add (f := f) (g := g)
    (RiemannianGeometry.integrable_continuous_compact (𝓡 n) hf)
    (RiemannianGeometry.integrable_continuous_compact (𝓡 n) hg)

private lemma riemannian_int_sub {n : ℕ} (f g : Sph n → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x : Sph n, (f x - g x) ∂riemannianVolume (𝓡 n) (Sph n) =
      (∫ x : Sph n, f x ∂riemannianVolume (𝓡 n) (Sph n)) -
        ∫ x : Sph n, g x ∂riemannianVolume (𝓡 n) (Sph n) :=
  integral_sub (f := f) (g := g)
    (RiemannianGeometry.integrable_continuous_compact (𝓡 n) hf)
    (RiemannianGeometry.integrable_continuous_compact (𝓡 n) hg)

private lemma riemannian_int_sq_add_three {n : ℕ} (f g h : Sph n → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : ∫ x : Sph n, f x * g x ∂riemannianVolume (𝓡 n) (Sph n) = 0)
    (hfh : ∫ x : Sph n, f x * h x ∂riemannianVolume (𝓡 n) (Sph n) = 0)
    (hgh : ∫ x : Sph n, g x * h x ∂riemannianVolume (𝓡 n) (Sph n) = 0) :
    ∫ x : Sph n, (f x + g x + h x) ^ 2 ∂riemannianVolume (𝓡 n) (Sph n) =
      (∫ x : Sph n, f x ^ 2 ∂riemannianVolume (𝓡 n) (Sph n)) +
        (∫ x : Sph n, g x ^ 2 ∂riemannianVolume (𝓡 n) (Sph n)) +
        (∫ x : Sph n, h x ^ 2 ∂riemannianVolume (𝓡 n) (Sph n)) := by
  have hexp : (fun x : Sph n ↦ (f x + g x + h x) ^ 2) =
      fun x ↦ ((f x ^ 2 + g x ^ 2 + h x ^ 2) + 2 * (f x * g x)) +
        (2 * (f x * h x) + 2 * (g x * h x)) := funext fun x ↦ by ring
  rw [hexp,
    riemannian_int_add (fun x ↦ (f x ^ 2 + g x ^ 2 + h x ^ 2) + 2 * (f x * g x))
      (fun x ↦ 2 * (f x * h x) + 2 * (g x * h x))
      ((((hf.pow 2).add (hg.pow 2)).add (hh.pow 2)).add (continuous_const.mul (hf.mul hg)))
      ((continuous_const.mul (hf.mul hh)).add (continuous_const.mul (hg.mul hh))),
    riemannian_int_add (fun x ↦ f x ^ 2 + g x ^ 2 + h x ^ 2) (fun x ↦ 2 * (f x * g x))
      (((hf.pow 2).add (hg.pow 2)).add (hh.pow 2)) (continuous_const.mul (hf.mul hg)),
    riemannian_int_add (fun x ↦ f x ^ 2 + g x ^ 2) (fun x ↦ h x ^ 2)
      ((hf.pow 2).add (hg.pow 2)) (hh.pow 2),
    riemannian_int_add (fun x ↦ f x ^ 2) (fun x ↦ g x ^ 2) (hf.pow 2) (hg.pow 2),
    riemannian_int_add (fun x ↦ 2 * (f x * h x)) (fun x ↦ 2 * (g x * h x))
      (continuous_const.mul (hf.mul hh)) (continuous_const.mul (hg.mul hh)),
    integral_const_mul (2 : ℝ) (fun x : Sph n ↦ f x * g x),
    integral_const_mul (2 : ℝ) (fun x : Sph n ↦ f x * h x),
    integral_const_mul (2 : ℝ) (fun x : Sph n ↦ g x * h x), hfg, hfh, hgh]
  ring

/-! ### Section 1: Integrated Bochner inequality on $\mathbb{S}^n$ -/

section SphereBochner

variable {n : ℕ}

/-- Integrated Bochner inequality on the round sphere $\mathbb{S}^n$ (`1 ≤ n`): for every smooth
$w : \mathbb{S}^n \to \mathbb{R}$,
$\int_{\mathbb{S}^n} |\bar{\nabla}^2 w|_{\mathrm{HS}}^2 \, dV \le
\int_{\mathbb{S}^n} (\bar{\Delta} w)^2 \, dV$. -/
theorem integral_hessianSqNorm_le_integral_laplaceBeltrami_sq (hn : 1 ≤ n)
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w) :
    ∫ x, hessianSqNorm (𝓡 n) w x
        ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤
      ∫ x, laplaceBeltrami (𝓡 n) w x ^ 2
        ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let ν : Measure (Sph n) := riemannianVolume (𝓡 n) (Sph n)
  have hgn_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun y : Sph n ↦ ‖mgradient (𝓡 n) w y‖ ^ 2) :=
    RiemannianGeometry.contMDiff_norm_sq_mgradient_smooth (𝓡 n) hw
  have hlap_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡 n) w) :=
    RiemannianGeometry.contMDiff_laplaceBeltrami_smooth (𝓡 n) hw
  have hlap_gn_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (laplaceBeltrami (𝓡 n) (fun y : Sph n ↦ ‖mgradient (𝓡 n) w y‖ ^ 2)) :=
    RiemannianGeometry.contMDiff_laplaceBeltrami_smooth (𝓡 n) hgn_smooth
  have hboch_pt (x : Sph n) :
      (1 / 2 : ℝ) * laplaceBeltrami (𝓡 n) (fun y ↦ ‖mgradient (𝓡 n) w y‖ ^ 2) x =
        ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ +
          hessianSqNorm (𝓡 n) w x +
          ((n : ℝ) - 1) * ‖mgradient (𝓡 n) w x‖ ^ 2 := by
    have h := RiemannianGeometry.bochner_laplaceBeltrami_norm_sq_mgradient (𝓡 n) hw x
    rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq] at h
    exact h
  have hcont_hess : Continuous (fun x : Sph n ↦ hessianSqNorm (𝓡 n) w x) :=
    RiemannianGeometry.continuous_hessianSqNorm (𝓡 n) (hw.of_le (by simp))
  have hcont_ric : Continuous
      (fun x : Sph n ↦ ((n : ℝ) - 1) * ‖mgradient (𝓡 n) w x‖ ^ 2) :=
    continuous_const.mul hgn_smooth.continuous
  have hcont_in : Continuous (fun x : Sph n ↦
      ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ) := by
    have heq : (fun x : Sph n ↦
          ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ) =
        fun x ↦ (1 / 2 : ℝ) *
            laplaceBeltrami (𝓡 n) (fun y ↦ ‖mgradient (𝓡 n) w y‖ ^ 2) x -
          hessianSqNorm (𝓡 n) w x - ((n : ℝ) - 1) * ‖mgradient (𝓡 n) w x‖ ^ 2 :=
      funext fun x ↦ by linarith [hboch_pt x]
    rw [heq]
    exact ((continuous_const.mul hlap_gn_smooth.continuous).sub hcont_hess).sub hcont_ric
  have hint_lhs : ∫ x : Sph n,
      (1 / 2 : ℝ) *
        laplaceBeltrami (𝓡 n) (fun y ↦ ‖mgradient (𝓡 n) w y‖ ^ 2) x ∂ν = 0 := by
    rw [integral_const_mul]
    have h1 := integral_mul_laplaceBeltrami (f := fun _ : Sph n ↦ (1 : ℝ))
      contMDiff_const (HasCompactSupport.of_compactSpace _) (hgn_smooth.of_le (by simp))
    have hmg0 : ∀ x : Sph n,
        mgradient (𝓡 n) (fun _ : Sph n ↦ (1 : ℝ)) x = 0 := fun x ↦ by
      have h := congrFun (mgradient_const (I := 𝓡 n) (1 : ℝ)) x
      exact h
    simp only [one_mul, hmg0, inner_zero_left, integral_zero, neg_zero] at h1
    change (1 / 2 : ℝ) *
      ∫ x : Sph n, laplaceBeltrami (𝓡 n)
        (fun y ↦ ‖mgradient (𝓡 n) w y‖ ^ 2) x ∂ν = 0
    rw [h1, mul_zero]
  have hint_inner : ∫ x : Sph n,
      ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ ∂ν =
      -∫ x : Sph n, laplaceBeltrami (𝓡 n) w x ^ 2 ∂ν := by
    have h1 := integral_mul_laplaceBeltrami (f := laplaceBeltrami (𝓡 n) w) (g := w)
      (hlap_smooth.of_le (by simp)) (HasCompactSupport.of_compactSpace _) (hw.of_le (by simp))
    have hcomm : (fun x : Sph n ↦
          ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ) =
        fun x : Sph n ↦
          ⟪mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x, mgradient (𝓡 n) w x⟫_ℝ :=
      funext fun x ↦ real_inner_comm _ _
    have hsq : (fun x : Sph n ↦ laplaceBeltrami (𝓡 n) w x * laplaceBeltrami (𝓡 n) w x) =
        fun x : Sph n ↦ laplaceBeltrami (𝓡 n) w x ^ 2 := funext fun x ↦ (sq _).symm
    change ∫ x : Sph n,
      ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ ∂ν = _
    rw [hcomm]
    linarith [hsq ▸ h1]
  have hsum_zero :
      (∫ x : Sph n, ⟪mgradient (𝓡 n) w x,
          mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ ∂ν) +
        (∫ x : Sph n, hessianSqNorm (𝓡 n) w x ∂ν) +
        (∫ x : Sph n, ((n : ℝ) - 1) * ‖mgradient (𝓡 n) w x‖ ^ 2 ∂ν) = 0 := by
    have h12 := riemannian_int_add
      (fun x : Sph n ↦
        ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ)
      (fun x : Sph n ↦ hessianSqNorm (𝓡 n) w x) hcont_in hcont_hess
    have h123 := riemannian_int_add
      (fun x : Sph n ↦
        ⟪mgradient (𝓡 n) w x, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) w) x⟫_ℝ +
          hessianSqNorm (𝓡 n) w x)
      (fun x : Sph n ↦ ((n : ℝ) - 1) * ‖mgradient (𝓡 n) w x‖ ^ 2)
      (hcont_in.add hcont_hess) hcont_ric
    dsimp only [ν]
    rw [← h12, ← h123, ← integral_congr_ae (.of_forall hboch_pt)]
    exact hint_lhs
  have hric_nn : 0 ≤ ∫ x : Sph n, ((n : ℝ) - 1) * ‖mgradient (𝓡 n) w x‖ ^ 2 ∂ν := by
    refine integral_nonneg fun x ↦ mul_nonneg ?_ (sq_nonneg _)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  linarith

end SphereBochner

end Papers.arxiv_2408_06172
