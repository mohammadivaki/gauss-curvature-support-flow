-- Adapted from ExtraPaperLib.Analysis.PDE.MongeAmpere.InteriorHolderRegularity in UnifiedFlow.
-- The Hölder exponent is arbitrary and positive.
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import GaussFlow.HolderInteriorDyadic
import GaussFlow.HolderApprox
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

/-- Local `C^{2, α}` regularity, strict convexity, and pointwise Monge–Ampère equation
around an arbitrary interior point `x₀ ∈ Ω`. -/
private lemma local_c2_holder_of_c11_mongeAmpere
    {α : ℝ≥0} (ha : 0 < α) (ha1 : α < 1)
    {Ω : Set E} {u f : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hu_lip : ∀ x y : E, ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖)
    (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hf_locHolder : ∀ x ∈ Ω, ∃ r > 0, Metric.closedBall x r ⊆ Ω ∧
      ∃ Kf : ℝ≥0, HolderOnWith Kf α f (Metric.closedBall x r))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ (u x : EReal)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ ρ > 0, Metric.closedBall x₀ ρ ⊆ Ω ∧
      ContDiffOn ℝ 2 u (Metric.ball x₀ ρ) ∧
      (∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (Metric.closedBall x₀ ρ)) ∧
      (∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ) ∧
      (fderiv ℝ (∇ u) x₀).det = f x₀ := by
  classical
  obtain ⟨r₁, hr₁, hcl₁, Kf, hf_lip⟩ := hf_locHolder x₀ hx₀
  set R : ℝ := r₁ / 4
  have hR : 0 < R := by positivity
  have h4R : 4 * R = r₁ := by dsimp only [R]; ring
  have hB4_sub : Metric.closedBall x₀ (4 * R) ⊆ Ω := by rwa [h4R]
  have hf_lip4 : HolderOnWith Kf α f (Metric.closedBall x₀ (4 * R)) := by rwa [h4R]
  have hf_cont4 : ContinuousOn f (Metric.closedBall x₀ (4 * R)) := hf_lip4.continuousOn ha
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_closedBall x₀ (4 * R)).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ hf_cont4
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := (isCompact_closedBall x₀ (4 * R)).exists_isMaxOn
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ hf_cont4
  set lam₀ : ℝ := f z_min
  set Λ₀ : ℝ := f z_max
  have hlam₀ : 0 < lam₀ := hf_pos z_min (hB4_sub hz_min_mem)
  have hf_bounds : ∀ z ∈ Metric.closedBall x₀ (4 * R), lam₀ ≤ f z ∧ f z ≤ Λ₀ := fun z hz ↦
    ⟨hz_min hz, hz_max hz⟩
  have hMA_dom : (volume.restrict (Metric.ball x₀ (4 * R))).withDensity
      (fun _ ↦ ENNReal.ofReal lam₀) ≤
      TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal)) := by
    rw [hMA]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
    calc ∫⁻ y in s ∩ Metric.ball x₀ (4 * R), ENNReal.ofReal lam₀ ∂volume
        ≤ ∫⁻ y in s ∩ Metric.ball x₀ (4 * R), ENNReal.ofReal (f y) ∂volume :=
          setLIntegral_mono' (hs.inter measurableSet_ball) fun y hy ↦
            ENNReal.ofReal_le_ofReal (hf_bounds y (Metric.ball_subset_closedBall hy.2)).1
      _ ≤ ∫⁻ y in s, ENNReal.ofReal (f y) ∂volume := lintegral_mono_set inter_subset_left
  obtain ⟨c₀, hc₀, hquad_low⟩ :=
    exists_quadratic_lower_bound_of_c11_mongeAmpere (n := m + 1) (Nat.succ_pos m) hL hlam₀
  have hquad_low' : ∀ x ∈ Metric.ball x₀ (2 * R), ∀ z ∈ Metric.ball x (2 * R),
      c₀ * ‖z - x‖ ^ 2 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ := fun x hx z hz ↦ by
    have h := hquad_low (by positivity : 0 < 4 * R) hu_conv hu_cd hu_lip hMA_dom
    rw [show 4 * R / 2 = 2 * R by ring] at h; exact h x hx z hz
  have hquad_up := quad_upper_bound_of_grad_lip hu_cd hu_lip
  have ha' : 0 < (α : ℝ) := ha
  obtain ⟨t_star, C_q, ht_star_pos, hC_q_pos, happrox⟩ :=
    approximation ha ha1 hR hL hlam₀ hc₀ hu_conv hu_cd hMA hf_lip4 hf_bounds hquad_low' hquad_up
  set C_7 : ℝ := (2 + 4 / (1 - (2 : ℝ) ^ (-(1 + (α : ℝ)))) +
    16 / (1 - (2 : ℝ) ^ (-(α : ℝ)))) * C_q * (2 : ℝ) ^ (2 + (α : ℝ))
  have hC_7_nn : 0 ≤ C_7 := by
    have : 0 < 1 - (2 : ℝ) ^ (-(1 + (α : ℝ))) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have : 0 < 1 - (2 : ℝ) ^ (-(α : ℝ)) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    dsimp only [C_7]; positivity
  have hlimit_each : ∀ x : E, x ∈ Metric.ball x₀ R →
      ∃ A_x : E →L[ℝ] E,
        (∀ v w : E, ⟪A_x v, w⟫_ℝ = ⟪v, A_x w⟫_ℝ) ∧
        ∀ h : E, ‖h‖ ≤ t_star →
          |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_x h, h⟫_ℝ| ≤
            C_7 * ‖h‖ ^ (2 + (α : ℝ)) := fun x hx ↦
    exists_limit_hessian_of_single_shot ha' hL ht_star_pos hC_q_pos.le
      (fun h ↦ by
        have hlow : 0 ≤ u (x + h) - u x - ⟪∇ u x, h⟫_ℝ := by
          have := inner_grad_le_sub_of_convex hu_conv (hu_cd.differentiable one_ne_zero x)
            (y := x + h)
          simpa [add_sub_cancel_left] using this
        rw [abs_of_nonneg hlow]
        simpa [add_sub_cancel_left] using hquad_up x (x + h))
      (happrox x hx)
  classical
  let A_inf : E → (E →L[ℝ] E) := fun x ↦
    if hx : x ∈ Metric.ball x₀ R then (hlimit_each x hx).choose else 0
  have hA_symm : ∀ x ∈ Metric.ball x₀ R, ∀ v w : E, ⟪A_inf x v, w⟫_ℝ = ⟪v, A_inf x w⟫_ℝ :=
    fun x hx ↦ by
      dsimp only [A_inf]; rw [dite_eq_left hx]
      exact (hlimit_each x hx).choose_spec.1
  have hA_tay : ∀ x ∈ Metric.ball x₀ R, ∀ h : E, ‖h‖ ≤ t_star →
      |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf x h, h⟫_ℝ| ≤
        C_7 * ‖h‖ ^ (2 + (α : ℝ)) :=
    fun x hx ↦ by
      dsimp only [A_inf]; rw [dite_eq_left hx]
      exact (hlimit_each x hx).choose_spec.2
  obtain ⟨hgrad_fderiv, hA_holder⟩ :=
    two_point_grad_hessian_of_quad_taylor ha' ht_star_pos hC_7_nn hA_symm hA_tay
  set C_two : ℝ := C_7 * (1 + (2 : ℝ) ^ (2 + (α : ℝ)))
  set ρ : ℝ := min (R / 2) (t_star / 4)
  have hρ_pos : 0 < ρ := lt_min (half_pos hR) (by positivity)
  have hcl_sub_R : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR))
  have hcl_sub_Ω : Metric.closedBall x₀ ρ ⊆ Ω :=
    hcl_sub_R.trans ((Metric.ball_subset_ball (by linarith)).trans
      (Metric.ball_subset_closedBall.trans hB4_sub))
  have hfderiv_eq : ∀ x ∈ Metric.ball x₀ R, fderiv ℝ (∇ u) x = A_inf x := fun x hx ↦
    (hgrad_fderiv x hx).fderiv
  have hholder_grad : HolderOnWith (Real.toNNReal (4 * C_two)) α
      (fderiv ℝ (∇ u)) (Metric.closedBall x₀ ρ) := fun x hx y hy ↦ by
    have hxR := hcl_sub_R hx
    have hyR := hcl_sub_R hy
    have hxy_le : ‖y - x‖ ≤ t_star / 2 := by
      have h1 := dist_triangle y x₀ x
      rw [dist_comm x₀ x] at h1
      have hρ_t : ρ ≤ t_star / 4 := min_le_right _ _
      rw [← dist_eq_norm]; linarith [Metric.mem_closedBall.1 hy, Metric.mem_closedBall.1 hx]
    have h2 := hA_holder x hxR y hyR hxy_le
    rw [hfderiv_eq x hxR, hfderiv_eq y hyR, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      norm_sub_rev (A_inf x) (A_inf y), norm_sub_rev x y,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha'.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  have hgrad_cd1 : ContDiffOn ℝ 1 (∇ u) (Metric.ball x₀ ρ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hgrad_fderiv x (hcl_sub_R
      (Metric.ball_subset_closedBall hx))).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h,
      contDiffOn_zero.2 ((hholder_grad.continuousOn ha).mono
        Metric.ball_subset_closedBall)⟩
  have hu_cd2 : ContDiffOn ℝ 2 u (Metric.ball x₀ ρ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨(hu_cd.differentiable one_ne_zero).differentiableOn, fun h ↦ by simp at h, ?_⟩
    have heq : fderiv ℝ u = (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘ ∇ u := by
      ext x v; simp [gradient]
    rw [heq]
    exact (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      hgrad_cd1
  have hholder_it2 : HolderOnWith (Real.toNNReal (4 * C_two)) α
      (iteratedFDeriv ℝ 2 u) (Metric.closedBall x₀ ρ) :=
    iteratedFDeriv_two_holderOnWith_of_fderiv_grad
      (fun x hx ↦ by
        have heq : fderiv ℝ u =
            (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘ ∇ u := by
          ext y v; simp [gradient]
        rw [heq]
        exact (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
          (hgrad_fderiv x (hcl_sub_R hx)).differentiableAt)
      hholder_grad
  have hpd_x₀ : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ := fun v hv ↦ by
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hx₀R : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR
    have h_tend : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪A_inf x₀ v, v⟫_ℝ +
        C_7 * ‖v‖ ^ (2 + (α : ℝ)) * s ^ (α : ℝ)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * ⟪A_inf x₀ v, v⟫_ℝ)) := by
      have h1 : Tendsto (fun s : ℝ ↦ s ^ (α : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α : ℝ))) :=
        ((Real.continuous_rpow_const ha'.le).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow ha'.ne'] at h1
      simpa using tendsto_const_nhds.add (h1.const_mul (C_7 * ‖v‖ ^ (2 + (α : ℝ))))
    have hlim : c₀ * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪A_inf x₀ v, v⟫_ℝ := by
      refine ge_of_tendsto h_tend ?_
      filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min (by positivity : 0 < 2 * R) ht_star_pos) hvn)]
        with s hs
      have hsv : s * ‖v‖ < min (2 * R) t_star := (lt_div_iff₀ hvn).1 hs.2
      have hlow := hquad_low' x₀ (Metric.mem_ball_self (by positivity)) (x₀ + s • v) (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.1.le]
        exact lt_of_lt_of_le hsv (min_le_left _ _))
      have hup := (abs_le.1 (hA_tay x₀ hx₀R (s • v) (by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        exact (lt_of_lt_of_le hsv (min_le_right _ _)).le))).2
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le, map_smul,
        real_inner_smul_left, real_inner_smul_right, mul_pow] at hlow hup
      have hcomb : c₀ * (s ^ 2 * ‖v‖ ^ 2) ≤
          (1 / 2 : ℝ) * (s * (s * ⟪A_inf x₀ v, v⟫_ℝ)) + C_7 * (s * ‖v‖) ^ (2 + (α : ℝ)) := by
        linarith
      rw [Real.mul_rpow hs.1.le hvn.le,
        show s ^ (2 + (α : ℝ)) = s ^ 2 * s ^ (α : ℝ) by
          rw [← Real.rpow_two, ← Real.rpow_add hs.1]] at hcomb
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
      nlinarith
    rw [hfderiv_eq x₀ hx₀R]
    nlinarith [mul_pos hc₀ (sq_pos_of_pos hvn)]
  have hdet_x₀ : (fderiv ℝ (∇ u) x₀).det = f x₀ := by
    have hMA_det := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball
      (hu_conv.subset (Set.subset_univ (Metric.ball x₀ ρ)) (convex_ball x₀ ρ))
      (hu_cd2.differentiableOn (by norm_num)) (hgrad_cd1.differentiableOn one_ne_zero)
    have hMA_res : TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Metric.ball x₀ ρ then (u x : EReal) else ⊤) =
        (volume.restrict (Metric.ball x₀ ρ)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
      have h1 := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure E))
        isOpen_ball (convex_ball x₀ ρ) (Set.subset_univ _) hu_conv
      simp only [Set.mem_univ, ↓reduceIte] at h1
      rw [h1, hMA, restrict_withDensity measurableSet_ball]
    have hdet_cont : ContinuousAt (fun x ↦ (fderiv ℝ (∇ u) x).det) x₀ := by
      have hfd_cont : ContinuousAt (fderiv ℝ (∇ u)) x₀ :=
        ((hholder_grad.continuousOn ha).mono Metric.ball_subset_closedBall).continuousAt
          (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
      exact ContinuousLinearMap.continuous_det.continuousAt.comp hfd_cont
    have hf_cont_at : ContinuousAt f x₀ :=
      (hf_cont4.mono ((Metric.ball_subset_closedBall.trans hcl_sub_R).trans
        ((Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall))).continuousAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
    have hdet_nn : ∀ x ∈ Metric.ball x₀ ρ, 0 ≤ (fderiv ℝ (∇ u) x).det := fun x hx ↦ by
      have hpsd := PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn isOpen_ball
        (hu_conv.subset (Set.subset_univ _) (convex_ball x₀ ρ)) hu_cd2 hx
      rw [← PaperLib.PDE.mongeAmpereDet_apply, ← PaperLib.PDE.det_mongeAmpereHessian]
      exact hpsd.det_nonneg
    exact eq_at_center_of_withDensity_eq hρ_pos hdet_cont hf_cont_at hdet_nn
      (fun x hx ↦ (hf_pos x (hcl_sub_Ω (Metric.ball_subset_closedBall hx))).le)
      (by rw [← hMA_det, hMA_res])
  exact ⟨ρ, hρ_pos, hcl_sub_Ω, hu_cd2, ⟨Real.toNNReal (4 * C_two), hholder_it2⟩, hpd_x₀, hdet_x₀⟩

end SingleShotAndDyadic

/-- **Interior `C^{2,α}` regularity for `C^{1,1}` Monge–Ampère solutions with locally `α`-Hölder
positive right-hand side.**
If `1 ≤ n`, `Ω ⊆ ℝⁿ` is open, `u : ℝⁿ → ℝ` is globally convex and `C¹` with globally `L`-Lipschitz
gradient, `f : ℝⁿ → ℝ` is strictly positive and locally `α`-Hölder on `Ω`, and the Aleksandrov
Monge–Ampère measure of `u` equals `f · volume`, then `u` is `C²` on `Ω` with locally `α`-Hölder
second derivatives, strictly positive-definite Hessian everywhere on `Ω`, and satisfies
`(fderiv ℝ (∇ u) x).det = f x` for all `x ∈ Ω`. -/
theorem contDiffOn_two_holder_of_c11_mongeAmpere {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ≥0} (ha : 0 < α) (ha1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_conv : ConvexOn ℝ Set.univ u)
    (hu_cd : ContDiff ℝ 1 u)
    (hu_lip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖)
    (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hf_locHolder : ∀ x ∈ Ω, ∃ r > 0, Metric.closedBall x r ⊆ Ω ∧
      ∃ Kf : ℝ≥0, HolderOnWith Kf α f (Metric.closedBall x r))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ (u x : EReal)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
      ContDiffOn ℝ 2 u Ω ∧
      (∀ x ∈ Ω, ∃ r > 0, Metric.closedBall x r ⊆ Ω ∧
        ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (Metric.closedBall x r)) ∧
      (∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ) ∧
      (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = f x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hloc : ∀ x ∈ Ω, ∃ ρ > 0, Metric.closedBall x ρ ⊆ Ω ∧
      ContDiffOn ℝ 2 u (Metric.ball x ρ) ∧
      (∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (Metric.closedBall x ρ)) ∧
      (∀ v : EuclideanSpace ℝ (Fin (m + 1)), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ) ∧
      (fderiv ℝ (∇ u) x).det = f x :=
    fun x hx ↦ local_c2_holder_of_c11_mongeAmpere ha ha1 hL hu_conv hu_cd hu_lip hf_pos hf_locHolder hMA hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨ρ, hρ, _, hcd2, _, _, _⟩ := hloc x hx
    exact (hcd2.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).contDiffWithinAt
  · intro x hx
    obtain ⟨ρ, hρ, hsub, _, hhol, _, _⟩ := hloc x hx
    exact ⟨ρ, hρ, hsub, hhol⟩
  · intro x hx
    obtain ⟨_, _, _, _, _, hpd, _⟩ := hloc x hx
    exact hpd
  · intro x hx
    obtain ⟨_, _, _, _, _, _, hdet⟩ := hloc x hx
    exact hdet

end GaussFlow.Holder
