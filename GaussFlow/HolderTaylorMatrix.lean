module

public import GaussFlow.HolderTaylorPoly

/-!
# Hessian matrices on the comparison ball

Adapted from CurvatureImageIterations/PDE/CaffarelliC11.lean,
vendored by unified-even-lp-minkowski at 296a144d1abbf5ed486b035048927ce6ebc23e71.
We use these bounds for both Hessians in the linearization of the determinant.
-/

@[expose] public section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Matrix.Norms.Operator Convolution Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

noncomputable section
namespace GaussFlow.Holder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2300000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Md" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ

def hessMatrix (h : Ed → ℝ) (z : Ed) : Md :=
  Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem matrix_bounds (h : Ed → ℝ) {ρ₀ lam₂ Lam₂ : ℝ} (hlam₂_pos : 0 < lam₂)
    (hLam₂_pos : 0 < Lam₂) (hρ₀_le : ρ₀ ≤ 1 / 4) (hh_cd2 : ContDiffOn ℝ 2 h (ball 0 1))
    (hHess : ∀ z ∈ ball 0 ρ₀, ∀ ξ, lam₂ * ‖ξ‖^2 ≤ ⟪fderiv ℝ (∇ h) z ξ,ξ⟫ ∧
        ⟪fderiv ℝ (∇ h) z ξ,ξ⟫ ≤ Lam₂ * ‖ξ‖^2) :
    ∀ z ∈ ball 0 ρ₀, (hessMatrix h z).IsHermitian ∧
      (hessMatrix h z).det = (fderiv ℝ (∇ h) z).det ∧
      (∀ ξ : Ed, lam₂ * ‖ξ‖^2 ≤ (hessMatrix h z).toQuadraticForm' ξ ∧
        (hessMatrix h z).toQuadraticForm' ξ ≤ Lam₂ * ‖ξ‖^2) ∧
      ‖hessMatrix h z‖ ≤ ((d : ℝ) + 1) * Lam₂ := by
  set B_mat : ℝ := ((d : ℝ) + 1) * Lam₂
  let Hmat : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun z => Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hH_symm : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, (Hmat z).IsHermitian :=
    fun z hz => by
      ext i j
      simp only [Hmat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact (hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) _ _
  have hH_quad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        (Hmat z).toQuadraticForm' ξ = ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ := fun z hz ξ => by
    rw [Matrix.toQuadraticForm'_apply, TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    conv_rhs => rw [TauCeti.eq_sum_smul_single ξ]
    rw [map_sum, map_sum]
    simp only [map_smul, dotProduct, Matrix.mulVec, Hmat, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hclm_sum : (∑ x : Fin (d + 1), ξ.ofLp x • (fderiv ℝ (fderiv ℝ h) z) (EuclideanSpace.single x 1))
        (EuclideanSpace.single i 1) =
        ∑ x : Fin (d + 1), ξ.ofLp x * ((fderiv ℝ (fderiv ℝ h) z) (EuclideanSpace.single x 1))
          (EuclideanSpace.single i 1) := by
      simp [smul_eq_mul]
    rw [hclm_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) _ _]; ring
  have hH_det : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, (Hmat z).det = (fderiv ℝ (∇ h) z).det :=
    fun z hz => by
      rw [TauCeti.fderiv_gradient,
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).det_hessianOperator h z]
      congr 1; ext i j
      simp only [Hmat, Matrix.of_apply, EuclideanSpace.basisFun_apply]
      exact ((hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) _ _).symm
  have hH_entry_le : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀,
      ∀ i j, |Hmat z i j| ≤ Lam₂ := fun z hz i j => by
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hz
    have hsymm : ∀ v w, ⟪fderiv ℝ (∇ h) z v, w⟫ = ⟪v, fderiv ℝ (∇ h) z w⟫ := by
      have hcd2 : ContDiffAt ℝ 2 h z := hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz1)
      have hgrad1 : ContDiffAt ℝ 1 (∇ h) z :=
        (toDual ℝ _).symm.contDiff.contDiffAt.comp z (hcd2.fderiv_right (m := 1) (by norm_num))
      exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
        ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
        (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
    -- Polarization for symmetric PSD operator with quadratic form ≤ Lam₂ ‖v‖².
    let ei : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j 1
    have hij_eq : Hmat z i j = ⟪fderiv ℝ (∇ h) z ei, ej⟫ := by
      simp only [Hmat, Matrix.of_apply, TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
        ei, ej]
    rw [hij_eq]
    have hadd := (hHess z hz (ei + ej)).2
    have hsub := (hHess z hz (ei - ej)).2
    have hadd_nn : 0 ≤ ⟪fderiv ℝ (∇ h) z (ei + ej), ei + ej⟫ :=
      (mul_nonneg hlam₂_pos.le (sq_nonneg _)).trans (hHess z hz (ei + ej)).1
    have hsub_nn : 0 ≤ ⟪fderiv ℝ (∇ h) z (ei - ej), ei - ej⟫ :=
      (mul_nonneg hlam₂_pos.le (sq_nonneg _)).trans (hHess z hz (ei - ej)).1
    have hpol : 4 * ⟪fderiv ℝ (∇ h) z ei, ej⟫ =
        ⟪fderiv ℝ (∇ h) z (ei + ej), ei + ej⟫ - ⟪fderiv ℝ (∇ h) z (ei - ej), ei - ej⟫ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      have hcomm : ⟪fderiv ℝ (∇ h) z ej, ei⟫ = ⟪fderiv ℝ (∇ h) z ei, ej⟫ := by
        rw [hsymm ej ei, real_inner_comm]
      linarith
    have hpar : ‖ei + ej‖ ^ 2 + ‖ei - ej‖ ^ 2 = 2 * ‖ei‖ ^ 2 + 2 * ‖ej‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hei : ‖ei‖ = 1 := by simp [ei]
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hsq1 : ‖ei + ej‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖ei - ej‖]
    have hsq2 : ‖ei - ej‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖ei + ej‖]
    have hup1 : ⟪fderiv ℝ (∇ h) z (ei + ej), ei + ej⟫ ≤ 4 * Lam₂ := by nlinarith
    have hup2 : ⟪fderiv ℝ (∇ h) z (ei - ej), ei - ej⟫ ≤ 4 * Lam₂ := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hH_norm : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀, ‖Hmat z‖ ≤ B_mat :=
    fun z hz => linfty_opNorm_le_of_entry_le (C := Lam₂) (by positivity) fun i j => by
      rw [Real.norm_eq_abs]; exact hH_entry_le z hz i j
  intro z hz
  have hz1 : z ∈ Metric.ball (0 : Ed) 1 :=
    Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hz
  refine ⟨hH_symm z hz1, hH_det z hz1, ?_, hH_norm z hz⟩
  intro ξ
  change lam₂ * ‖ξ‖^2 ≤ (Hmat z).toQuadraticForm' ξ ∧
    (Hmat z).toQuadraticForm' ξ ≤ Lam₂ * ‖ξ‖^2
  rw [hH_quad z hz1 ξ]
  exact hHess z hz ξ

theorem matrix_lipschitz {h : Ed → ℝ} {ρ₀ C₃ : ℝ} (hρ₀_le : ρ₀ ≤ 1 / 4)
    (hh_cd : ContDiffOn ℝ ∞ h (ball 0 1))
    (hC3 : ∀ z ∈ ball 0 ρ₀, ‖iteratedFDeriv ℝ 3 h z‖ ≤ C₃) :
    LipschitzOnWith (((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal) (hessMatrix h) (Metric.ball 0 ρ₀) := by
  let Hmat : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun z => Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hH_lip : LipschitzOnWith (((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal) Hmat (Metric.ball 0 ρ₀) := by
    have hfd2_lip : LipschitzOnWith C₃.toNNReal (fderiv ℝ (fderiv ℝ h)) (Metric.ball 0 ρ₀) := by
      refine (convex_ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀).lipschitzOnWith_of_nnNorm_fderiv_le
        (𝕜 := ℝ) (fun z hz => ?_) (fun z hz => ?_)
      · have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
          Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hz
        exact ((hh_cd.contDiffAt (isOpen_ball.mem_nhds hz1)).fderiv_right (m := 2) (by simp)
          |>.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      · rw [← NNReal.coe_le_coe, coe_nnNorm]
        have hnorm_eq : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) z‖ = ‖iteratedFDeriv ℝ 3 h z‖ := by
          rw [← norm_iteratedFDeriv_one (fderiv ℝ (fderiv ℝ h)), norm_iteratedFDeriv_fderiv,
            norm_iteratedFDeriv_fderiv]
        rw [hnorm_eq]; exact (hC3 z hz).trans (Real.le_coe_toNNReal C₃)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm]
    have hentry : ∀ i j, ‖(Hmat x - Hmat y) i j‖ ≤ C₃.toNNReal * dist x y := fun i j => by
      simp only [Matrix.sub_apply, Hmat, Matrix.of_apply]
      let ei : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i 1
      let ej : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j 1
      calc ‖fderiv ℝ (fderiv ℝ h) x ei ej - fderiv ℝ (fderiv ℝ h) y ei ej‖
          = ‖(fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ h) y) ei ej‖ := by simp
        _ ≤ ‖fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ h) y‖ * ‖ei‖ * ‖ej‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ (C₃.toNNReal : ℝ) * dist x y := by
            simp only [ei, ej, PiLp.norm_single, norm_one, mul_one]
            rw [← dist_eq_norm]; exact hfd2_lip.dist_le_mul x hx y hy
    have hbd := linfty_opNorm_le_of_entry_le (by positivity) hentry
    have hcoe : ((((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal : ℝ≥0) : ℝ) = ((d : ℝ) + 1) * C₃.toNNReal := by
      push_cast; ring
    rw [hcoe, mul_assoc]; exact hbd
  exact hH_lip

end GaussFlow.Holder
