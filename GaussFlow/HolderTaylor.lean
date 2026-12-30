module

public import GaussFlow.HolderTaylorMatrix

/-!
# Linearized Taylor estimate for Fact 8.1

Adapted from CurvatureImageIterations/PDE/CaffarelliC11.lean,
vendored by unified-even-lp-minkowski at 296a144d1abbf5ed486b035048927ce6ebc23e71.
We allow any uniformly elliptic comparison quadratic with the same determinant as
the solution. The exponent may be chosen anywhere between zero and one.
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

/-- Linearization of the determinant and the scaled interior Schauder estimate
bound the Taylor error by the error in the comparison quadratic. -/
theorem schauder_taylor (d : ℕ) {ρ lam Lam C₃ : ℝ} {β : ℝ≥0}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 4) (hlam_pos : 0 < lam)
    (hLam : lam ≤ Lam) (_hC : 0 ≤ C₃) (hb : 0 < β) (hb' : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {a : ℝ} {b : EuclideanSpace ℝ (Fin (d + 1))}
      {A : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))} {M : ℝ},
      0 ≤ M → ContDiffOn ℝ ∞ w (ball 0 1) →
      (∀ v u, ⟪A v,u⟫ = ⟪v,A u⟫) →
      (∀ v, lam * ‖v‖^2 ≤ ⟪A v,v⟫ ∧ ⟪A v,v⟫ ≤ Lam * ‖v‖^2) →
      (∀ z ∈ ball 0 ρ, (fderiv ℝ (∇ w) z).det = A.det) →
      (∀ z ∈ ball 0 ρ, ∀ v, lam * ‖v‖^2 ≤ ⟪fderiv ℝ (∇ w) z v,v⟫ ∧
        ⟪fderiv ℝ (∇ w) z v,v⟫ ≤ Lam * ‖v‖^2) →
      (∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃) →
      (∀ z ∈ ball 0 ρ, |w z - (a + ⟪b,z⟫ + (1/2:ℝ)*⟪A z,z⟫)| ≤ M) →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (ρ/2),
        |w y - (w 0 + ⟪∇ w 0,y⟫ + (1/2:ℝ)*⟪fderiv ℝ (∇ w) 0 y,y⟫)| ≤
          C * M * ‖y‖ ^ (2 + (β:ℝ)) := by
  have hLam_pos := hlam_pos.trans_le hLam
  set lam_a : ℝ := lam ^ (d + 1) / Lam
  set Lam_a : ℝ := Lam ^ (d + 1) / lam
  set B_mat : ℝ := ((d : ℝ) + 1) * Lam
  choose Ladj hLadj using fun i j => exists_lipschitzOnWith_adjugate_entry (d := d) B_mat i j
  set Ka : ℝ≥0 := (∑ i, ∑ j, Ladj i j) * (((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal * (2 * ρ).toNNReal ^ (1 - (β : ℝ)))
  set r_sch : ℝ := ρ / 2
  have hr_sch_pos : 0 < r_sch := half_pos hρ_pos
  set M_sch : ℝ≥0 := (Ka * r_sch ^ (β : ℝ)).toNNReal
  obtain ⟨C_sc, hC_sc_nn, hSchauder⟩ :=
    TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := d) (α := β) hb hb' lam_a Lam_a M_sch
  set C_sch : ℝ := C_sc * r_sch ^ (-(2 + (β : ℝ)))
  have hC_sch_nn : 0 ≤ C_sch := by dsimp only [C_sch]; positivity
  refine ⟨C_sch + 1, by positivity, ?_⟩
  intro h a₀ b A M_e hMe_nn hh_cd hsymm hA hh_det hHess hC3 hh_close
  let q := polynomial a₀ b A
  let e := h - q
  have hq_cd : ContDiff ℝ ∞ q := polynomial_smooth a₀ b A
  have hq_hess : ∀ z, fderiv ℝ (∇ q) z = A := polynomial_hessian a₀ b hsymm
  have h2r_eq : 2 * r_sch = ρ := by dsimp only [r_sch]; ring
  have hh_cd2 : ContDiffOn ℝ 2 h (Metric.ball 0 1) := hh_cd.of_le (by simp)
  have he_cd2 : ContDiffOn ℝ 2 e (Metric.ball 0 (2 * r_sch)) := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * r_sch) ⊆ Metric.ball 0 1 :=
      Metric.ball_subset_ball (by dsimp only [r_sch]; linarith)
    exact (hh_cd2.mono hsub).sub (hq_cd.of_le (by simp)).contDiffOn
  have he_abs : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * r_sch),
      |e z| ≤ M_e.toNNReal := fun z hz => by
    rw [h2r_eq] at hz
    exact (hh_close z hz).trans (Real.le_coe_toNNReal M_e)
  let B := hessMatrix q 0
  let Hmat := hessMatrix h
  obtain ⟨h1_herm, hB_det, h1_bnd, h1_norm⟩ :=
    matrix_bounds q hlam_pos hLam_pos hρ_le (hq_cd.of_le (by simp)).contDiffOn
      (fun z hz ξ => by rw [hq_hess z]; exact hA ξ) 0 (mem_ball_self hρ_pos)
  rw [hq_hess 0] at hB_det
  have hdata := matrix_bounds h hlam_pos hLam_pos hρ_le hh_cd2 hHess
  have hH_norm : ∀ z ∈ ball 0 ρ, ‖Hmat z‖ ≤ B_mat := fun z hz => (hdata z hz).2.2.2
  have hH_lip := matrix_lipschitz hρ_le hh_cd hC3
  -- Average the adjugate along the segment joining the two Hessians.
  let a : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun z => Matrix.of fun i j =>
      ∫ t in (0 : ℝ)..1, ((1 - t) • B + t • Hmat z).adjugate i j
  have ha_ell : TauCeti.PDE.UniformlyEllipticOn (Metric.ball 0 (2 * r_sch)) a lam_a Lam_a := by
    rw [h2r_eq, TauCeti.PDE.uniformlyEllipticOn_iff]
    refine ⟨div_pos (pow_pos hlam_pos _) hLam_pos,
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hlam_pos.le hLam _)
        hlam_pos hLam, fun {z} hz => ?_⟩
    exact adjugate_segment_elliptic hlam_pos hLam h1_herm (hdata z hz).1 h1_bnd
      (hdata z hz).2.2.1
  have ha_hol : ∀ i j, HolderOnWith Ka β (fun z => a z i j) (Metric.ball 0 (2 * r_sch)) := by
    intro i j
    rw [h2r_eq]
    have hH_hol : HolderOnWith (((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal * (2 * ρ).toNNReal ^ (1 - (β : ℝ)))
        β Hmat (Metric.ball 0 ρ) := by
      refine (hH_lip.holderOnWith.of_le (D := (2 * ρ).toNNReal) (fun x hx y hy => ?_) hb'.le).mono_const ?_
      · rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ((dist_triangle x 0 y).trans ?_)
        rw [dist_zero_left, dist_zero_right]
        have hx' := mem_ball_zero_iff.mp hx; have hy' := mem_ball_zero_iff.mp hy
        exact (by linarith : ‖x‖ + ‖y‖ ≤ 2 * ρ).trans (Real.le_coe_toNNReal _)
      · exact le_of_eq (by congr 1)
    refine TauCeti.holderOnWith_intervalIntegral_on (s := Metric.ball 0 ρ)
      (q := fun t z => ((1 - t) • B + t • Hmat z).adjugate i j)
      (fun z _ => (continuous_adjugate_segment_entry B (Hmat z) i j).intervalIntegrable 0 1)
      fun t ht => ?_
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    have hM_in : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ,
        (1 - t) • B + t • Hmat z ∈ closedBall 0 B_mat := fun z hz => by
      rw [mem_closedBall_zero_iff]
      calc ‖(1 - t) • B + t • Hmat z‖
          ≤ ‖(1 - t) • B‖ + ‖t • Hmat z‖ := norm_add_le _ _
        _ = (1 - t) * ‖B‖ + t * ‖Hmat z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * B_mat + t * B_mat := by
            have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            nlinarith [h1_norm, hH_norm z hz, ht.1]
        _ = B_mat := by ring
    have hdiff_M : dist ((1 - t) • B + t • Hmat x)
        ((1 - t) • B + t • Hmat y) ≤
        dist (Hmat x) (Hmat y) := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : ((1 - t) • B + t • Hmat x) -
          ((1 - t) • B + t • Hmat y) =
          t • (Hmat x - Hmat y) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hLle : (Ladj i j : ℝ) ≤ ∑ a', ∑ b', (Ladj a' b' : ℝ) := by
      have h1 : (Ladj i j : ℝ≥0) ≤ ∑ a', ∑ b', Ladj a' b' :=
        (Finset.single_le_sum (f := fun b' => Ladj i b') (fun _ _ => zero_le)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a' => ∑ b', Ladj a' b') (fun _ _ => zero_le)
            (Finset.mem_univ i))
      exact_mod_cast h1
    have h1 := (hLadj i j).dist_le_mul _ (hM_in x hx) _ (hM_in y hy)
    have h2 := hH_hol.dist_le hx hy
    calc dist (((1 - t) • B + t • Hmat x).adjugate i j) (((1 - t) • B + t • Hmat y).adjugate i j)
        ≤ (Ladj i j : ℝ) * dist (Hmat x) (Hmat y) := h1.trans (mul_le_mul_of_nonneg_left hdiff_M (NNReal.coe_nonneg _))
      _ ≤ (Ladj i j : ℝ) * ((((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal * (2 * ρ).toNNReal ^ (1 - (β : ℝ)) : ℝ≥0) *
            dist x y ^ (β : ℝ)) := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
      _ ≤ (Ka : ℝ) * dist x y ^ (β : ℝ) := by
          dsimp only [Ka]; push_cast
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLle (by positivity)) (by positivity)
  -- Equality of the determinants gives the homogeneous linear equation for the difference.
  have he_pde : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * r_sch),
      ∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ e) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ e z 0 + (0 : ℝ) * e z = 0 := fun z hz => by
    simp only [map_zero, add_zero, zero_mul]
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.ball_subset_ball (by dsimp only [r_sch]; linarith) hz
    rw [h2r_eq] at hz
    have hdet_sub := adjugate_segment_det_sub h1_herm (hdata z hz).1
    rw [(hdata z hz).2.1, hh_det z hz, hB_det, sub_self] at hdet_sub
    rw [hdet_sub]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [a, Matrix.of_apply, smul_eq_mul]
    congr 1
    have he_f2 : fderiv ℝ (fderiv ℝ e) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ q) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have hcd2_h : ContDiffAt ℝ 2 h z := hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz1)
      have hcd2_q : ContDiffAt ℝ 2 q z := (hq_cd.of_le (by simp)).contDiffAt
      exact hess_sub hcd2_h hcd2_q _ _
    have hq_entry (x : EuclideanSpace ℝ (Fin (d + 1))) :
        fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ := by
      conv_rhs => rw [← hq_hess x]
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    rw [he_f2, hq_entry z, ← hq_entry 0]
    rfl
  have hK0 : HolderOnWith (0 : ℝ≥0) β
      (fun z => ∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ e) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ e z 0 + (0 : ℝ) * e z) (Metric.ball 0 (2 * r_sch)) := by
    intro x hx y hy
    simp only [he_pde x hx, he_pde y hy, edist_self, zero_le]
  -- Apply the scaled interior Schauder estimate.
  have hHol_e : HolderOnWith (C_sch * M_e).toNNReal β (iteratedFDeriv ℝ 2 e)
      (Metric.closedBall 0 r_sch) := by
    have hKb0 : HolderOnWith (0 : ℝ≥0) β (fun _ : EuclideanSpace ℝ (Fin (d + 1)) =>
        (0 : EuclideanSpace ℝ (Fin (d + 1)))) (Metric.ball 0 (2 * r_sch)) := fun _ _ _ _ => by simp
    have hKc0 : HolderOnWith (0 : ℝ≥0) β (fun _ : EuclideanSpace ℝ (Fin (d + 1)) =>
        (0 : ℝ)) (Metric.ball 0 (2 * r_sch)) := fun _ _ _ _ => by simp
    have h := hSchauder (Kb := 0) (Mb := 0) (Kc := 0) (Mc := 0) hr_sch_pos ha_ell ha_hol
      (Real.le_coe_toNNReal _) hKb0 (fun _ _ => by simp) (by simp) (by simp)
      hKc0 (fun _ _ => by simp) (by simp) (by simp) he_cd2 he_abs hK0
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_zero, add_zero, C_sch]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal M_e hMe_nn,
      Real.coe_toNNReal _ (by positivity)]
    exact le_of_eq (by ring)
  intro y hy
  have hH_ff : HolderOnWith (C_sch * M_e).toNNReal β (fderiv ℝ (fderiv ℝ e))
      (Metric.closedBall 0 r_sch) :=
    (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two e).2 hHol_e
  obtain ⟨hd1, hd2⟩ := he_cd2.hasFDerivWithinAt_fderiv_and_fderiv_fderiv isOpen_ball
    (closedBall_subset_ball (by linarith : r_sch < 2 * r_sch))
  have htay := hH_ff.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt hd1 hd2
    (x := 0) (w := y)
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r_sch).segment_subset
      (mem_closedBall_self hr_sch_pos.le) (by simpa using hy))
  simp only [zero_add, Real.norm_eq_abs, smul_eq_mul] at htay
  rw [Real.coe_toNNReal _ (by positivity)] at htay
  have hrem := taylor_sub a₀ b hsymm
    (hh_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))) y
  change e y - e 0 - fderiv ℝ e 0 y - (2:ℝ)⁻¹ * fderiv ℝ (fderiv ℝ e) 0 y y = _ at hrem
  rw [hrem] at htay
  exact htay.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : C_sch ≤ C_sch + 1) hMe_nn) (by positivity))

end GaussFlow.Holder
