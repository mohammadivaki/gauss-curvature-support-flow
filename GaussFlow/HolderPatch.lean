/-
The chart identities and the computation of the tangential determinant
are adapted from UnifiedFlow/WeakRegularityPatch.lean by M. N. Ivaki.
-/
module

public import GaussFlow.HolderCompose

/-! Regularity of the homogeneous support function and positivity on tangent spaces. -/

public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology NNReal ContDiff Gradient Classical
open Set Metric Filter InnerProductSpace CurvatureImageIterations TauCeti

namespace GaussFlow.Holder

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d k : ℕ} {α : ℝ≥0}
  {L : ConvexBody (E (d + 2))} {f_L : PosContSphere (d + 2)}

local notation "Qd" => (E (d + 2) ≃ₗᵢ[ℝ] E (d + 2))


private theorem patch_with_det (ha : α < 1)
    (hcharts : ∀ Q : Qd,
      let u := gnomonicSupportFn L Q
      IsLocHolderContDiff α (k + 2) u univ ∧
      (∀ y : E (d + 1), ∀ v : E (d + 1), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫)) :
    IsLocHolderContDiff α (k + 2) L.innerSupportFun ({0}ᶜ : Set (E (d + 2))) ∧
    L.IsC2Plus ∧ ∀ x : Sphere (d + 2), ∃ Q : Qd, Q (northPoleVec (d + 1)) = x.1 ∧
      (fderiv ℝ (∇ (gnomonicSupportFn L Q)) 0).det =
        LinearMap.det (ConvexBody.tangentialHessian L.innerSupportFun x.1) := by
  -- On the open half-space `U_Q = {w | 0 < (Q⁻¹ w)_last}`, `h_L` is a smooth expression
  -- of `gnomonicSupportFn L Q`.
  have hchart_formula : ∀ (Q : E (d + 2) ≃ₗᵢ[ℝ] E (d + 2)) (w : E (d + 2)),
      0 < (Q.symm w) (Fin.last (d + 1)) →
      L.innerSupportFun w =
        (Q.symm w) (Fin.last (d + 1)) *
          gnomonicSupportFn L Q (((Q.symm w) (Fin.last (d + 1)))⁻¹ • gnomonicProj (d + 1) (Q.symm w)) := by
    intro Q w hw
    set t : ℝ := (Q.symm w) (Fin.last (d + 1))
    set y : E (d + 1) := t⁻¹ • gnomonicProj (d + 1) (Q.symm w)
    have hlift : t • Q (gnomonicLift y) = w := by
      rw [← map_smul]
      apply Q.symm.injective
      rw [Q.symm_apply_apply]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [gnomonicLift, t]
      · simp [gnomonicLift, y, gnomonicProj, Fin.init, mul_inv_cancel_left₀ hw.ne']
    conv_lhs => rw [← hlift]
    rw [L.innerSupportFun_smul_of_nonneg _ hw.le, gnomonicSupportFn, supportFn_eq_innerSupportFun]
  have hloc : ∀ z ∈ ({0}ᶜ : Set (E (d + 2))),
      ∃ U : Set (E (d + 2)), z ∈ U ∧ IsOpen U ∧ U ⊆ {0}ᶜ ∧
      IsLocHolderContDiff α (k + 2) L.innerSupportFun U := by
    intro z hz
    have hz_ne : z ≠ 0 := hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    set e : E (d + 2) := ‖z‖⁻¹ • z
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
    obtain ⟨Q, hQ⟩ := exists_orth_map_northPole he_norm
    obtain ⟨hu_cd, _⟩ := hcharts Q
    let UQ : Set (E (d + 2)) := {w | 0 < (Q.symm w) (Fin.last (d + 1))}
    have hUQ_open : IsOpen UQ :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (Fin.last (d + 1))).comp Q.symm.continuous)
    have hz_UQ : z ∈ UQ := by
      change 0 < (Q.symm z) (Fin.last (d + 1))
      have hQz : Q.symm z = ‖z‖ • northPoleVec (d + 1) := by
        apply Q.injective; rw [Q.apply_symm_apply, map_smul, hQ]
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
      rw [hQz]; simp [hzn]
    let coord : E (d + 2) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (d + 1)) |>.comp Q.symm.toContinuousLinearMap
    let proj : E (d + 2) →L[ℝ] E (d + 1) := (gnomonicProj (d + 1)).toContinuousLinearMap.comp Q.symm.toContinuousLinearMap
    have hcoord_ne : ∀ w ∈ UQ, coord w ≠ 0 := fun w hw => ne_of_gt hw
    have hh : IsLocHolderContDiff α (k + 2)
        (fun w => coord w * gnomonicSupportFn L Q ((coord w)⁻¹ • proj w)) UQ := by
      have hinv : ContDiffOn ℝ ∞ (fun w => (coord w)⁻¹) UQ :=
        coord.contDiff.contDiffOn.inv hcoord_ne
      have harg : ContDiffOn ℝ ∞ (fun w => (coord w)⁻¹ • proj w) UQ :=
        hinv.smul proj.contDiff.contDiffOn
      exact isLocHolderContDiff_mul ha.le hUQ_open
        (isLocHolderContDiff_of_contDiffOn_infty ha.le (k + 2) hUQ_open coord.contDiff.contDiffOn)
        (comp_holder_scalar ha.le hUQ_open isOpen_univ hu_cd
          (isLocHolderContDiff_of_contDiffOn_infty ha.le (k + 2) hUQ_open harg)
          (harg.of_le (by simp)) (mapsTo_univ _ _))
    refine ⟨UQ, hz_UQ, hUQ_open, ?_, isLocHolderContDiff_congr hUQ_open
      (fun w hw => (hchart_formula Q w hw).symm) hh⟩
    intro w hw heq
    have hw' := hcoord_ne w hw
    exact hw' ((congrArg coord (show w = 0 from heq)).trans (map_zero coord))
  have hhom : IsLocHolderContDiff α (k + 2) L.innerSupportFun ({0}ᶜ : Set (E (d + 2))) := by
    refine isLocHolderContDiff_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨U, hzU, hU, _, hh⟩ := hloc z hz
      exact (((isLocHolderContDiff_iff.mp hh).1).contDiffAt (hU.mem_nhds hzU)).contDiffWithinAt
    · obtain ⟨U, hzU, _, hsub, hh⟩ := hloc z hz
      obtain ⟨r, hr, hball, hK⟩ := (isLocHolderContDiff_iff.mp hh).2 z hzU
      exact ⟨r, hr, hball.trans hsub, hK⟩
  have hh_cd2 : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E (d + 2))) :=
    (isLocHolderContDiff_iff.mp hhom).1.of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))
  -- 2. For every `x ∈ Sphere (d + 2)`, relate `D² u_{L,Q}(0)` to `D² h_L(x)` on `(ℝ ∙ x)ᗮ`.
  have hpoint : ∀ x : Sphere (d + 2),
      (∀ v : (ℝ ∙ x.1)ᗮ, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ L.innerSupportFun) x.1 v.1, v.1⟫) ∧
      (∃ Q : Qd, Q (northPoleVec (d + 1)) = x.1 ∧
        (fderiv ℝ (∇ (gnomonicSupportFn L Q)) 0).det =
          LinearMap.det (ConvexBody.tangentialHessian L.innerSupportFun x.1)) := by
    intro x
    obtain ⟨Q, hQ⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp x.2)
    obtain ⟨_, hu_pd⟩ := hcharts Q
    let u := gnomonicSupportFn L Q
    have hu_eq : u = fun y => L.innerSupportFun (Q (gnomonicLift y)) := funext fun y => by
      dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
    have hQlift0 : Q (gnomonicLift (0 : E (d + 1))) = x.1 := by
      rw [gnomonicLift, map_zero, zero_add, hQ]
    have hQlift_ne : ∀ y : E (d + 1), Q (gnomonicLift y) ≠ 0 := fun y => by
      intro h0; exact gnomonicLift_ne_zero y (by simpa using congrArg Q.symm h0)
    -- `∇ u y = gnomonicProj (d + 1) (Q.symm (∇ h_L (Q (gnomonicLift y))))`.
    have hgrad_u : ∇ u = fun y => gnomonicProj (d + 1) (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y)))) := by
      funext y
      have hdiff_h : DifferentiableAt ℝ L.innerSupportFun (Q (gnomonicLift y)) :=
        (hh_cd2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hQlift_ne y))).differentiableAt (by norm_num)
      have hfd_u : HasFDerivAt u
          ((fderiv ℝ L.innerSupportFun (Q (gnomonicLift y))).comp
            (Q.toContinuousLinearMap.comp (gnomonicEmbed (d + 1)).toContinuousLinearMap)) y := by
        rw [hu_eq]
        exact hdiff_h.hasFDerivAt.comp y
          (Q.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))
      have hgr_at : HasGradientAt u
          (gnomonicProj (d + 1) (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y))))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd_u using 1
        ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap,
          ← inner_gnomonicEmbed_right]
        rw [← Q.inner_map_map, Q.apply_symm_apply]
        have hgh := hdiff_h.hasGradientAt.hasFDerivAt.fderiv
        rw [hgh]; rfl
      exact hgr_at.gradient
    -- Differentiate `∇ u` at `y = 0`.
    have hgrad_h_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) x.1 := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (d + 2))) :=
        (toDual ℝ (E (d + 2))).symm.contDiff.comp_contDiffOn
          (hh_cd2.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      have hx_ne : x.1 ≠ 0 := fun h0 => by
        have := mem_sphere_zero_iff_norm.mp x.2; rw [h0, norm_zero] at this; norm_num at this
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt one_ne_zero
    have hfd_grad_u : fderiv ℝ (∇ u) 0 =
        (gnomonicProj (d + 1)).toContinuousLinearMap.comp
          (Q.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (∇ L.innerSupportFun) x.1).comp
              (Q.toContinuousLinearMap.comp (gnomonicEmbed (d + 1)).toContinuousLinearMap))) := by
      rw [hgrad_u]
      have hgr0 : HasFDerivAt (∇ L.innerSupportFun) (fderiv ℝ (∇ L.innerSupportFun) x.1)
          (Q (gnomonicLift (0 : E (d + 1)))) := by
        rw [hQlift0]; exact hgrad_h_diff.hasFDerivAt
      have h1 := ((gnomonicProj (d + 1)).toContinuousLinearMap.hasFDerivAt.comp (0 : E (d + 1))
        (Q.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E (d + 1))
          (hgr0.comp (0 : E (d + 1))
            (Q.toContinuousLinearMap.hasFDerivAt.comp (0 : E (d + 1)) (hasFDerivAt_gnomonicLift 0))))).fderiv
      exact h1
    -- Isometric equivalence `Φ : E (d + 1) ≃ₗ[ℝ] (ℝ ∙ x.1)ᗮ` sending `y ↦ Q (gnomonicEmbed (d + 1) y)`.
    have hmem_orth : ∀ y : E (d + 1), Q (gnomonicEmbed (d + 1) y) ∈ (ℝ ∙ x.1)ᗮ := fun y => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hQ, Q.inner_map_map,
        real_inner_comm, inner_gnomonicEmbed_northPoleVec]
    have hproj_inv : ∀ v : (ℝ ∙ x.1)ᗮ, Q (gnomonicEmbed (d + 1) (gnomonicProj (d + 1) (Q.symm v.1))) = v.1 := fun v => by
      have hlast : (Q.symm v.1) (Fin.last (d + 1)) = 0 := by
        set v0 : E (d + 2) := v.1
        have h1 : ⟪x.1, v0⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
        rw [← hQ, ← Q.symm.inner_map_map, Q.symm_apply_apply, northPoleVec,
          EuclideanSpace.inner_single_left] at h1
        simpa using h1
      apply Q.symm.injective
      rw [Q.symm_apply_apply]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hlast]
      · simp [gnomonicProj, Fin.init]
    let Φ : E (d + 1) ≃ₗ[ℝ] (ℝ ∙ x.1)ᗮ :=
      { toFun := fun y => ⟨Q (gnomonicEmbed (d + 1) y), hmem_orth y⟩
        invFun := fun v => gnomonicProj (d + 1) (Q.symm v.1)
        map_add' := fun a b => by ext; simp
        map_smul' := fun r a => by ext; simp
        left_inv := fun y => by simp
        right_inv := fun v => Subtype.ext (hproj_inv v) }
    have hinner_eq : ∀ y₁ y₂ : E (d + 1),
        ⟪fderiv ℝ (∇ u) 0 y₁, y₂⟫ = ⟪fderiv ℝ (∇ L.innerSupportFun) x.1 (Φ y₁).1, (Φ y₂).1⟫ := by
      intro y₁ y₂
      rw [hfd_grad_u]
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
      rw [← Q.inner_map_map]
      change ⟪Q (Q.symm (fderiv ℝ (∇ L.innerSupportFun) x.1 (Q (gnomonicEmbed (d + 1) y₁)))),
        Q (gnomonicEmbed (d + 1) y₂)⟫ = _
      rw [Q.apply_symm_apply]; rfl
    constructor
    · -- Positivity of tangential Hessian at `x`.
      intro v hv
      set y := Φ.symm v
      have hy_ne : y ≠ 0 := fun h0 => hv (by simpa [y] using congrArg Φ h0)
      have hΦy : (Φ y).1 = v.1 := congrArg Subtype.val (Φ.apply_symm_apply v)
      rw [← hΦy, ← hinner_eq y y]
      exact hu_pd 0 y hy_ne
    · -- Determinant equality `det (tangentialHessian h_L x) = det (fderiv (∇ u) 0)`.
      have hconj : (fderiv ℝ (∇ u) 0).toLinearMap =
          Φ.symm.toLinearMap.comp
            ((ConvexBody.tangentialHessian L.innerSupportFun x.1).comp Φ.toLinearMap) := by
        refine LinearMap.ext fun y => ?_
        apply ext_inner_right ℝ
        intro z
        rw [ContinuousLinearMap.coe_coe, hinner_eq y z]
        have htang := ConvexBody.inner_tangentialHessian_eq L.innerSupportFun x.1 (Φ y) (Φ z)
        rw [← htang]
        have hΦ_inner : ∀ a b : (ℝ ∙ x.1)ᗮ, ⟪a, b⟫ = ⟪Φ.symm a, Φ.symm b⟫ := fun a b => by
          have ha := hproj_inv a; have hb := hproj_inv b
          change ⟪a.1, b.1⟫ = ⟪gnomonicProj (d + 1) (Q.symm a.1), gnomonicProj (d + 1) (Q.symm b.1)⟫
          conv_lhs => rw [← ha, ← hb]
          rw [Q.inner_map_map, (gnomonicEmbed (d + 1)).inner_map_map]
        rw [hΦ_inner, Φ.symm_apply_apply]
        rfl
      have hdet_eq : (fderiv ℝ (∇ u) 0).det =
          LinearMap.det (ConvexBody.tangentialHessian L.innerSupportFun x.1) := by
        change LinearMap.det (fderiv ℝ (∇ u) 0).toLinearMap = _
        rw [hconj]
        exact LinearMap.det_conj (ConvexBody.tangentialHessian L.innerSupportFun x.1) Φ.symm
      exact ⟨Q, hQ, hdet_eq⟩
  rw [ConvexBody.isC2Plus_def]
  exact ⟨hhom, ⟨hh_cd2, fun x => (hpoint x).1⟩, fun x => (hpoint x).2⟩

/-- Local Hölder regularity and a positive definite Hessian in all gnomonic charts
give the same regularity of the support function away from zero and positivity
of its tangential Hessian. -/
theorem patch_regular (ha : α < 1)
    (hcharts : ∀ Q : Qd,
      let u := gnomonicSupportFn L Q
      IsLocHolderContDiff α (k + 2) u univ ∧
      (∀ y : E (d + 1), ∀ v : E (d + 1), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫)) :
    IsLocHolderContDiff α (k + 2) L.innerSupportFun ({0}ᶜ : Set (E (d + 2))) ∧
    L.IsC2Plus := by
  obtain ⟨hh, hp, _⟩ := patch_with_det ha hcharts
  exact ⟨hh, hp⟩

theorem patch (ha : α < 1)
    (hcharts : ∀ Q : Qd,
      let u := gnomonicSupportFn L Q
      IsLocHolderContDiff α (k + 2) u univ ∧
      (∀ y : E (d + 1), ∀ v : E (d + 1), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫) ∧
      (∀ y : E (d + 1), (fderiv ℝ (∇ u) y).det =
        (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 2 : ℝ) / 2)) *
          f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)))) :
    IsLocHolderContDiff α (k + 2) L.innerSupportFun ({0}ᶜ : Set (E (d + 2))) ∧
    L.IsC2Plus ∧ ∀ x : Sphere (d + 2), L.gaussCurvature x = (f_L x)⁻¹ := by
  obtain ⟨hh, hp, hdet⟩ := patch_with_det (L := L) (k := k) ha
    (fun Q => ⟨(hcharts Q).1, (hcharts Q).2.1⟩)
  refine ⟨hh, hp, fun x => ?_⟩
  obtain ⟨Q, hQ, hdet_eq⟩ := hdet x
  have hdet0 := (hcharts Q).2.2 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.one_rpow, one_mul] at hdet0
  have hv : sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere 0) = x := by
    apply Subtype.ext
    change Q (gnomonicSphere (0 : E (d + 1))).1 = x.1
    rw [show (gnomonicSphere (0 : E (d + 1))).1 = northPoleVec (d + 1) by
      simp [gnomonicSphere, gnomonicLift, northPoleVec], hQ]
  rw [hdet_eq, hv] at hdet0
  rw [ConvexBody.gaussCurvature_def, hdet0]

end GaussFlow.Holder
