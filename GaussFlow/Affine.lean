import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge
import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import GaussFlow.Analysis

/-!
# The change of variables in §§7 and 8

Volume of the polar transforms by the inverse determinant. Differentiating
this fact along a Minkowski sum gives the covariance of the integral
in the first mixed volume of the curvature image. These calculations
adapt LpStability.{AffineCenter,FirstVariation} and Plane.ImageAffine.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory CurvatureImageIterations

namespace GaussFlow.Affine

set_option maxHeartbeats 1500000

variable {n : ℕ} {K L : ConvexBody (E n)} {g : Sphere n → ℝ}

def avg (f : Sphere n → ℝ) : ℝ :=
  (∫ u, f u ∂sphereMeasure n) / (sphereMeasure n).real univ

def powerMean (p : ℝ) (K : ConvexBody (E n)) : ℝ :=
  avg (fun u ↦ supportOnSphere K u ^ p)

theorem avg_mul (a : ℝ) (f : Sphere n → ℝ) :
    avg (fun u ↦ a * f u) = a * avg f := by
  rw [avg, integral_const_mul, avg, mul_div_assoc]

theorem sphere_int {f : Sphere n → ℝ} (hf : Continuous f) : Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)


def perturb (K : ConvexBody (E n)) (g : Sphere n → ℝ) (t : ℝ) (u : Sphere n) :=
  supportOnSphere K u + t * g u

def moment (p : ℝ) (h : Sphere n → ℝ) : ℝ := avg (fun u ↦ h u ^ p)

theorem perturb_zero (K : ConvexBody (E n)) (g : Sphere n → ℝ) :
    perturb K g 0 = supportOnSphere K := by ext; simp [perturb]

private theorem perturb_pos (h0 : HasOriginInInterior K) (hg : Continuous g) :
    ∃ δ > 0, ∀ t ∈ closedBall (0:ℝ) δ, ∀ u, 0 < perturb K g t u := by
  have hc : Continuous (Function.uncurry (perturb K g)) :=
    ((continuous_supportOnSphere K).comp continuous_snd).add
      (continuous_fst.mul (hg.comp continuous_snd))
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set (Sphere n)) ⊆
      {z | 0 < Function.uncurry (perturb K g) z} := by
    rintro ⟨t,u⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    change 0 < perturb K g 0 u
    rw [perturb_zero]; exact supportOnSphere_pos_of_hasOriginInInterior h0 _
  obtain ⟨I,W,hI,_,h1,h2,h3⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_lt continuous_const hc) hs
  obtain ⟨δ,hδ,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hI.mem_nhds (h1 (mem_singleton _)))
  exact ⟨δ,hδ,fun t ht u ↦ h3 (show (t,u) ∈ I ×ˢ W from ⟨hi ht,h2 (mem_univ _)⟩)⟩

private theorem deriv_avg {F D : ℝ → Sphere n → ℝ} {t : ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hc : ∀ a ∈ closedBall t δ, Continuous (F a))
    (hD : ContinuousOn (Function.uncurry D) (closedBall t δ ×ˢ univ))
    (hd : ∀ u, ∀ a ∈ closedBall t δ, HasDerivAt (fun a ↦ F a u) (D a u) a) :
    HasDerivAt (fun a ↦ avg (F a)) (avg (D t)) t := by
  let : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t δ).prod isCompact_univ).bddAbove_image hD.norm
  have hmem : t ∈ closedBall t δ := mem_closedBall_self hδ.le
  have hi : Continuous (D t) := continuousOn_univ.mp (hD.uncurry_left t hmem)
  have hb : ∀ᵐ u ∂sphereMeasure n, ∀ a ∈ closedBall t δ, ‖D a u‖ ≤ B :=
    Eventually.of_forall fun u a ha ↦ hB (mem_image_of_mem _ (show (a,u) ∈
      closedBall t δ ×ˢ univ from ⟨ha,mem_univ _⟩))
  have hi' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereMeasure n) (F := F) (F' := D) (bound := fun _ ↦ B) (closedBall_mem_nhds t hδ)
    (eventually_of_mem (closedBall_mem_nhds t hδ) fun a ha ↦ (hc a ha).aestronglyMeasurable)
    (sphere_int (hc t hmem)) hi.aestronglyMeasurable hb (integrable_const B)
    (Eventually.of_forall hd)
  exact hi'.2.div_const ((sphereMeasure n).real univ)

set_option maxHeartbeats 600000 in
theorem moment_deriv (h0 : HasOriginInInterior K) (hg : Continuous g) (p : ℝ) :
    HasDerivAt (fun t ↦ moment p (perturb K g t))
      (p * avg (fun u ↦ supportOnSphere K u ^ (p-1) * g u)) 0 := by
  obtain ⟨δ,hδ,hs⟩ := perturb_pos h0 hg
  let F (a : ℝ) (u : Sphere n) := perturb K g a u ^ p
  let D (a : ℝ) (u : Sphere n) := g u * p * perturb K g a u ^ (p-1)
  have hc (a : ℝ) (ha : a ∈ closedBall (0:ℝ) δ) : Continuous (F a) :=
    (show Continuous (perturb K g a) from (continuous_supportOnSphere K).add
      ((continuous_const (y := a)).mul hg)).rpow_const (fun u ↦ Or.inl (hs a ha u).ne')
  have hp : Continuous (Function.uncurry (perturb K g)) :=
    ((continuous_supportOnSphere K).comp continuous_snd).add
      (continuous_fst.mul (hg.comp continuous_snd))
  have hD : ContinuousOn (Function.uncurry D) (closedBall 0 δ ×ˢ univ) := by
    have hh : ContinuousOn (fun z : ℝ × Sphere n ↦ perturb K g z.1 z.2 ^ (p-1))
        (closedBall 0 δ ×ˢ univ) :=
      hp.continuousOn.rpow_const (fun z hz ↦ Or.inl (hs z.1 hz.1 z.2).ne')
    exact ((hg.comp (show Continuous (fun z : ℝ × Sphere n ↦ z.2) from continuous_snd)).mul
      (continuous_const (y := p))).continuousOn.mul hh
  have hd (u : Sphere n) (a : ℝ) (ha : a ∈ closedBall (0:ℝ) δ) :
      HasDerivAt (fun a ↦ F a u) (D a u) a := by
    have hh : HasDerivAt (fun a ↦ perturb K g a u) (g u) a := by
      simpa only [one_mul] using! (((hasDerivAt_id' a).mul_const (g u)).const_add (supportOnSphere K u))
    exact hh.rpow_const (p := p) (Or.inl (hs a ha u).ne')
  refine (deriv_avg (F := F) (D := D) hδ hc hD hd).congr_deriv ?_
  rw [← avg_mul]
  congr 1; funext u; unfold D
  rw [perturb_zero]
  ring

theorem adjoint_inverse (T : E n ≃ₗ[ℝ] E n) (x : E n) :
    LinearMap.adjoint T.toLinearMap (LinearMap.adjoint T.symm.toLinearMap x) = x := by
  rw [← LinearMap.comp_apply,← LinearMap.adjoint_comp,T.symm_comp,LinearMap.adjoint_id,
    LinearMap.id_apply]

theorem adjoint_injective (T : E n ≃ₗ[ℝ] E n) :
    Function.Injective (LinearMap.adjoint T.toLinearMap) :=
  Function.LeftInverse.injective (g := LinearMap.adjoint T.symm.toLinearMap)
    (fun x ↦ adjoint_inverse T.symm x)

theorem det_ne_zero (T : E n ≃ₗ[ℝ] E n) : LinearMap.det T.toLinearMap ≠ 0 :=
  by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det T).ne_zero

theorem image_translate (T : E n ≃ₗ[ℝ] E n) (K : ConvexBody (E n)) (x : E n) :
    linearImage T.toLinearMap (translate K (-x)) =
      translate (linearImage T.toLinearMap K) (-T x) := by
  ext y
  simp only [SetLike.mem_coe,mem_translate,sub_neg_eq_add]
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z + x,?_,map_add T _ _⟩
    simpa only [SetLike.mem_coe,mem_translate,sub_neg_eq_add] using hz
  · rintro ⟨z,hz,he⟩
    refine ⟨z - x,?_,?_⟩
    · simpa only [SetLike.mem_coe,mem_translate,sub_neg_eq_add,sub_add_cancel] using hz
    · rw [map_sub,he]
      exact add_sub_cancel_right _ _

theorem polar_image (T : E n ≃ₗ[ℝ] E n) (h0 : HasOriginInInterior K) :
    polarBody (linearImage T.toLinearMap K) (hasOriginInInterior_linearImage h0) =
      linearImage (LinearMap.adjoint T.symm.toLinearMap) (polarBody K h0) := by
  ext y
  simp only [SetLike.mem_coe]
  rw [mem_polarBody]
  constructor
  · intro h
    refine ⟨LinearMap.adjoint T.toLinearMap y,?_,adjoint_inverse T.symm y⟩
    rw [SetLike.mem_coe,mem_polarBody]
    intro x hx
    rw [LinearMap.adjoint_inner_right]
    exact h _ ⟨x,hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩ _ ⟨x,hx,rfl⟩
    rw [LinearMap.adjoint_inner_right]
    change ⟪T.symm (T x),z⟫ ≤ 1
    rw [T.symm_apply_apply]
    exact mem_polarBody.mp hz _ hx

theorem mean_polar (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) K = vol (polarBody K h0) / vol (unitBall n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb := vol_unitBall_pos n
  rw [powerMean,avg,vol_polarBody (by omega),sphereMeasure_real_univ (by omega)]
  field_simp

theorem mean_image (T : E n ≃ₗ[ℝ] E n) (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) (linearImage T.toLinearMap K) =
      |LinearMap.det T.symm.toLinearMap| * powerMean (-(n:ℝ)) K := by
  rw [mean_polar hn (hasOriginInInterior_linearImage h0),mean_polar hn h0,
    polar_image,vol_linearImage,LinearMap.det_adjoint,star_trivial,mul_div_assoc]

theorem image_sum (T : E n ≃ₗ[ℝ] E n) (A B : ConvexBody (E n)) (t : ℝ) :
    linearImage T.toLinearMap (A + t • B) =
      linearImage T.toLinearMap A + t • linearImage T.toLinearMap B := by
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
    exact ⟨T a,⟨a,ha,rfl⟩,t • T b,⟨T b,⟨b,hb,rfl⟩,rfl⟩,
      (show T (a+t • b) = T a + t • T b by rw [map_add,map_smul]).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
    exact ⟨a+t • b,⟨a,ha,t • b,⟨b,hb,rfl⟩,rfl⟩,
      show T (a+t • b) = T a + t • T b by rw [map_add,map_smul]⟩

theorem mixed_covariant (hn : 2 ≤ n) (T : E n ≃ₗ[ℝ] E n)
    (A B : ConvexBody (E n)) :
    (mixedVolumeContext hn).V₁ (linearImage T.toLinearMap A) (linearImage T.toLinearMap B) =
      |LinearMap.det T.toLinearMap| * (mixedVolumeContext hn).V₁ A B := by
  have hd (X Y : ConvexBody (E n)) :
      HasDerivWithinAt (fun t : ℝ ↦ vol (X + max t 0 • Y))
        ((n:ℝ) * (mixedVolumeContext hn).V₁ X Y) (Ici 0) 0 := by
    change HasDerivWithinAt _ ((n:ℝ) * ConvexBody.mixedQuermassintegral 0 X Y) _ _
    rw [ConvexBody.mixedQuermassintegral_def]
    refine (ConvexBody.hasDerivWithinAt_volume_real_add_smul (by omega) X Y).congr_deriv ?_
    congr 2
    funext i
    by_cases h : i.val < n-1
    · simp [h,show i.val + 0 + 1 < n by omega]
    · simp [h,show i.val + 0 + 1 = n by omega]
  have h₁ := hd (linearImage T.toLinearMap A) (linearImage T.toLinearMap B)
  have h₂ := (hd A B).const_mul |LinearMap.det T.toLinearMap|
  have he (t : ℝ) : vol (linearImage T.toLinearMap A + max t 0 • linearImage T.toLinearMap B) =
      |LinearMap.det T.toLinearMap| * vol (A + max t 0 • B) := by
    rw [← image_sum,vol_linearImage]
  have h := (h₁.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((h₂.congr (fun t _ ↦ he t) (he 0)).derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [mul_left_comm |LinearMap.det T.toLinearMap|] at h
  exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) h

theorem first_moment_covariant (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hL : HasOriginInInterior L) (T : E n ≃ₗ[ℝ] E n) :
    avg (fun u ↦ supportOnSphere (linearImage T.toLinearMap K) u ^ (-(n:ℝ) - 1) *
      supportOnSphere (linearImage T.toLinearMap L) u) =
    |LinearMap.det T.symm.toLinearMap| *
      avg (fun u ↦ supportOnSphere K u ^ (-(n:ℝ) - 1) * supportOnSphere L u) := by
  have hd (A B : ConvexBody (E n)) (hA : HasOriginInInterior A) :
      HasDerivWithinAt (fun t : ℝ ↦ powerMean (-(n:ℝ)) (A+t • B))
        (-(n:ℝ) * avg (fun u ↦ supportOnSphere A u ^ (-(n:ℝ)-1) * supportOnSphere B u))
        (Ici 0) 0 := by
    have hh := moment_deriv hA (continuous_supportOnSphere B) (-(n:ℝ))
    have he (t : ℝ) (ht : 0 ≤ t) :
        powerMean (-(n:ℝ)) (A+t • B) =
          moment (-(n:ℝ)) (perturb A (supportOnSphere B) t) := by
      refine congrArg avg (funext fun u ↦ ?_)
      have hv : supportOnSphere (A+t • B) u = supportOnSphere A u + supportOnSphere (t • B) u :=
        ConvexBody.innerSupportFun_add A _ u.val
      rw [hv,supportOnSphere_smul_body B ht,perturb]
    exact hh.hasDerivWithinAt.congr (fun t ht ↦ he t ht) (he 0 le_rfl)
  have h₁ := hd (linearImage T.toLinearMap K) (linearImage T.toLinearMap L)
    (hasOriginInInterior_linearImage h0)
  have h₂ := (hd K L h0).const_mul |LinearMap.det T.symm.toLinearMap|
  have he (t : ℝ) (ht : 0 ≤ t) :
      powerMean (-(n:ℝ)) (linearImage T.toLinearMap K + t • linearImage T.toLinearMap L) =
      |LinearMap.det T.symm.toLinearMap| * powerMean (-(n:ℝ)) (K+t • L) := by
    rw [← image_sum]
    apply mean_image T hn
    obtain ⟨a,_,ha,hb⟩ := exists_bounds_supportOnSphere h0
    refine hasOriginInInterior_of_pos_lower_bound ha fun u ↦ ?_
    have hv : supportOnSphere (K+t • L) u = supportOnSphere K u + supportOnSphere (t • L) u :=
      ConvexBody.innerSupportFun_add K _ u.val
    rw [hv,supportOnSphere_smul_body L ht]
    exact le_add_of_le_of_nonneg (hb u).1 (mul_nonneg ht (supportOnSphere_pos_of_hasOriginInInterior hL u).le)
  have h := (h₁.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((h₂.congr (fun t ht ↦ he t ht) (he 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [mul_left_comm |LinearMap.det T.symm.toLinearMap|] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : (n:ℝ) ≠ 0)) h


end GaussFlow.Affine
