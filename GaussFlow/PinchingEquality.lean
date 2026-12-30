import GaussFlow.CriticalLimit
import GaussFlow.MonotoneSantalo
import CurvatureImageIterations.Functionals.HolderJensen

/-!
# Equality in the volume product estimate

We apply the Hölder inequality for the curvature image to the translate
of the image furnished by the Blaschke–Santaló inequality. The comparison
is the one in LpStability/SantaloEquality.lean, with the centroid
convention of §3. It applies without symmetry.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Image
open CurvatureImageIterations (E translate translate_eq_vadd supportOnSphere
  HasOriginInInterior hasOriginInInterior_translate_neg polarBody unitBall vol_translate
  functionalA functionalA_neg_n_one functionalA_pos functionalB curvatureImageFn lpSupportIntegral
  holder_jensen_le key_identity PosContSphere sphereMeasure blaschke_santalo)

namespace GaussFlow.Critical

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K J D : ConvexBody (Ambient n)}

private theorem santalo_translate (hn : 0 < n)
    (hi : (interior (J : Set (Ambient n))).Nonempty) :
    ∃ D : ConvexBody (Ambient n), ∃ hD : HasOriginInInterior D,
      vol D = vol J ∧ mix J D = vol D ∧ vol D * vol (polarBody D hD) ≤ (UnifiedFlow.ball n)^2 := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy,h⟩ := blaschke_santalo (by omega : 2 ≤ n+1)
    (translate J (-x)) (hasOriginInInterior_translate_neg hx)
  let D := translate (translate J (-x)) (-y)
  have hD : HasOriginInInterior D := hasOriginInInterior_translate_neg hy
  have he : vol D = vol J := (vol_translate _ _).trans (vol_translate _ _)
  refine ⟨D,hD,he,?_,?_⟩
  · rw [he,← mix_self J]
    unfold D
    rw [CurvatureImageIterations.translate_translate,translate_eq_vadd]
    simpa only [zero_vadd] using mix_translate 0 (-x + -y) J J
  · rw [he]
    rw [vol_translate] at h
    exact h

private theorem image_integral (I : IsImage (index n) (one n) K J) (hD : mix J D = vol D) :
    (∫ u : Sphere n, supportOnSphere D u *
      curvatureImageFn (Nat.succ_pos n) (index n) (PosContSphere.one _) K I.inside u
      ∂sphereMeasure (n+1)) = ((n+1 : ℕ) : ℝ) * vol D := by
  let f := curvatureImageFn (Nat.succ_pos n) (index n) (PosContSphere.one _) K I.inside
  let g : C(Sphere n,ℝ) := ⟨f.toFun,f.continuous'⟩
  have hm : lpSupportIntegral (index n) (PosContSphere.one _) K = mass (dω n) (one n) := I.unit
  have he (u : Sphere n) : g u = WeakMeasure.rhs (index n) (coeff (one n) K) (one n) K u := by
    change CurvatureImageIterations.vol K / ((1 / ((n+1 : ℕ):ℝ)) *
      lpSupportIntegral (index n) (PosContSphere.one _) K) *
        (K.innerSupportFun u.val ^ (index n - 1) / 1) =
      ((n:ℝ)+1) * vol K / mass (dω n) (one n) * K.innerSupportFun u.val ^ (index n - 1) / 1
    rw [hm,div_one,div_one,Nat.cast_succ,one_div,inv_mul_eq_div]
    change vol K / _ * _ = _
    rw [div_div_eq_mul_div]
    ring
  have harea : ConvexBody.areaMeasure n J = (dω n).withDensity (fun u => ENNReal.ofReal (g u)) := by
    simp_rw [he]
    exact I.area
  have h := (mix_integral D (g := g) (fun u => f.pos' u) harea).symm.trans hD
  rw [Nat.cast_succ,mul_comm]
  exact (div_eq_iff (by positivity : (n:ℝ)+1 ≠ 0)).mp h


/-- With the critical moment normalized as in §8.2, equality of the
volume product forces the curvature image to be the original body. -/
theorem equality_image (hn : 0 < n) (I : IsImage (index n) (one n) K J)
    (hv : UnifiedFlow.ball n ≤ vol K) : J = K := by
  obtain ⟨D,hD,hvD,hmD,hbs⟩ := santalo_translate hn I.full
  let φ := PosContSphere.one (n+1)
  have hc : functionalA (index n) φ D ≤ functionalA (index n) φ K := by
    rw [functionalA_neg_n_one (Nat.succ_pos n) hD,
      functionalA_neg_n_one (Nat.succ_pos n) I.inside,mul_assoc,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change vol D * vol (polarBody D hD) ≤ vol K * vol (polarBody K I.inside)
    rw [polar_volume hn I]
    exact hbs.trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hv (UnifiedFlow.ball_pos n).le)
  have hh := holder_jensen_le (Nat.succ_pos n) ((index_neg n).trans zero_lt_one) φ
    (L:=D) (x:=0) hD (curvatureImageFn (Nat.succ_pos n) (index n) φ K I.inside)
    (by rw [neg_zero,CurvatureImageIterations.translate_zero]; exact image_integral I hmD)
  rw [neg_zero,CurvatureImageIterations.translate_zero,
    key_identity (Nat.succ_pos n) (index_ne n) φ I.inside hD,mul_assoc] at hh
  have hc' := le_of_mul_le_mul_left hh
    (show 0 < ((n+1 : ℕ) : ℝ)^(n+1) by positivity)
  have hp := functionalA_pos (Nat.succ_pos n) (index n) φ I.inside
  have hrat := le_of_mul_le_mul_right ((hc'.trans hc).trans_eq (one_mul _).symm) hp
  change (vol K / vol D)^n ≤ 1 at hrat
  rw [hvD] at hrat
  have hge : vol K ≤ vol J := by
    by_contra! h
    exact hrat.not_gt (one_lt_pow₀ ((one_lt_div (vol_pos I.full)).mpr h) hn.ne')
  exact (I.fixed_of_volume hn (one_cont n) (one_pos n)
    (le_antisymm (I.compare hn (one_cont n) (one_pos n)).1 hge)).symm

end GaussFlow.Critical

