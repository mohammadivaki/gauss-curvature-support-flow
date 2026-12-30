import GaussFlow.Position
import UnifiedFlow.ImageBody

/-! # The mixed-volume quotient under the transformations of §8.2 -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow

open UnifiedFlow.Image
open CurvatureImageIterations (E translate linearImage translate_eq_vadd supportOnSphere
  HasOriginInInterior hasOriginInInterior_linearImage hasOriginInInterior_translate_neg)

namespace GaussFlow.Critical

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K J L : ConvexBody (Ambient n)}


abbrev index (n : ℕ) := -((n+1 : ℕ) : ℝ)
abbrev one (n : ℕ) : Profile n := fun _ => 1

theorem index_neg (n : ℕ) : index n < 0 := by unfold index; exact neg_lt_zero.mpr (by positivity)

theorem index_ne (n : ℕ) : index n ≠ 1 := ((index_neg n).trans zero_lt_one).ne

theorem one_pos (n : ℕ) (u : Sphere n) : 0 < one n u := zero_lt_one

theorem one_cont (n : ℕ) : Continuous (one n) := continuous_const

theorem mass_one (n : ℕ) : mass (dω n) (one n) = (dω n).real univ := by
  simp [mass,one]

theorem mass_pos_one (n : ℕ) : 0 < (dω n).real univ :=
  CurvatureImageIterations.sphereMeasure_real_univ_pos (Nat.succ_pos n)

theorem powerMean_eq (K : ConvexBody (Ambient n)) :
    Affine.powerMean (index n) K =
      moment (dω n) (one n) (index n) (supportFn K) / (dω n).real univ := by
  simp only [Affine.powerMean,Affine.avg,moment,one,div_one]
  rfl

theorem unit_iff (K : ConvexBody (Ambient n)) :
    Affine.powerMean (index n) K = 1 ↔
      moment (dω n) (one n) (index n) (supportFn K) = mass (dω n) (one n) := by
  rw [powerMean_eq,mass_one,div_eq_one_iff_eq (mass_pos_one _).ne']

theorem volume_map (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)
    (K : ConvexBody (Ambient n)) : vol (linearImage T.toLinearMap K) = vol K :=
  CurvatureImageIterations.vol_linearImage_of_det_eq_one hT K

theorem mix_map (hn : 0 < n) (T : Ambient n ≃ₗ[ℝ] Ambient n)
    (hT : LinearMap.det T.toLinearMap = 1) (K J : ConvexBody (Ambient n)) :
    mix (linearImage T.toLinearMap K) (linearImage T.toLinearMap J) = mix K J := by
  have he := Affine.mixed_covariant (show 2 ≤ n+1 by omega) T K J
  rw [hT,abs_one,one_mul] at he
  rw [mix_eq,mix_eq]
  exact he

theorem integral (I : IsImage (index n) (one n) K J) (L : ConvexBody (Ambient n)) :
    mix J L = vol K * Affine.avg (fun u =>
      supportOnSphere K u ^ (index n - 1) * supportOnSphere L u) := by
  let f : C(Sphere n,ℝ) := ⟨WeakMeasure.rhs (index n) (coeff (one n) K) (one n) K,
    WeakMeasure.rhs_cont I.inside (one_cont n) (one_pos n)⟩
  have hf (u : Sphere n) : 0 < f u := WeakMeasure.rhs_pos I.inside (one_pos n)
    (coeff_pos (one_cont n) (one_pos n) I.inside) u
  rw [mix_integral L hf I.area]
  have he (u : Sphere n) : L.innerSupportFun u.val * f u =
      coeff (one n) K * (K.innerSupportFun u.val ^ (index n - 1) *
        L.innerSupportFun u.val) := by
    change L.innerSupportFun u.val * (coeff (one n) K * K.innerSupportFun u.val ^
      (index n - 1) / (1:ℝ)) = _
    ring
  simp_rw [he]
  rw [integral_const_mul,coeff,mass_one]
  change _ = vol K * ((∫ u : Sphere n, K.innerSupportFun u.val ^ (index n - 1) *
    L.innerSupportFun u.val ∂dω n) / (dω n).real univ)
  have := mass_pos_one n
  field_simp

theorem test_map (hn : 0 < n) (T : Ambient n ≃ₗ[ℝ] Ambient n)
    (hT : LinearMap.det T.toLinearMap = 1)
    (I : IsImage (index n) (one n) K J)
    (H : IsImage (index n) (one n) (linearImage T.toLinearMap K) L)
    (D : ConvexBody (Ambient n)) (hi : (interior (D : Set (Ambient n))).Nonempty) :
    mix L D = mix (linearImage T.toLinearMap J) D := by
  obtain ⟨x,hx⟩ := hi
  let A := linearImage T.symm.toLinearMap (translate D (-x))
  have hA : HasOriginInInterior A := hasOriginInInterior_linearImage
    (hasOriginInInterior_translate_neg hx)
  have hv : linearImage T.toLinearMap A = (-x) +ᵥ D := by
    rw [← translate_eq_vadd]
    exact Affine.inv_image T.symm _
  have f (B : ConvexBody (Ambient n)) : mix B D = mix B (linearImage T.toLinearMap A) := by
    rw [hv]
    simpa only [zero_vadd] using (mix_translate 0 (-x) B D).symm
  have he := Affine.first_moment_covariant (show 2 ≤ n+1 by omega) I.inside hA T
  rw [Affine.det_inverse,hT,inv_one,abs_one,one_mul] at he
  rw [f L,f (linearImage T.toLinearMap J),mix_map hn T hT,integral I,integral H,volume_map T hT,he]

/-- Minkowski's equality case gives the image up to translation, which
suffices for both B and the ratio in (7.1). -/
theorem invariants (hn : 0 < n) (T : Ambient n ≃ₗ[ℝ] Ambient n)
    (hT : LinearMap.det T.toLinearMap = 1)
    (I : IsImage (index n) (one n) K J)
    (H : IsImage (index n) (one n) (linearImage T.toLinearMap K) L) :
    vol L = vol J ∧ mix (linearImage T.toLinearMap K) L = mix K J := by
  let B := linearImage T.toLinearMap J
  have hB : (interior (B : Set (Ambient n))).Nonempty := by
    obtain ⟨x,hx⟩ := I.full
    exact ⟨T x,Affine.interior_image T hx⟩
  have h₁ : mix L B = vol B := (test_map hn T hT I H B hB).trans (mix_self B)
  have h₂ : mix B L = vol L := (test_map hn T hT I H L H.full).symm.trans (mix_self L)
  have hv := equal_vol hn H.full hB h₁ h₂
  obtain ⟨x,hx⟩ := translate_of_eq hn hB H.full hv.symm (h₂.trans hv)
  refine ⟨hv.trans (volume_map T hT J),?_⟩
  rw [hx,← mix_map hn T hT K J]
  simpa only [zero_vadd] using mix_translate 0 x (linearImage T.toLinearMap K) B

end GaussFlow.Critical
