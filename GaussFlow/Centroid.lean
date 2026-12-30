import GaussFlow.Covariance
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import GaussFlow.Analysis

/-!
# Centroids and Santaló points in §8.2

The radial integral gives the vector moment characterizing the Santaló
point. This is the general-dimensional form of Plane.CentroidPolar.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology

namespace GaussFlow.Affine

variable {n : ℕ} {K : ConvexBody (E (n+1))}

private theorem polar_ray_moment (h0 : HasOriginInInterior K) (u : Sphere (n+1)) :
    (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (E (n+1)) - 1) •
      (polarBody K h0 : Set (E (n+1))).indicator (fun z ↦ z) (r • u.val)) =
    (1/((n:ℝ)+2) : ℝ) • ((supportOnSphere K u ^ (n+2))⁻¹ • u.val) := by
  let a := (supportOnSphere K u)⁻¹
  have hp := supportOnSphere_pos_of_hasOriginInInterior h0 u
  have ha : 0 < a := inv_pos.mpr hp
  have he (r : ℝ) (hr : 0 < r) : r • u.val ∈ (polarBody K h0 : Set (E (n+1))) ↔ r ≤ a := by
    rw [SetLike.mem_coe,mem_polarBody_iff_supportFn_le_one,supportFn_smul_vec K hr.le]
    change r * supportOnSphere K u ≤ 1 ↔ r ≤ (supportOnSphere K u)⁻¹
    rw [← one_div,le_div_iff₀ hp]
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iic a).indicator (fun r ↦ r^(n+1) • u.val) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      by_cases h : r ≤ a
      · simp only [indicator_of_mem ((he r hr).mpr h),indicator_of_mem (show r ∈ Iic a from h),
          show Module.finrank ℝ (E (n+1)) - 1 = n by simp [E], smul_smul, pow_succ]
      · simp only [indicator_of_notMem (mt (he r hr).mp h),
          indicator_of_notMem (show r ∉ Iic a from h),smul_zero]
    _ = (∫ r in (0:ℝ)..a, r^(n+1)) • u.val := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_smul_const,
        intervalIntegral.integral_of_le ha.le]
    _ = _ := by
      rw [integral_pow,smul_smul]
      congr 1
      rw [zero_pow (by omega : n+1+1 ≠ 0),sub_zero]
      simp only [a,inv_pow,Nat.cast_succ]
      ring

theorem polar_moment (h0 : HasOriginInInterior K) :
    (∫ z in (polarBody K h0 : Set (E (n+1))), z) = (1/((n:ℝ)+2) : ℝ) •
      ∫ u : Sphere (n+1), (supportOnSphere K u ^ (n+2))⁻¹ • u.val ∂sphereMeasure (n+1) := by
  have hm := (polarBody K h0).isCompact.measurableSet
  have hi : IntegrableOn (fun z : E (n+1) ↦ z) (polarBody K h0 : Set (E (n+1))) volume :=
    continuous_id.continuousOn.integrableOn_compact (polarBody K h0).isCompact
  rw [← integral_indicator hm,TauCeti.integral_eq_integral_toSphere_integral_Ioi _
    (integrable_indicator_iff hm |>.mpr hi),← integral_smul]
  exact integral_congr_ae (Eventually.of_forall (polar_ray_moment h0))


theorem polar_eq (h : HasOriginInInterior K) : polarBody K h = K.polarBody h := by
  ext x
  exact mem_polarBody.trans ConvexBody.mem_polarBody.symm

end GaussFlow.Affine

open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow UnifiedFlow
open UnifiedFlow.Image (center)

namespace GaussFlow.Critical

theorem centroid_iff {n : ℕ} {K : ConvexBody (Ambient n)}
    (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    UnifiedFlow.Image.center K = 0 ↔ Centered (index n) (one n) (Image.supportFn (K.polarBody hi)) := by
  let L := K.polarBody hi
  have hp := K.zero_mem_interior_polarBody hi
  have hu (u : Directions n) : 0 < Image.supportFn L u :=
    (L.innerSupportFun_pos_iff hp).mpr (norm_ne_zero_iff.mp (by simp))
  have he := Affine.polar_moment (K:=L) hp
  rw [Affine.polar_eq hp,show L.polarBody hp = K from K.polarBody_polarBody hi] at he
  rw [UnifiedFlow.Image.center,ChristoffelMinkowski.Spherical.centroid,he,smul_eq_zero,smul_eq_zero,
    centered_iff (f := Image.supportFn (K.polarBody hi)) (one_cont n) (one_pos n) (Convex.continuous_innerSupportFun_sphere L) hu]
  have hv := UnifiedFlow.Image.vol_pos (K:=K) ⟨0,hi⟩
  unfold UnifiedFlow.Image.vol at hv
  rw [or_iff_right (inv_ne_zero hv.ne'),or_iff_right (by positivity : (1:ℝ) / ((n:ℝ)+2) ≠ 0)]
  simp only [one,one_mul,one_div,show 1-index n = ((n+2:ℕ):ℝ) by
    unfold index; push_cast; ring,Real.rpow_natCast]
  rfl

end GaussFlow.Critical
