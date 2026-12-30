module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
import all PaperLib.Geometry.Convex.MixedVolume.SmoothSupport

/-!
# Smooth approximation for §10

Adapted from Google DeepMind's PaperLib under Apache-2.0,
`Geometry/Convex/MixedVolume/SmoothSupport.lean`, §1,
commit `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`.
In the proof of `exists_isC2Plus_dist_lt` we retain smoothness of the
support function after mollification and addition of a ball.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

section Density

/-- Approximation in the Hausdorff metric by smooth bodies with positive curvature. -/
theorem exists_smooth_strict_dist_lt {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : ConvexBody (EuclideanSpace ℝ (Fin n)), (ContDiffOn ℝ ∞ K'.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∧ K'.IsC2Plus) ∧ dist K' K < ε := by
  let h : En n → ℝ := K.innerSupportFun
  set L : ℝ := sSup ((‖·‖) '' (K : Set (En n))); have hL : 0 ≤ L := K.sSup_norm_image_nonneg
  have hlip (x y : En n) : |h x - h y| ≤ L * ‖x - y‖ := by
    simp only [h, innerSupportFun_eq_supportFun_toDual]
    have h1 := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ (En n) x)
      (InnerProductSpace.toDual ℝ (En n) y)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at h1
  have hcont : Continuous h := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous
  have hhom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  set α : ℝ := ε / 2; have hα : 0 < α := half_pos hε
  set η : ℝ := ε / (4 * (L + 1)); have hη : 0 < η := by positivity
  let h₀ : En n → ℝ := radialMollify h η
  have hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set (En n)) :=
    (contDiffOn_radialMollify hcont hη).of_le (by simp)
  have hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x := fun x _ hc ↦
    radialMollify_smul_of_nonneg hhom η x hc
  have hh₀_sub := radialMollify_add_le hcont hhom K.innerSupportFun_add_le hη
  let K₀ : ConvexBody (En n) := ofInnerSupportFun h₀ hh₀_hom hh₀_sub
  let K' : ConvexBody (En n) := K₀ + ConvexBody.closedBall (0 : En n) _ hα.le
  have hK₀_supp : K₀.innerSupportFun = h₀ := innerSupportFun_ofInnerSupportFun h₀ hh₀_hom hh₀_sub
  have hK'_supp (x : En n) : K'.innerSupportFun x = h₀ x + α * ‖x‖ := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_add, supportFun_closedBall,
      ← innerSupportFun_eq_supportFun_toDual, hK₀_supp, InnerProductSpace.toDual_apply_apply,
      inner_zero_right, zero_add, LinearIsometryEquiv.norm_map]
  have hK'_diff : ContDiffOn ℝ ∞ K'.innerSupportFun ({0}ᶜ : Set (En n)) := by
    rw [funext hK'_supp]
    exact (contDiffOn_radialMollify hcont hη).add
      (contDiffOn_const.mul (fun _ hx ↦ (contDiffAt_norm (n := ∞) ℝ hx).contDiffWithinAt))
  refine ⟨K', ⟨hK'_diff, IsC2Plus.add_closedBall_of_contDiffOn
    (hK₀_supp.symm ▸ hh₀_diff) 0 hα⟩, ?_⟩
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine lt_of_le_of_lt (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_)
    (show (3 / 4 : ℝ) * ε < ε by linarith)
  rintro _ ⟨f, hf, rfl⟩; dsimp only
  let x : En n := (InnerProductSpace.toDual ℝ (En n)).symm f
  have hx_norm : ‖x‖ ≤ 1 := by simpa [x] using mem_closedBall_zero_iff.mp hf
  rw [show f = InnerProductSpace.toDual ℝ (En n) x from
      ((InnerProductSpace.toDual ℝ (En n)).apply_symm_apply f).symm,
    ← K'.innerSupportFun_eq_supportFun_toDual x, ← K.innerSupportFun_eq_supportFun_toDual x]
  by_cases hx0 : x = 0
  · rw [hx0, K'.innerSupportFun_zero, K.innerSupportFun_zero, sub_self, abs_zero]; positivity
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set u : En n := (unitDir hx0 : En n); have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere (unitDir hx0)
  have hdiff_u : |K'.innerSupportFun u - h u| ≤ (3 / 4 : ℝ) * ε := by
    have h1 : |h₀ u - h u| ≤ L * η := abs_radialMollify_sub_le hcont hL hlip hη hu
    have hLη : L * η ≤ ε / 4 := by
      simp only [η]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [show K'.innerSupportFun u - h u = (h₀ u - h u) + α by
      rw [hK'_supp, hu, mul_one]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hα]; simp only [α]; linarith)
  rw [← norm_smul_unitDir hx0, K'.innerSupportFun_smul_of_nonneg u hxpos.le,
    K.innerSupportFun_smul_of_nonneg u hxpos.le, ← mul_sub, abs_mul, abs_of_pos hxpos]
  exact (mul_le_mul hx_norm hdiff_u (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Density
end ConvexBody
