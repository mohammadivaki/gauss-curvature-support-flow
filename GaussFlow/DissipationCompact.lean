import GaussFlow.DissipationDistance

/-! # Compactness in a fixed frame in §8.2

An eventual bound for the support function in one fixed frame gives
a uniform bound in the original coordinates. The polar volume fixes
the inner radius. Thus the curvature image argument of §8.1 applies
without further changes of frame.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open UnifiedFlow
open GaussFlow.Critical (one index)

open CurvatureImageIterations (linearImage coe_linearImage
  subset_closedBall_iff_supportOnSphere_le)

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n} {t : ℝ}
    (P : Image.Family hn (index n) (one n) z C L)
    (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)

include P

theorem support_bounds (hb : ∀ᶠ t : ℝ in atTop, ∀ u, height T C t u ∈ Icc (1/2) 2) :
    ∃ a > (0:ℝ), ∃ b : ℝ, ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 hb
  have hc : ContinuousOn (fun t => Spherical.Space.S n (z t)) (Icc 0 s) :=
    (Spherical.Space.S n).continuous.comp_continuousOn (P.flow.cont.mono Icc_subset_Ici_self)
  obtain ⟨X,hX⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨Y,hY⟩ := (isCompact_closedBall (0 : Ambient n) 2).exists_bound_of_continuousOn
    T.symm.toLinearMap.continuous_of_finiteDimensional.continuousOn
  let R := max 1 (max X Y)
  have hR : 0 < R := one_pos.trans_le (le_max_left _ _)
  have hX' : X ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hY' : Y ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hsub (t : ℝ) (ht : 0 ≤ t) : (C t : Set (Ambient n)) ⊆ closedBall 0 R := by
    rcases le_total t s with h | h
    · apply (subset_closedBall_iff_supportOnSphere_le hR.le).mpr
      intro u
      change (C t).innerSupportFun u.val ≤ R
      rw [P.support _ ht]
      exact (le_abs_self _).trans (((Spherical.Space.S n (z t)).norm_coe_le_norm u).trans
        ((hX _ ⟨ht,h⟩).trans hX'))
    · have hI : (linearImage T.toLinearMap (C t) : Set (Ambient n)) ⊆ closedBall 0 2 :=
        (subset_closedBall_iff_supportOnSphere_le (by norm_num : (0:ℝ) ≤ 2)).mpr
          (fun u => (hs t h u).2)
      intro x hx
      rw [mem_closedBall_zero_iff,← T.symm_apply_apply x]
      refine (hY (T x) (hI ?_)).trans hY'
      rw [coe_linearImage]
      exact ⟨x,hx,rfl⟩
  obtain ⟨a,ha,hin⟩ := Critical.radius n hR
  refine ⟨a,ha,R,fun t ht u => ?_⟩
  rw [← P.support t ht u]
  exact ⟨hin (P.image t ht) (hsub t ht) u,
    (subset_closedBall_iff_supportOnSphere_le hR.le).mp (hsub t ht) u⟩

theorem fixed_subsequence (hb : ∀ᶠ t : ℝ in atTop, ∀ u, height T C t u ∈ Icc (1/2) 2) :
    ∃ (B : Polar.Body n) (s : ℕ → ℝ), IsEllipsoid B.K ∧
      Tendsto s atTop atTop ∧ Tendsto (C ∘ s) atTop (𝓝 B.K) ∧
      Image.IsImage (index n) (one n) B.K B.K := by
  obtain ⟨a,ha,b,hh⟩ := support_bounds P T hb
  obtain ⟨K,s,_,hs,hK,_,I⟩ := P.first_fixed ha hh (Critical.index_ne n)
  have hc := Image.coeff_pos (g:=one n) P.flow.contφ P.flow.posφ I.inside
  obtain ⟨hsm,_⟩ := WeakRegularity.regular (p:=index n) (φ:=fun _ => 1) hn I.inside
    hc (fun _ => contDiffAt_const) (fun _ => one_pos) I.area
  exact ⟨⟨K,hn,I.inside,hsm⟩,s,critical_fixed hn I,hs,hK,I⟩

end GaussFlow.Dissipation
