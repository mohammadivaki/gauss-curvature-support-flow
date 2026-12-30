import GaussFlow.DissipationDistance
import GaussFlow.RoundSequence

/-! # Mean square and uniform distance on bounded families of convex bodies -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open UnifiedFlow
open CurvatureImageIterations (linearImage unitBall continuous_linearImage
  supportOnSphere_unitBall supportOnSphere_eq_innerSupportFun)
open GaussFlow.Critical (one index)

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ}

open WeakRescale (sh)

private def squareMean (J K : ConvexBody (Ambient n)) : ℝ :=
  mean (fun u => (sh J u - sh K u)^2)

private theorem squareMean_continuous (n : ℕ) :
    Continuous (fun p : ConvexBody (Ambient n) × ConvexBody (Ambient n) =>
      squareMean p.1 p.2) := by
  have hc : Continuous (sh (n := n)) :=
    (Isometry.of_dist_eq WeakRescale.metric).continuous
  have hi := (integrate (dω n)).continuous.comp
    (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).pow 2)
  exact hi.div_const _

private theorem squareMean_positive {J K : ConvexBody (Ambient n)} (h : 0 < dist J K) :
    0 < squareMean J K := by
  have he : ∃ v, sh J v ≠ sh K v := by
    by_contra! h'
    rw [← WeakRescale.metric, ContinuousMap.ext h', dist_self] at h
    exact h.false
  obtain ⟨v,hv⟩ := he
  have hc : Continuous (fun u => (sh J u - sh K u)^2) :=
    ((sh J).continuous.sub (sh K).continuous).pow 2
  exact div_pos (integral_pos_of_integrable_nonneg_ne_zero (μ := dω n)
    hc (integrable_cont _ hc) (fun u => sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv)).ne')
    (Critical.mass_pos_one n)

/-- On a bounded family of convex bodies, small mean square difference
of the supports implies small Hausdorff distance. -/
theorem mean_to_uniform (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J K : ConvexBody (Ambient n),
      (∀ u : Directions n, J.innerSupportFun u.val ≤ 2) →
      (∀ u : Directions n, K.innerSupportFun u.val ≤ 2) →
      mean (fun u => (J.innerSupportFun u.val - K.innerSupportFun u.val)^2) < ε →
      dist J K < r := by
  let S := {J : ConvexBody (Ambient n) | (J : Set (Ambient n)) ⊆ closedBall 0 2}
  let A := (S ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hs : IsCompact S := ConvexBody.isCompact_setOf_subset (isCompact_closedBall _ _)
  have ha : IsCompact A := (hs.prod hs).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hm (J : ConvexBody (Ambient n)) (hj : ∀ u : Directions n, J.innerSupportFun u.val ≤ 2) :
      J ∈ S := (Center.profile_support J).subset_ball (by norm_num) hj
  by_cases h : A.Nonempty
  · obtain ⟨p,hp,hi⟩ := ha.exists_isMinOn h (squareMean_continuous n).continuousOn
    refine ⟨squareMean p.1 p.2, squareMean_positive (hr.trans_le hp.2), ?_⟩
    intro J K hJ hK h₀
    change squareMean J K < squareMean p.1 p.2 at h₀
    by_contra! h'
    have hmem : (J,K) ∈ A := ⟨⟨hm J hJ,hm K hK⟩,h'⟩
    have hle := hi hmem
    exact h₀.not_ge hle
  exact ⟨1,one_pos,fun J K hJ hK _ => lt_of_not_ge fun h' =>
    h ⟨(J,K),⟨hm J hJ,hm K hK⟩,h'⟩⟩

theorem dist_ball_iff {J : ConvexBody (Ambient n)} {r : ℝ} (hr : 0 ≤ r) :
    dist J (unitBall (n+1)) ≤ r ↔ ∀ u : Directions n, |J.innerSupportFun u.val - 1| ≤ r := by
  rw [← WeakRescale.metric, ContinuousMap.dist_le hr]
  apply forall_congr'
  intro u
  have hu : sh (unitBall (n+1)) u = 1 :=
    (supportOnSphere_eq_innerSupportFun _ u).symm.trans (supportOnSphere_unitBall u)
  rw [hu, Real.dist_eq]
  rfl

end GaussFlow.Dissipation
