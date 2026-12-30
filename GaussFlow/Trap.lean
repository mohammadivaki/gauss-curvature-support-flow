import GaussFlow.TrapContinue
import GaussFlow.TrapDistance

/-!
# A fixed frame in §8.2

We start at a member of the sequence given by John's theorem. The volume
deficit controls the change of the support during the initial time interval
of length D. From that time on, the differential inequality bounds this
change independently of the length of the interval.
-/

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

variable {n : ℕ} {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
    (P : Image.Family hn (index n) (one n) z C L)
    (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)
    {a b M D y ε : ℝ}

include P in
theorem trap_of_round (hr : ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      Tendsto (fun i => linearImage (T i).toLinearMap (C (s i))) atTop (𝓝 (unitBall (n+1))))
    (hy : 0 < y) (hy' : y ≤ 1/2) (hM : 0 < M) (hD : 0 < D)
    (hgap : ∀ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 →
      ∀ α β : ℝ, 0 < α → α+D ≤ β →
      (∀ t ∈ Icc α β, ∀ u, |height T C t u - 1| ≤ y) →
      1 - E C β ≤ M * deriv (E C) β) :
    ∃ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 ∧
      ∀ᶠ t : ℝ in atTop, ∀ u, |height T C t u - 1| ≤ y := by
  obtain ⟨ε,hε,hd⟩ := mean_to_uniform n (show 0 < y/4 by positivity)
  obtain ⟨s,U,hs,ht,hU,hu⟩ := hr
  have he (K : ℝ) : ∀ᶠ i in atTop, K * (1 - E C (s i)) < ε := by
    have hh := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ((tendsto_one P).comp ht)).const_mul K
    rw [sub_self,mul_zero] at hh
    exact hh.eventually (gt_mem_nhds hε)
  obtain ⟨i,hi,hshort,hlong⟩ := ((Metric.tendsto_nhds.mp hu (y/4) (by positivity)).and
    ((he ((2:ℝ)^(n+3)*D)).and (he (4*(2:ℝ)^(n+3)*M)))).exists
  let f := fun t => dist (linearImage (U i).toLinearMap (C t)) (unitBall (n+1))
  have hf : ContinuousOn f (Ici (s i)) := by
    intro t ht
    exact (((frame_continuous P (U i)).mono (Ici_subset_Ici.mpr (hs i).le)) t ht).dist
      continuousWithinAt_const
  have hi' : f (s i) < y/4 := hi
  refine ⟨U i,hU i,?_⟩
  have hstep (b : ℝ) (hb : s i < b) (h : ∀ t ∈ Icc (s i) b, f t ≤ y) : f b < y := by
    have h₀ (t) (ht : t ∈ Icc (s i) b) (u) : |height (U i) C t u - 1| ≤ y :=
      (dist_ball_iff hy.le).mp (h t ht) u
    have hb' (t) (ht : t ∈ Icc (s i) b) (u) : height (U i) C t u ∈ Icc (1/2) 2 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (h₀ _ ht u)
      constructor <;> linarith
    have hh (t) (ht : t ∈ Icc (s i) b) (ht' : s i+D ≤ t) :
        1 - E C t ≤ M * deriv (E C) t := hgap (U i) (hU i) (s i) t (hs i) ht'
          (fun r hr => h₀ r (Icc_subset_Icc_right ht.2 hr))
    have hg := delayed_distance P (U i) (hU i) (hs i) hb hD hM hb' hh hshort hlong hε hd
    exact (dist_triangle _ (linearImage (U i).toLinearMap (C (s i))) _).trans_lt
      ((add_lt_add hg hi').trans (by linarith))
  have htail := continuation hf (hi'.trans (by linarith : y/4 < y)) hstep
  filter_upwards [eventually_ge_atTop (s i)] with t ht
  exact (dist_ball_iff hy.le).mp (htail t ht).le

end GaussFlow.Dissipation
