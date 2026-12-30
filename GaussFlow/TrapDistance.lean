import GaussFlow.TrapCompact

/-! # The initial interval and the interval of validity of the deficit estimate -/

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

include P hT in
theorem delayed_distance (ha : 0 < a) (hab : a < b) (hD : 0 < D) (hM : 0 < M)
    (hb : ∀ t ∈ Icc a b, ∀ u, height T C t u ∈ Icc (1/2) 2)
    (hgap : ∀ t ∈ Icc a b, a+D ≤ t → 1 - E C t ≤ M * deriv (E C) t)
    (hshort : (2:ℝ)^(n+3)*D*(1 - E C a) < ε)
    (hlong : 4*(2:ℝ)^(n+3)*M*(1 - E C a) < ε)
    (hε : 0 < ε)
    (hd : ∀ J K : ConvexBody (Ambient n),
      (∀ u : Directions n, J.innerSupportFun u.val ≤ 2) →
      (∀ u : Directions n, K.innerSupportFun u.val ≤ 2) →
      mean (fun u => (J.innerSupportFun u.val - K.innerSupportFun u.val)^2) < ε →
      dist J K < y) :
    dist (linearImage T.toLinearMap (C b)) (linearImage T.toLinearMap (C a)) < 2 * y := by
  let c := min (a+D) b
  have hac : a < c := lt_min (by linarith) hab
  have hcb : c ≤ b := min_le_right _ _
  have hx : c - a ≤ D := by linarith [show c ≤ a+D from min_le_left _ _]
  have hbc : ∀ t ∈ Icc a c, ∀ u, height T C t u ∈ Icc (1/2) 2 :=
    fun t ht => hb t (Icc_subset_Icc_right hcb ht)
  have he : 0 ≤ E C c - E C a :=
    sub_nonneg.mpr (monotone P ha.le (ha.trans hac).le hac.le)
  have h₁ : mean (fun u => (height T C c u - height T C a u)^2) < ε := by
    refine (displacement P T hT ha hac hbc).trans_lt (lt_of_le_of_lt ?_ hshort)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity))
      (sub_le_sub (le_one P (ha.trans hac).le) le_rfl) he (by positivity)
  have h₂ : mean (fun u => (height T C b u - height T C c u)^2) < ε := by
    rcases hcb.eq_or_lt with heq | hlt
    · simpa only [heq,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mean,integral_zero,zero_div]
        using hε
    have hc : c = a+D := min_eq_left (le_of_not_gt (fun h => hlt.ne (min_eq_right h.le)))
    refine (displacement_uniform P T hT (ha.trans hac) hlt
      (fun t ht => hb t (Icc_subset_Icc_left hac.le ht)) hM
      (fun t ht => hgap t ⟨(hac.trans ht.1).le, ht.2.le⟩ (hc ▸ ht.1.le))).trans_lt
        (lt_of_le_of_lt ?_ hlong)
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (monotone P ha.le (ha.trans hac).le hac.le) _) (by positivity)
  let J := fun t => linearImage T.toLinearMap (C t)
  have hJ (t) (ht : t ∈ Icc a b) (u : Directions n) : (J t).innerSupportFun u.val ≤ 2 :=
    (hb t ht u).2
  have hc : c ∈ Icc a b := ⟨hac.le,hcb⟩
  have hd₁ := hd (J c) (J a) (hJ _ hc) (hJ _ (left_mem_Icc.mpr hab.le)) h₁
  have hd₂ := hd (J b) (J c) (hJ _ (right_mem_Icc.mpr hab.le)) (hJ _ hc) h₂
  rw [two_mul]
  exact (dist_triangle (J b) (J c) (J a)).trans_lt (add_lt_add hd₂ hd₁)

end GaussFlow.Dissipation
