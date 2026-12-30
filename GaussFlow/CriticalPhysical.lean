import GaussFlow.ContractExists
import GaussFlow.Dissipation

/-! # The critical flow in the original time variable

Passing to the volume normalization cancels the dilation in the change
of time, both for the support function and for the inverse Gauss map.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow

namespace GaussFlow.Critical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {hn : 0 < n} {X : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {D : Set ℝ}
    {s : Ambient n → ℝ} {a r : ℝ → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}

theorem physical_family (hn : 0 < n) (hX : Nonextendible (index n) (one n) D X ν)
    (H : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t) :
    ∃ P : Polar.Family n D, (∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u) ∧
      ExpandsOn n (index n) (one n) D P.h P.S := by
  obtain ⟨P,hP,hF⟩ := Contract.family hn hX
  exact ⟨P,fun t ht u => (DFunLike.congr_fun (hP t ht) u).trans (congrFun (H t ht) u),hF⟩

theorem normed_ellipsoid (B : Polar.Body n) (he : GaussFlow.IsEllipsoid B.K) :
    Contract.Ellipsoid (Contract.normed B).K := by
  obtain ⟨T,hT⟩ := he
  let c := dilation (Contract.support B.K)
  have hc : 0 < c := dilation_pos (Contract.volume_pos B)
  have hi : Function.Injective (c • T.toLinearMap) :=
    fun x y h => T.injective (smul_right_injective _ hc.ne' (show c • T x = c • T y from h))
  let A := LinearEquiv.ofBijective (c • T.toLinearMap)
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨A,?_⟩
  change c • B.K = _
  rw [hT]
  ext x
  rw [ConvexBody.coe_smul]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨T y,⟨y,hy,rfl⟩,rfl⟩

theorem physical_end (U : Unscale n (index n) (fun _ => 1) s z D a r) :
    Tendsto (fun t : D => r t.val) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro x
  have hh : max 0 x ∈ r '' D := by rw [U.range,mem_Ici]; exact le_max_left (0:ℝ) x
  obtain ⟨t,ht,he⟩ := hh
  filter_upwards [eventually_ge_atTop (⟨t,ht⟩ : D)] with q hq
  exact (le_max_right _ x).trans (he ▸ U.mono.monotoneOn ht q.prop hq : max 0 x ≤ r q.val)

theorem physical_rescale (F : Image.Family hn (index n) (one n) z C L)
    (U : Unscale n (index n) (fun _ => 1) s z D a r)
    (hX : Nonextendible (index n) (one n) D X ν)
    (H : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t)
    {t : ℝ} (ht : t ∈ D) :
    Embedding.support (rescale (X t)) = normalized (Contract.support (C (r t))) := by
  obtain ⟨A,hA,h,_⟩ := Dissipation.slice F (U.maps ht)
  have hx : Embedding.support (X t) = Contract.support (Contract.scaled A (U.pos (r t))).K := by
    rw [Contract.scaled_support]
    apply ContinuousMap.ext
    intro u
    change Motion.support X t u = a (r t) * A.h u
    rw [H t ht,h]
    rfl
  rw [support_rescale (Hausdorff.volume_pos (hX.flow.surface _ ht)),hx,
    Contract.scaled_normalized,hA]

theorem full_limit (F : Image.Family hn (index n) (one n) z C L)
    (U : Unscale n (index n) (fun _ => 1) s z D a r)
    (hX : Nonextendible (index n) (one n) D X ν)
    (H : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t)
    (B : Polar.Body n) (he : GaussFlow.IsEllipsoid B.K)
    (h : UnifiedFlow.SmoothLimit atTop (fun t : ℝ => normalized (Contract.support (C t)))
      (normalized (Contract.support B.K))) :
    ∃ J : Polar.Body n, Contract.Ellipsoid J.K ∧ FullLimit D X (Contract.support J.K) := by
  refine ⟨Contract.normed B,normed_ellipsoid B he,?_⟩
  have heq : (fun t : D => Embedding.support (rescale (X t.val))) =
      fun t : D => normalized (Contract.support (C (r t.val))) :=
    funext fun t => physical_rescale F U hX H t.prop
  rw [FullLimit,heq,Contract.normed_support]
  constructor
  · intro j
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => (physical_end U).eventually (Metric.tendstoUniformlyOn_iff.mp (h.1 j) ε hε)
  · intro j
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => (physical_end U).eventually (Metric.tendstoUniformlyOn_iff.mp (h.2 j) ε hε)

end GaussFlow.Critical
