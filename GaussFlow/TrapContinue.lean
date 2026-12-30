import GaussFlow.TrapCompact

/-! # Continuity of the Hausdorff distance in a fixed frame -/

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

theorem continuation {f : ℝ → ℝ} (hc : ContinuousOn f (Ici a)) (hi : f a < y)
    (hstep : ∀ s, a < s → (∀ t ∈ Icc a s, f t ≤ y) → f s < y) :
    ∀ t ∈ Ici a, f t < y := by
  intro t ht
  by_contra! h
  have he (r : ℝ) (hr : a ≤ r) (hy : y ≤ f r) :
      ∃ s ∈ Icc a r, f s = y :=
    intermediate_value_Icc hr (hc.mono Icc_subset_Ici_self) ⟨hi.le, hy⟩
  let S := (Icc a t) ∩ f ⁻¹' {y}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨r,hr,hr'⟩ := he t ht h
  obtain ⟨s,⟨hs₀,hs₁⟩,hmin⟩ := hs.exists_isMinOn ⟨r,hr,hr'⟩ continuousOn_id
  change f s = y at hs₁
  have has : a < s := lt_of_le_of_ne hs₀.1 (fun e => hi.ne (e.symm ▸ hs₁))
  apply hs₁.not_lt
  apply hstep s has
  intro b hb
  by_contra! hh
  obtain ⟨u,hu,hu'⟩ := he b hb.1 hh.le
  have hsu : s ≤ u := hmin (show u ∈ S from ⟨⟨hu.1,hu.2.trans (hb.2.trans hs₀.2)⟩,hu'⟩)
  exact hh.ne' ((le_antisymm hb.2 (hsu.trans hu.2)).symm ▸ hs₁)

include P in
theorem frame_continuous :
    ContinuousOn (fun s => linearImage T.toLinearMap (C s)) (Ici 0) := by
  refine (continuous_linearImage _).comp_continuousOn ?_
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc := (Spherical.Space.S n).continuous.comp_continuousOn P.flow.cont
  have h : ∀ t ∈ Ici 0, WeakRescale.sh (C t) = Spherical.Space.S n (z t) :=
    fun r hr => ContinuousMap.ext (P.support _ hr)
  apply (tendsto_iff_dist_tendsto_zero.mp (hc t ht)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← WeakRescale.metric, h t ht, h s hs]
  rfl

end GaussFlow.Dissipation
