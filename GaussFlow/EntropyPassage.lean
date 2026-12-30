module
public import GaussFlow.EntropyImage

/-!
# Theorem 7.6

We use Theorem 7.1 before passing to the limit in (3.2). The compactness
and uniqueness argument on p. 2153 is `UnifiedFlow.Image.tendsto`,
which keeps the common factor 1/(n+1) in the two mixed volume integrals.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}


variable {D E : ℕ → ConvexBody (Ambient n)}

theorem density_limit (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (ha : Admissible p φ K)
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (haD : ∀ i, Admissible p φ (D i)) (hD : Tendsto D atTop (𝓝 K)) :
    TendstoUniformly (fun i => density p φ (D i)) (density p φ K) atTop := by
  have hc : Tendsto (fun i => coefficient p φ (D i)) atTop (𝓝 (coefficient p φ K)) :=
    ((UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hD).const_mul _).div
      (shifted_moment_limit hn hφ hφ₀ hi ha hiD haD hD) (shifted_moment_pos hn hi hφ hφ₀ ha).ne'
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro u
  let U := (atTop : Filter ℕ) ×ˢ 𝓝 u
  have hx : Tendsto (@Prod.snd ℕ (Sphere n)) U (𝓝 u) := tendsto_snd
  have hd : Tendsto (fun q : ℕ × Sphere n => D q.1) U (𝓝 K) := hD.comp tendsto_fst
  have ht := theorem_7_1 hn hφ hφ₀ hi ha hiD haD hD
  have he : Tendsto (fun q : ℕ × Sphere n => point p φ (D q.1)) U (𝓝 (point p φ K)) :=
    ht.comp tendsto_fst
  have hs : Tendsto (fun q : ℕ × Sphere n => shifted p φ (D q.1) q.2)
      U (𝓝 (shifted p φ K u)) :=
    (gap_continuous n).continuousAt.tendsto.comp ((hd.prodMk_nhds he).prodMk_nhds hx)
  have hr := ((hc.comp tendsto_fst).mul (hs.rpow_const (p:=p-1)
    (Or.inl (shifted_pos hn hi hφ hφ₀ ha u).ne'))).div (hφ.continuousAt.tendsto.comp hx) (hφ₀ u).ne'
  have hl := (density_cont hn hi hφ hφ₀ ha).continuousAt.tendsto.comp hx
  exact (hl.prodMk_nhds hr).mono_right (nhds_le_uniformity _)

theorem image_tendsto (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (ha : Admissible p φ K)
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (haD : ∀ i, Admissible p φ (D i)) (hD : Tendsto D atTop (𝓝 K))
    (I : IsImage p φ K J) (I' : ∀ i, IsImage p φ (D i) (E i)) :
    Tendsto E atTop (𝓝 J) := by
  apply UnifiedFlow.Image.tendsto hn (density_cont hn hi hφ hφ₀ ha) (density_pos hn hi hφ hφ₀ ha)
    (fun i => density_cont hn (hiD i) hφ hφ₀ (haD i))
    (fun i => density_pos hn (hiD i) hφ hφ₀ (haD i))
    (density_limit hn hφ hφ₀ hi ha hiD haD hD) I.full (fun i => (I' i).full)
    I.area (fun i => (I' i).area)
  simp_rw [I.cent,fun i => (I' i).cent]
  exact UnifiedFlow.Image.center_tendsto hi hD

/-- Theorem 7.6. We allow a moving entropy point. -/
theorem theorem_7_6 (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (ha : Admissible p φ K)
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (haD : ∀ i, Admissible p φ (D i)) (hD : Tendsto D atTop (𝓝 K)) :
    Tendsto (fun i => image p φ (D i)) atTop (𝓝 (image p φ K)) :=
  image_tendsto hn hφ hφ₀ hi ha hiD haD hD (image_spec hn hi hφ hφ₀ ha)
    (fun i => image_spec hn (hiD i) hφ hφ₀ (haD i))

theorem image_continuous (p : ℝ) (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ContinuousOn (image p φ) (bodies p φ) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro K
  apply tendsto_iff_seq_tendsto.mpr
  intro D hD
  exact theorem_7_6 hn hφ hφ₀ K.property.1 K.property.2
    (fun i => (D i).property.1) (fun i => (D i).property.2)
    (continuous_subtypeVal.continuousAt.tendsto.comp hD)

theorem B_continuous (p : ℝ) (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ContinuousOn (B p φ) (bodies p φ) := by
  have hv := UnifiedFlow.Image.continuous_vol (n := n)
  have hc := hv.comp_continuousOn (image_continuous p hn hφ hφ₀)
  exact (A_continuous p hn hφ hφ₀).mul ((hv.continuousOn.div hc (fun _ hx =>
    (UnifiedFlow.Image.vol_pos (image_spec hn hx.1 hφ hφ₀ hx.2).full).ne')).pow n)

theorem normalized_image (p : ℝ) {K J : ConvexBody (Ambient n)}
    (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (I : UnifiedFlow.Image.IsImage p φ K J) :
    IsImage p φ K J := by
  have he := point_zero hn hφ hφ₀ I.inside I.balanced
  refine ⟨I.full,I.cent,?_⟩
  have hh : shifted p φ K = UnifiedFlow.Image.supportFn K := by
    rw [shifted,he,gap_zero]
    rfl
  rw [I.area]
  simp only [density,coefficient,hh,I.unit,UnifiedFlow.Image.coeff,
    UnifiedFlow.Image.supportFn,WeakMeasure.rhs]

theorem normalized_image_eq (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (ha : Admissible p φ K) (I : UnifiedFlow.Image.IsImage p φ K J) :
    image p φ K = J :=
  (image_spec hn ⟨0,I.inside⟩ hφ hφ₀ ha).unique (normalized_image p hn hφ hφ₀ I) hn

end GaussFlow.Entropy
