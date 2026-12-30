module
public import GaussFlow.EntropyFatou

/-! # Theorems 7.1 and 7.3 -/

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


variable {D : ℕ → ConvexBody (Ambient n)} {Y : ℕ → Ambient n}

theorem cluster_pos (hp : p ≠ 1) (hp₀ : 0 < p) (hx : IsPoint p φ K x)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hD : Tendsto D atTop (𝓝 K)) (hY : Tendsto Y atTop (𝓝 y))
    (hc : ∀ i, IsPoint p φ (D i) (Y i)) : x = y := by
  have hy : y ∈ K := member_limit hD hY (fun i => interior_subset (hc i).1)
  have he : functional p φ K y ≤ functional p φ K x := by
    refine le_of_tendsto_of_tendsto (functional_tendsto hp₀ hφ hφ₀ hD hY)
      (functional_tendsto hp₀ hφ hφ₀ hD tendsto_const_nhds) ?_
    filter_upwards [eventually_interior hD tendsto_const_nhds hx.1] with i hi
    exact (hc i).min hp hφ hφ₀ (mem_domain p hi)
  by_contra hne
  exact (hx.strict hp hφ hφ₀ (by rwa [Domain,ite_eq_left hp₀]) hne).not_ge he

/-- Theorem 7.1. Along every convergent subsequence of entropy points
the limiting point must optimize the functional of the limiting body. -/
theorem theorem_7_1 (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (ha : Admissible p φ K)
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (haD : ∀ i, Admissible p φ (D i))
    (hD : Tendsto D atTop (𝓝 K)) :
    Tendsto (fun i => point p φ (D i)) atTop (𝓝 (point p φ K)) := by
  by_cases hp : p = 1
  · simp [point,hp]
  have hx := point_spec hn hi hφ hφ₀ ha
  have he := fun i => point_spec hn (hiD i) hφ hφ₀ (haD i)
  apply CurvatureImageIterations.tendsto_of_subseq_tendsto_eq
  intro σ hσ
  obtain ⟨y,_,τ,hτ,ht⟩ := member_subseq (X := fun i => point p φ (D (σ i)))
    (hD.comp hσ.tendsto_atTop) (fun i => interior_subset (he (σ i)).1)
  let ρ := σ ∘ τ
  have hd := hD.comp (hσ.comp hτ).tendsto_atTop
  have hy : point p φ K = y := by
    by_cases h : 0 < p
    · exact cluster_pos hp h hx hφ hφ₀ hd ht (fun i => he (ρ i))
    exact cluster_fatou hp hx hφ hφ₀ hd ht (fun i => he (ρ i))
  refine ⟨τ,hτ,?_⟩
  rw [hy]
  exact ht

theorem shifted_pos (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    ∀ u, 0 < shifted p φ K u := (point_spec hn hi hφ hφ₀ ha).pos

theorem shifted_cont (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) :
    Continuous (shifted p φ K) := gap_cont K _

theorem shifted_moment_pos (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    0 < moment (dω n) φ p (shifted p φ K) := by
  let : Nonempty (Sphere n) := directions_nonempty n
  exact moment_pos _ hφ hφ₀ (shifted_cont p φ K) (shifted_pos hn hi hφ hφ₀ ha) p

theorem shifted_moment_limit (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (ha : Admissible p φ K)
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (haD : ∀ i, Admissible p φ (D i)) (hD : Tendsto D atTop (𝓝 K)) :
    Tendsto (fun i => moment (dω n) φ p (shifted p φ (D i))) atTop
      (𝓝 (moment (dω n) φ p (shifted p φ K))) :=
  integral_tendsto hD (theorem_7_1 hn hφ hφ₀ hi ha hiD haD hD) (point_spec hn hi hφ hφ₀ ha).1
    hφ hφ₀ (g := fun r => r ^ p)
    (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx)))

theorem shifted_log_limit (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (ha : Admissible p φ K)
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (haD : ∀ i, Admissible p φ (D i)) (hD : Tendsto D atTop (𝓝 K)) :
    Tendsto (fun i => logMoment (dω n) φ (shifted p φ (D i))) atTop
      (𝓝 (logMoment (dω n) φ (shifted p φ K))) :=
  integral_tendsto hD (theorem_7_1 hn hφ hφ₀ hi ha hiD haD hD) (point_spec hn hi hφ hφ₀ ha).1
    hφ hφ₀ (g := Real.log) (continuousOn_id.log fun _ hx => ne_of_gt hx)

/-- Theorem 7.3. All three ranges in the paper are included. -/
theorem theorem_7_3 (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (ha : Admissible p φ K)
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (haD : ∀ i, Admissible p φ (D i)) (hD : Tendsto D atTop (𝓝 K)) :
    Tendsto (fun i => A p φ (D i)) atTop (𝓝 (A p φ K)) := by
  have hv := UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hD
  by_cases hp : p = 0
  · simp only [A,ite_eq_left hp]
    exact hv.mul (((shifted_log_limit hn hφ hφ₀ hi ha hiD haD hD).neg.div_const _).rexp)
  simp only [A,ite_eq_right hp]
  exact hv.mul ((shifted_moment_limit hn hφ hφ₀ hi ha hiD haD hD).rpow_const
    (Or.inl (shifted_moment_pos hn hi hφ hφ₀ ha).ne'))

def bodies (p : ℝ) (φ : Profile n) :=
  {K : ConvexBody (Ambient n) | (interior (K : Set (Ambient n))).Nonempty ∧ Admissible p φ K}

theorem point_continuous (p : ℝ) (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ContinuousOn (point p φ) (bodies p φ) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro K
  apply tendsto_iff_seq_tendsto.mpr
  intro D hD
  exact theorem_7_1 hn hφ hφ₀ K.property.1 K.property.2
    (fun i => (D i).property.1) (fun i => (D i).property.2)
    (continuous_subtypeVal.continuousAt.tendsto.comp hD)

theorem A_continuous (p : ℝ) (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ContinuousOn (A p φ) (bodies p φ) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro K
  apply tendsto_iff_seq_tendsto.mpr
  intro D hD
  exact theorem_7_3 hn hφ hφ₀ K.property.1 K.property.2
    (fun i => (D i).property.1) (fun i => (D i).property.2)
    (continuous_subtypeVal.continuousAt.tendsto.comp hD)

end GaussFlow.Entropy
