module
public import GaussFlow.EntropyReflection
public import GaussFlow.EntropyBoundary

/-!
# Lemma 3.1 and Definition 3.3

The unweighted case uses the reflection argument. For p ≤ −n in
ambient dimension n+1 the weighted constrained minima remain in the
interior by the divergence of the boundary integral.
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


theorem point_spec (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    IsPoint p φ K (point p φ K) := by
  rcases ha with ⟨rfl,hp⟩|hp|⟨he,hK⟩
  · obtain ⟨x,hx⟩ := exists_unweighted hp hi
    rwa [point_eq hp hφ hφ₀ hx]
  · obtain ⟨x,h⟩ := exists_weighted hn hp hφ hφ₀ hi
    rwa [point_eq (by linarith [Nat.cast_nonneg (α := ℝ) n]) hφ hφ₀ h]
  · rw [point_even p hi hφ hφ₀ he hK]
    exact isPoint_even p hi he hK

theorem IsPoint.min (he : IsPoint p φ K x) (hp : p ≠ 1)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    IsMinOn (functional p φ K) (Domain p K) x := by
  intro y hy
  by_cases h : x = y
  · exact (congrArg _ h).le
  exact (he.strict hp hφ hφ₀ hy h).le

theorem characterization (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) (hp : p ≠ 1) :
    IsPoint p φ K x ↔ x ∈ Domain p K ∧ IsMinOn (functional p φ K) (Domain p K) x := by
  refine ⟨fun h => ⟨mem_domain p h.1,h.min hp hφ hφ₀⟩,?_⟩
  rintro ⟨hx,hmin⟩
  have he := point_spec hn hi hφ hφ₀ ha
  have hh : point p φ K = x := by
    by_contra h
    exact (he.strict hp hφ hφ₀ hx h).not_ge (hmin (mem_domain p he.1))
  rwa [← hh]

theorem lemma_3_1 (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) (hp : p ≠ 1) :
    ∃! x, IsPoint p φ K x := by
  have h := point_spec hn hi hφ hφ₀ ha
  exact ⟨_,h,fun _ hy => hy.unique h hp hφ hφ₀⟩

/-- The vector equation in Lemma 3.1 and Definition 3.3. -/
theorem point_iff (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) (hp : p ≠ 1) :
    point p φ K = x ↔ x ∈ interior (K : Set (Ambient n)) ∧
      (∫ u : Sphere n, (1 / (φ u * Center.gap K x u ^ (1-p))) • u.val ∂dω n) = 0 := by
  constructor
  · rintro rfl
    have H := point_spec hn hi hφ hφ₀ ha
    exact ⟨H.1,H.integral hφ hφ₀⟩
  rintro ⟨hx,he⟩
  exact point_eq hp hφ hφ₀ ⟨hx,(centered_iff hφ hφ₀ (gap_cont K x) (gap_pos hx)).mpr he⟩

theorem IsPoint.gt_one (he : IsPoint p φ K x) (hp : 1 < p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hy : y ∈ K) (hne : x ≠ y) :
    Center.energy K p φ x < Center.energy K p φ y := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have h := he.strict hp.ne' hφ hφ₀ (y := y) (by rwa [Domain,ite_eq_left hp₀]) hne
  rw [functional_eq hp₀.ne',functional_eq hp₀.ne',orientation,ite_eq_right hp.not_gt,neg_neg] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

theorem IsPoint.lt_one (he : IsPoint p φ K x) (hp₀ : 0 < p) (hp : p < 1)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hy : y ∈ K) (hne : x ≠ y) :
    Center.energy K p φ y < Center.energy K p φ x := by
  have h := he.strict hp.ne hφ hφ₀ (y := y) (by rwa [Domain,ite_eq_left hp₀]) hne
  rw [functional_eq hp₀.ne',functional_eq hp₀.ne',orientation,ite_eq_left hp,neg_div,
    neg_mul,neg_mul,neg_lt_neg_iff] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

theorem IsPoint.log (he : IsPoint 0 φ K x)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hy : y ∈ interior (K : Set (Ambient n))) (hne : x ≠ y) :
    -logMoment (dω n) φ (Center.gap K x) < -logMoment (dω n) φ (Center.gap K y) := by
  simpa only [functional_zero] using
    he.strict zero_ne_one hφ hφ₀ (mem_domain 0 hy) hne

theorem IsPoint.neg (he : IsPoint p φ K x) (hp : p < 0)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hy : y ∈ interior (K : Set (Ambient n))) (hne : x ≠ y) :
    Center.energy K p φ x < Center.energy K p φ y := by
  have hp' := hp.trans zero_lt_one
  have h := he.strict hp'.ne hφ hφ₀ (mem_domain p hy) hne
  rw [functional_eq hp.ne,functional_eq hp.ne,orientation,ite_eq_left hp'] at h
  exact lt_of_mul_lt_mul_left h (div_pos_of_neg_of_neg (by norm_num) hp).le

theorem point_zero (_hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (h0 : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hc : Centered p φ (profile K)) :
    point p φ K = 0 := by
  by_cases hp : p = 1
  · rw [point,ite_eq_left hp]
  exact point_eq hp hφ hφ₀ ⟨h0,by rwa [gap_zero]⟩

end GaussFlow.Entropy
