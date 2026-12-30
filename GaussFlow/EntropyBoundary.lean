module
public import GaussFlow.EntropyBasic
public import GaussFlow.EntropyCap
public import GaussFlow.MonotoneBound

/-! # The weighted minimum in Lemma 3.1 -/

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


/-- For p ≤ −n in dimension n+1 the sublevel sets stay a positive
distance from the boundary. This includes the logarithmic divergence
at the endpoint p = −n. -/
theorem sublevel_interior (hn : 0 < n) (hp : p ≤ -(n:ℝ))
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (K : ConvexBody (Ambient n)) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ interior (K : Set (Ambient n)), Center.energy K p φ x ≤ C →
      x ∈ core K r := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨R,hR,hu⟩ := radius K
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.continuousOn
  let q := -(n:ℝ) - p
  have hq : 0 ≤ q := sub_nonneg.mpr hp
  obtain ⟨r,hr,h⟩ := endpoint_lower hn hR (R^q * (φ w * C))
  refine ⟨r,hr,?_⟩
  intro x hx hC
  have hpos := gap_pos hx
  have hub := hu x (interior_subset hx)
  have hc := gap_cont K x
  have hs : Support.IsSupport ((-x) +ᵥ K : ConvexBody (Ambient n)) (Center.gap K x) := by
    rw [gap_eq]
    exact profile_support _
  refine h _ hc hpos (supp_lip hR hs hub) ?_
  have h₂ := weighted_integral_le (μ := dω n) (p := p) hφ hφ₀ hc hpos (fun u => hw (mem_univ u))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hC (hφ₀ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hR.le q))
  rw [← integral_const_mul]
  have hi (e : ℝ) : Integrable (fun u => Center.gap K x u ^ e) (dω n) :=
    int_of_cont (hc.rpow_const (fun u => Or.inl (hpos u).ne'))
  refine integral_mono (hi _) ((hi _).const_mul _) fun u => ?_
  dsimp only
  rw [show -(n:ℝ) = q + p by unfold q; ring,Real.rpow_add (hpos u)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hpos u).le (hub u) hq)
    (Real.rpow_nonneg (hpos u).le _)

theorem boundary_divergence (hn : 0 < n) (hp : p ≤ -(n:ℝ))
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hx : x ∈ frontier (K : Set (Ambient n))) :
    Tendsto (Center.energy K p φ) (𝓝[interior (K : Set (Ambient n))] x) atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨r,hr,h⟩ := sublevel_interior hn hp hφ hφ₀ K C
  have hnC : x ∉ core K r :=
    fun hxr => hx.2 (interior_of_gap (fun u => hr.trans_le (hxr u)))
  filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    ((core_compact K hr.le).isClosed.isOpen_compl.eventually_mem hnC)] with y hy hy'
  exact le_of_not_gt (fun hlt => hy' (h y hy hlt.le))

theorem exists_weighted (hn : 0 < n) (hp : p ≤ -(n:ℝ))
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ x, IsPoint p φ K x := by
  obtain ⟨C,z,hz,hbound⟩ : ∃ (C:ℝ) (z : Ambient n), z ∈ interior (K : Set (Ambient n)) ∧
      Center.energy K p φ z ≤ C := by
    by_cases hp' : -((n:ℝ)+1) ≤ p
    · let : Nonempty (Sphere n) := directions_nonempty n
      obtain ⟨R,hR,hu⟩ := radius K
      obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
      exact ⟨_,weighted_competitor hn hp' hφ hφ₀ hi hR hu (hφ₀ w) (fun u => hw (mem_univ u))⟩
    -- Outside the range in the article any interior point supplies a finite bound.
    obtain ⟨z,hz⟩ := hi
    exact ⟨_,z,hz,le_rfl⟩
  obtain ⟨r,hr,h⟩ := sublevel_interior hn hp hφ hφ₀ K C
  have hz' : z ∈ core K (r/2) := fun u => (half_le_self hr.le).trans (h z hz hbound u)
  obtain ⟨y,hy,hm⟩ := (core_compact K (half_pos hr).le).exists_isMinOn ⟨z,hz'⟩
    (energy_cont K p hφ hφ₀ (half_pos hr))
  have hy' := interior_of_gap (fun u => (half_pos hr).trans_le (hy u))
  have hp₀ : p < 0 := hp.trans_lt (neg_neg_of_pos (Nat.cast_pos.mpr hn))
  exact ⟨y,hy',center_of_minimum hp₀ hφ hφ₀ (half_pos hr) (half_lt_self hr)
    (h y hy' ((hm hz').trans hbound)) hm⟩

end GaussFlow.Entropy
