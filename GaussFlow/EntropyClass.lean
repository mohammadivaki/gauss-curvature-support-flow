module
public import GaussFlow.EntropyDiameter
public import GaussFlow.EntropyPassage

/-! # The uniform support estimate of Theorem 7.4 -/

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


/-- The three entropy classes of Theorem 7.4. -/
structure InClass (p a : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) : Prop where
  full : (interior (K : Set (Ambient n))).Nonempty
  cases : Admissible p φ K
  volume : vol K = omega n
  origin : point p φ K = 0
  bound : Bound p a φ (profile K)

theorem InClass.inside (H : InClass p a φ K)
    (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    (0 : Ambient n) ∈ interior (K : Set (Ambient n)) := by
  rw [← H.origin]
  exact (point_spec hn H.full hφ hφ₀ H.cases).1

theorem InClass.shifted_eq (H : InClass p a φ K) : shifted p φ K = profile K := by
  rw [shifted,H.origin,gap_zero]

theorem InClass.shifted_bound (H : InClass p a φ K) :
    Bound p a φ (shifted p φ K) := H.shifted_eq.symm ▸ H.bound

theorem admissible_limit {D : ℕ → ConvexBody (Ambient n)}
    (ha : ∀ i, Admissible p φ (D i)) (hD : Tendsto D atTop (𝓝 K)) :
    Admissible p φ K := by
  by_cases hu : φ = (fun _ => 1) ∧ p ≠ 1
  · exact Or.inl hu
  by_cases hp : p ≤ -(n:ℝ)
  · exact Or.inr (Or.inl hp)
  have he (i) := ((ha i).resolve_left hu).resolve_left hp
  refine Admissible.of_even p (he 0).1 (fun u => ?_)
  have ht (w : Sphere n) : Tendsto (fun i => profile (D i) w) atTop (𝓝 (profile K w)) :=
    (profile_joint n).continuousAt.tendsto.comp (hD.prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (ht (-u))
    ((ht u).congr' (Eventually.of_forall fun i => ((he i).2 u).symm))

/-- The entropy point and the bound on the entropy functional persist at a
Hausdorff limit. The volume normalization excludes lower-dimensional limits. -/
theorem class_closed (p a : ℝ) (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    IsClosed {K | InClass p a φ K} := by
  apply isSeqClosed_iff_isClosed.mp
  intro D K h hD
  have H (i) : InClass p a φ (D i) := h i
  have hi := fun i => (H i).full
  have ha := fun i => (H i).cases
  have hv : vol K = omega n := tendsto_nhds_unique
    (UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hD)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (H i).volume.symm))
  have hk : (interior (K : Set (Ambient n))).Nonempty := by
    apply (K.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
    have hpos := (omega_pos n).trans_eq hv.symm
    exact pos_iff_ne_zero.mpr fun hh => by simp [vol,Measure.real,hh] at hpos
  have had := admissible_limit ha hD
  have he : point p φ K = 0 := tendsto_nhds_unique
    (theorem_7_1 hn hφ hφ₀ hk had hi ha hD)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (H i).origin.symm))
  refine ⟨hk,had,hv,he,?_⟩
  rw [← gap_zero K,← he]
  change Bound p a φ (shifted p φ K)
  have ht := shifted_moment_limit hn hφ hφ₀ hk had hi ha hD
  have hl := shifted_log_limit hn hφ hφ₀ hk had hi ha hD
  have hb (i) := (H i).shifted_bound
  unfold Bound at hb ⊢
  split_ifs at hb ⊢
  · exact le_of_tendsto ht (Eventually.of_forall hb)
  · exact ge_of_tendsto (hl.neg.div_const _).rexp (Eventually.of_forall hb)
  · exact ge_of_tendsto ht (Eventually.of_forall hb)


/-- Theorem 7.4. Blaschke selection gives compactness of the entropy
class. A zero minimum of the support would put its entropy point on
a supporting hyperplane. For the even class we use the width bound. -/
theorem theorem_7_4 (hn : 0 < n) (hp : -((n:ℝ)+1) < p)
    (ha : 0 < a) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ (K : ConvexBody (Ambient n)), InClass p a φ K →
      ∀ u, r ≤ profile K u ∧ profile K u ≤ R := by
  let : Nonempty (Sphere n) := directions_nonempty n
  let S := {K | InClass p a φ K}
  obtain ⟨R,hR,hr⟩ := lemma_6_1 hn hp ha hφ hφ₀
  have hb (K) (hK : InClass p a φ K) : (K : Set (Ambient n)) ⊆ closedBall 0 R := by
    intro x hx
    have h₀ := hK.inside hn hφ hφ₀
    exact mem_closedBall.mpr ((dist_le_diam_of_mem K.isCompact.isBounded hx (interior_subset h₀)).trans
      (hr K hK.full hK.cases hK.volume hK.shifted_bound))
  have hu (K) (hK : InClass p a φ K) (u : Sphere n) : profile K u ≤ R := by
    obtain ⟨x,hx,hxu⟩ := (profile_support K u).1
    rw [← hxu]
    have he := real_inner_le_norm x u.val
    rw [norm_eq_of_mem_sphere,mul_one] at he
    exact he.trans (mem_closedBall_zero_iff.mp (hb K hK hx))
  have hc : IsCompact S :=
    (ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) R)).of_isClosed_subset
      (class_closed p a hn hφ hφ₀) (fun K hK => hb K hK)
  by_cases hs : S.Nonempty
  · obtain ⟨⟨L,u⟩,⟨hL,_⟩,hm⟩ := (hc.prod (isCompact_univ (X := Sphere n))).exists_isMinOn
      (hs.prod univ_nonempty) (profile_joint _).continuousOn
    have H : InClass p a φ L := hL
    have hl : 0 < profile L u := by
      rw [← gap_zero]
      exact gap_pos (H.inside hn hφ hφ₀) u
    obtain ⟨b,hb',hw⟩ := width_lower hR (omega_pos n) n
    refine ⟨min (profile L u) (b/2),R,lt_min hl (half_pos hb'),hR,?_⟩
    intro K hK v
    refine ⟨?_,hu K hK v⟩
    by_cases he : ∀ w, profile K (-w) = profile K w
    · have h₀ := hK.inside hn hφ hφ₀
      have hpos : ∀ w, 0 < profile K w := by rw [← gap_zero]; exact gap_pos h₀
      have h := hw K _ h₀ hK.volume.ge (profile_support K) hpos (hu K hK) v
      rw [Support.width,he] at h
      exact (min_le_right _ _).trans (by linarith)
    exact (min_le_left _ _).trans (hm (a := (K,v)) ⟨hK,mem_univ _⟩)
  exact ⟨1,1,one_pos,one_pos,fun K hK => (hs ⟨K,hK⟩).elim⟩

end GaussFlow.Entropy
