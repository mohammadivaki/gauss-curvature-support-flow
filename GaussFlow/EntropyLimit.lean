module
public import GaussFlow.EntropyPoint

/-! # Continuity of the support integrals in Theorems 7.1 and 7.3 -/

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


variable {ι : Type*} {l : Filter ι} {D : ι → ConvexBody (Ambient n)} {X : ι → Ambient n}

theorem gap_continuous (n : ℕ) :
    Continuous (fun z : (ConvexBody (Ambient n) × Ambient n) × Sphere n =>
      Center.gap z.1.1 z.1.2 z.2) :=
  ((profile_joint n).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
    ((continuous_snd.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))

theorem gap_tendsto (hD : Tendsto D l (𝓝 K)) (hX : Tendsto X l (𝓝 x)) (u : Sphere n) :
    Tendsto (fun i => Center.gap (D i) (X i) u) l (𝓝 (Center.gap K x u)) :=
  (gap_continuous n).continuousAt.tendsto.comp
    ((hD.prodMk_nhds hX).prodMk_nhds tendsto_const_nhds)

theorem eventually_interior (hD : Tendsto D l (𝓝 K)) (hX : Tendsto X l (𝓝 x))
    (hx : x ∈ interior (K : Set (Ambient n))) :
    ∀ᶠ i in l, X i ∈ interior (D i : Set (Ambient n)) := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty (gap_cont K x).continuousOn
  have hp := half_pos (gap_pos hx u)
  filter_upwards [hD.eventually (ball_mem_nhds K hp),
    hX.eventually (ball_mem_nhds x hp)] with i hi hi'
  apply interior_of_gap
  intro v
  have h₁ := (abs_le.mp (K.abs_innerSupportFun_sub_le_dist (D i)
    (y := v.val) (by simp [norm_eq_of_mem_sphere]))).2
  change profile K v - profile (D i) v ≤ dist K (D i) at h₁
  rw [dist_comm] at h₁
  have h₂ : Center.gap K x v - Center.gap (D i) x v ≤ dist (D i) K := by
    unfold Center.gap
    linarith
  have h₃ := mem_ball.mp hi'
  rw [dist_comm] at h₃
  have hmin : Center.gap K x u ≤ Center.gap K x v := hm (mem_univ v)
  linarith only [hmin,mem_ball.mp hi,h₂,h₃,gap_near (D i) x (X i) v]

theorem integral_tendsto (hD : Tendsto D l (𝓝 K)) (hX : Tendsto X l (𝓝 x))
    (hx : x ∈ interior (K : Set (Ambient n))) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) :
    Tendsto (fun i => ∫ u, g (Center.gap (D i) (X i) u) / φ u ∂dω n) l
      (𝓝 (∫ u, g (Center.gap K x u) / φ u ∂dω n)) := by
  let S := {z : ConvexBody (Ambient n) × Ambient n | z.2 ∈ interior (z.1 : Set (Ambient n))}
  let F := fun z : ConvexBody (Ambient n) × Ambient n => fun u => g (Center.gap z.1 z.2 u) / φ u
  have hc : ContinuousOn (fun z => ∫ u, F z u ∂dω n) S := by
    refine continuousOn_integral_of_compact_support (f := F)
      isCompact_univ ?_ (fun _ x _ hx => (hx (mem_univ x)).elim)
    exact (hg.comp ((gap_continuous n).continuousOn (s := S ×ˢ Set.univ)) (fun z hz => gap_pos hz.1 z.2)).div
      (hφ.comp continuous_snd).continuousOn (fun _ _ => (hφ₀ _).ne')
  exact (hc (K,x) hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hD.prodMk_nhds hX,eventually_interior hD hX hx⟩)


theorem functional_tendsto (hp : 0 < p) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hD : Tendsto D l (𝓝 K)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => functional p φ (D i) (X i)) l (𝓝 (functional p φ K x)) := by
  let F := fun z : ConvexBody (Ambient n) × Ambient n => fun u => primitive p (Center.gap z.1 z.2 u) / φ u
  have hc : Continuous (Function.uncurry F) :=
    ((primitive_cont' hp).comp (gap_continuous n)).div
      (hφ.comp continuous_snd) (fun _ => (hφ₀ _).ne')
  have ht := continuous_parametric_integral_of_continuous (μ := dω n) hc isCompact_univ
  simp only [setIntegral_univ] at ht
  exact ht.continuousAt.tendsto.comp (hD.prodMk_nhds hX)

theorem member_limit [l.NeBot] (hD : Tendsto D l (𝓝 K)) (hX : Tendsto X l (𝓝 x))
    (hY : ∀ i, X i ∈ D i) : x ∈ K := by
  apply core_subset (le_refl 0)
  intro u
  exact ge_of_tendsto (gap_tendsto hD hX u)
    (Eventually.of_forall fun i => sub_nonneg.mpr ((profile_support (D i)).inner_le (hY i) u))

theorem member_subseq {D : ℕ → ConvexBody (Ambient n)} {X : ℕ → Ambient n}
    (hD : Tendsto D atTop (𝓝 K)) (hX : ∀ i, X i ∈ D i) :
    ∃ x ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (X ∘ σ) atTop (𝓝 x) := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨R,hR,hr⟩ := (Metric.isBounded_range_of_tendsto D hD).subset_closedBall_lt 0 K
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (profile_cont K).continuousOn
  have h (i : ℕ) : X i ∈ closedBall (0 : Ambient n) (R + |M|) := by
    refine (profile_support (D i)).subset_ball (by positivity) ?_ (hX i)
    intro u
    have hu := (abs_le.mp ((D i).abs_innerSupportFun_sub_le_dist K
      (y := u.val) (by simp [norm_eq_of_mem_sphere]))).2
    change profile (D i) u - profile K u ≤ dist (D i) K at hu
    have hMu : profile K u ≤ M := hM ⟨u,mem_univ _,rfl⟩
    linarith only [hu,hMu,le_abs_self M,mem_closedBall.mp (hr (mem_range_self i))]
  obtain ⟨x,_,σ,hσ,ht⟩ := (isCompact_closedBall (0 : Ambient n) (R + |M|)).tendsto_subseq h
  exact ⟨x,member_limit (hD.comp hσ.tendsto_atTop) ht (fun i => hX (σ i)),σ,hσ,ht⟩

end GaussFlow.Entropy
