import GaussFlow.MonotoneCritical
import GaussFlow.CriticalMotion

/-!
# Entropies of the expanding bodies

The classical expanding solution provides the path, the curvature
function and the divergence of its outer radius used in §§5 and 7.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}

namespace Trajectory

open RadiiFlow.Motion RadiiFlow.Parabolic

variable {hn : 0 < n} {J : ConvexBody (Ambient n)}
    {ψ s : Ambient n → ℝ} {a r : ℝ → ℝ} {z : ℝ → Spherical.Space n}

theorem physical_path (G : Started hn p ψ z) (U : Unscale n p ψ s z D a r) :
    SmoothPath D (stretched a r (supp z)) := by
  obtain ⟨y,hc,hd,he⟩ := G.evolution.path
  have hi : MapsTo r (interior D) (interior (Ici 0)) := by
    intro t ht
    have hu := interior_mono (show D ⊆ Ici 0 from fun _ h => (U.domain.slab h).1) ht
    rw [interior_Ici] at hu ⊢
    exact U.zero ▸ U.mono U.domain.initial (interior_subset ht) hu
  refine ⟨fun t => a (r t) • y (r t),
    (U.cont.comp U.inverse_cont U.maps).smul (hc.comp U.inverse_cont U.maps),?_,?_⟩
  · have hr : DifferentiableOn ℝ r (interior D) :=
      fun t h => (U.clock t (interior_subset h)).differentiableAt.differentiableWithinAt
    have ha : DifferentiableOn ℝ a (interior (Ici 0)) :=
      fun t h => (U.growth t (interior_subset h)).differentiableAt.differentiableWithinAt
    have hy : DifferentiableOn ℝ (y ∘ r) (interior D) := hd.comp hr hi
    exact DifferentiableOn.smul (f := y ∘ r) (ha.comp hr hi) hy
  · intro t ht
    funext u
    rw [map_smul,smul_apply,smul_eq_mul,he _ (U.maps ht)]
    rfl

theorem of_motion (G : Started hn p ψ z) (U : Unscale n p ψ s z D a r)
    {X : ℝ → Surface n}
    (h : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t)
    (hu : ∀ c : ℝ, ∃ t ∈ D, ∃ u, c < Motion.support X t u) :
    ∃ (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n),
      EqOn (supports K) (Motion.support X) D ∧ Trajectory p (restrictSphere ψ) D K S ∧
        Outer K D := by
  have hd : Convex ℝ D := by
    rcases U.domain with he | ⟨T,_,he⟩
    · rw [he]; exact convex_Ici _
    · rw [he]; exact convex_Ico _ _
  obtain ⟨K,hK,F⟩ := of_support hn G.evolution.contφ G.evolution.posφ hd U.domain.initial
    (fun _ ht => (U.domain.slab ht).1) (physical_path G U) (Started.expands U G)
  have he : EqOn (supports K) (Motion.support X) D := fun _ ht => (hK ht).trans (h _ ht).symm
  refine ⟨K,_,he,F,fun c => ?_⟩
  obtain ⟨t,ht,u,hc⟩ := hu c
  exact ⟨t,ht,u,hc.trans_eq (congrFun (he ht) u).symm⟩

private theorem initial_eq {X : ℝ → Surface n} {Z : Surface n}
    (hX : X 0 = Z) (hZ : Embedding.support Z = WeakRescale.sh J)
    (h : EqOn (supports K) (Motion.support X) D) (h₀ : 0 ∈ D) : K 0 = J := by
  have he := h h₀
  rw [Motion.support,hX,hZ] at he
  exact ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr (fun u => congrFun he u)

/-- A trajectory of convex bodies for p > −(n+1), with the original
smooth strictly convex initial data. -/
theorem launch (hn : 0 < n) (hp : -((n:ℝ)+1) < p)
    (hψ : Newton.Smooth ψ) (hψ₀ : ∀ u : Sphere n, 0 < ψ u.val)
    (hJ : J.IsSmoothStrictlyConvex) (hi : (interior (J : Set (Ambient n))).Nonempty)
    (ha : Admissible p (restrictSphere ψ) J) (hc : point p (restrictSphere ψ) J = 0) :
    ∃ (D : Set ℝ) (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n),
      Lifetime D ∧ K 0 = J ∧ Trajectory p (restrictSphere ψ) D K S ∧ Outer K D := by
  have HH := point_spec hn hi hψ.cont hψ₀ ha
  rw [hc] at HH
  have hcenter := HH.2
  rw [gap_zero] at hcenter
  obtain ⟨Z,hZ,hz⟩ := initial_surface hJ HH.1
  have h₀ (u : Sphere n) : 0 < Embedding.support Z u := by
    rw [hz]
    exact (J.innerSupportFun_pos_iff HH.1).mpr (norm_ne_zero_iff.mp (by simp))
  have had : UnifiedFlow.Admissible p (restrictSphere ψ) (Embedding.support Z) := by
    rw [hz]
    rcases ha with ⟨he,hp'⟩ | he | ⟨hg,hK⟩
    · exact Or.inr ⟨hcenter,Or.inr ⟨fun u => congrFun he u,hp'⟩⟩
    · exact Or.inr ⟨hcenter,Or.inl he⟩
    · exact Or.inl ⟨hK,hg⟩
  obtain ⟨s,z,G⟩ := UnifiedFlow.start hn (by linarith : -(n:ℝ)-1 < p) hψ hψ₀ hZ h₀ had
  obtain ⟨D,X,ν,H,a,r,U,h⟩ := UnifiedFlow.start_motion G hψ hZ
  have hu (c : ℝ) : ∃ t ∈ D, ∃ u, c < Motion.support X t u := by
    obtain ⟨t,ht,hc⟩ := H.expansion c
    obtain ⟨u⟩ := directions_nonempty n
    exact ⟨t,ht,u,hc u⟩
  obtain ⟨K,S,hK,F,ho⟩ := of_motion G.started U h hu
  exact ⟨D,K,S,H.domain,initial_eq H.initial hz hK F.start,F,ho⟩

open GaussFlow.Critical (index one index_ne)

/-- The endpoint solution, centered at its Santaló point. -/
theorem launch_critical (hn : 0 < n) (hJ : J.IsSmoothStrictlyConvex)
    (hi : (interior (J : Set (Ambient n))).Nonempty)
    (hc : point (index n) (one n) J = 0) :
    ∃ (D : Set ℝ) (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n),
      Lifetime D ∧ K 0 = J ∧ Trajectory (index n) (one n) D K S ∧ Outer K D := by
  have HH := point_spec hn hi (Critical.one_cont n) (Critical.one_pos n)
    (Admissible.of_one (index_ne n) J)
  rw [hc] at HH
  have hcenter := HH.2
  rw [gap_zero] at hcenter
  obtain ⟨Z,hZ,hz⟩ := initial_surface hJ HH.1
  have h₀ (u : Sphere n) : 0 < Embedding.support Z u := by
    rw [hz]
    exact (J.innerSupportFun_pos_iff HH.1).mpr (norm_ne_zero_iff.mp (by simp))
  obtain ⟨D,X,ν,s,z,a,r,C,L,H,hX,G,U,P,h⟩ :=
    Critical.motion hn hZ h₀ (by rw [hz]; exact hcenter)
  have hu (c : ℝ) : ∃ t ∈ D, ∃ u, c < Motion.support X t u := by
    obtain ⟨t,ht,u,ht'⟩ := Critical.outer_unbounded P G U c
    exact ⟨t,ht,u,by rw [h t ht]; exact ht'⟩
  obtain ⟨K,S,hK,F,ho⟩ := of_motion G U h hu
  exact ⟨D,K,S,U.domain,initial_eq hX hz hK F.start,F,ho⟩

end Trajectory
end GaussFlow.Entropy
