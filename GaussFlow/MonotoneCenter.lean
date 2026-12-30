module
public import GaussFlow.EntropyPassage
public import RadiiFlow.Path
public import RadiiFlow.Comparison
public import RadiiFlow.ReflectionGeometry
public import UnifiedFlow.WeakRescaleBody

/-!
# Lemma 5.1

Time is the original time in (1.2). The curvature function S is the
reciprocal of the Gauss curvature. Smoothness is used to differentiate
the support function in the norm controlling two spatial derivatives.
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

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}


def supports (K : ℝ → ConvexBody (Ambient n)) : ℝ → Profile n :=
  fun t => profile (K t)

structure Trajectory (p : ℝ) (φ : Profile n) (D : Set ℝ)
    (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n) : Prop where
  dim : 0 < n
  weight : Continuous φ
  pos : ∀ u, 0 < φ u
  interval : Convex ℝ D
  start : 0 ∈ D
  time : ∀ t ∈ D, 0 ≤ t
  path : SmoothPath D (supports K)
  expands : ExpandsOn n p φ D (supports K) S

namespace Trajectory

open ChristoffelMinkowski.Introduction

theorem of_support (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hD : Convex ℝ D) (h0 : 0 ∈ D) (ht : ∀ t ∈ D, 0 ≤ t)
    (hy : SmoothPath D H) (hf : ExpandsOn n p φ D H S) :
    ∃ K : ℝ → ConvexBody (Ambient n), EqOn (supports K) H D ∧ Trajectory p φ D K S := by
  obtain ⟨z,hc,hd,he⟩ := hy
  have hex (t : ℝ) (h : t ∈ D) : ∃ J : ConvexBody (Ambient n), profile J = H t := by
    obtain ⟨A,hA,hH,_⟩ := support_of_profile ⟨z t,he t h⟩
      (fun u => ((hf t h).2 u).1) (hf t h).1
    exact ⟨supportBody A,funext fun u => (supportBody_sphere A hA u).trans (congrFun hH u)⟩
  choose! K hK using hex
  have hk : EqOn (supports K) H D := fun _ h => hK _ h
  refine ⟨K,hk,hn,hφ,hφ₀,hD,h0,ht,⟨z,hc,hd,fun s hs => (he _ hs).trans (hk hs).symm⟩,?_⟩
  intro t h
  obtain ⟨hS,hH⟩ := hf t h
  refine ⟨by rwa [hk h],fun u => ⟨by rw [hk h]; exact (hH u).1,?_⟩⟩
  rw [hk h]
  exact (hH u).2.congr (fun s hs => congrFun (hk hs) u) (congrFun (hk h) u)

theorem of_local (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hT : 0 < T) (hy : Local.SmoothOn T H) (hf : ExpandsOn n p φ (Ico 0 T) H S) :
    ∃ K : ℝ → ConvexBody (Ambient n), EqOn (supports K) H (Ico 0 T) ∧
      Trajectory p φ (Ico 0 T) K S :=
  of_support hn hφ hφ₀ (convex_Ico _ _) ⟨le_rfl,hT⟩ (fun _ h => h.1)
    (Local.SmoothOn.path hT hy) hf

variable (F : Trajectory p φ D K S)
include F

theorem flow : FlowOn D φ p (supports K) S (fun _ => 0) :=
  flow_of_expanding F.dim le_rfl F.weight F.pos F.path F.expands

theorem inside (ht : t ∈ D) : (0 : Ambient n) ∈ interior (K t : Set (Ambient n)) :=
  interior_of_gap (by rw [gap_zero]; exact F.flow.posh t ht)

theorem full (ht : t ∈ D) : (interior (K t : Set (Ambient n))).Nonempty := ⟨0,F.inside ht⟩

theorem volume_pos (ht : t ∈ D) : 0 < vol (K t) := UnifiedFlow.Image.vol_pos (F.full ht)

theorem continuous : ContinuousOn K D := by
  obtain ⟨z,hc,_,he⟩ := F.path
  have hi : Isometry (WeakRescale.sh (n := n)) :=
    Isometry.of_dist_eq WeakRescale.metric
  rw [hi.isEmbedding.continuousOn_iff]
  refine ((Spherical.Space.S n).continuous.comp_continuousOn hc).congr fun s hs => ?_
  exact ContinuousMap.ext fun u => (congrFun (he s hs) u).symm

theorem even (hφ : ∀ u, φ (-u) = φ u)
    (h0 : ∀ u, profile (K 0) (-u) = profile (K 0) u) (ht : t ∈ D) :
    ∀ u, profile (K t) (-u) = profile (K t) u := by
  let G (s : ℝ) (u : Sphere n) := supports K s (-u)
  let Z (s : ℝ) (u : Sphere n) := S s (-u)
  have hD : Icc 0 t ⊆ D := F.interval.ordConnected.out F.start ht
  have hf : ExpandsOn n p φ (Icc 0 t) (supports K) S := by
    intro s hs
    obtain ⟨hd,h⟩ := F.expands s (hD hs)
    exact ⟨hd,fun u => ⟨(h u).1,(h u).2.mono hD⟩⟩
  have hg : ExpandsOn n p φ (Icc 0 t) G Z := by
    intro s hs
    obtain ⟨hd,h⟩ := hf s hs
    refine ⟨fun u => ?_,fun u => ⟨(h (-u)).1,?_⟩⟩
    · obtain ⟨r,hr,hr'⟩ := hd (-u)
      exact ⟨r,Reflection.principal_isometry (LinearIsometryEquiv.neg ℝ)
        (u := u) (h := supports K s) hr,hr'⟩
    · rw [← hφ u]
      exact (h (-u)).2
  have ch := F.flow.conth.mono (prod_mono_left hD)
  have cs := F.flow.contσ.mono (prod_mono_left hD)
  have h := hf.unique le_rfl F.pos F.weight hg ch
    (ch.comp (f := fun q : ℝ × Sphere n => (q.1,-q.2))
      (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun _ hw => ⟨hw.1,mem_univ _⟩))
    cs (cs.comp (f := fun q : ℝ × Sphere n => (q.1,-q.2))
      (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun _ hw => ⟨hw.1,mem_univ _⟩))
    (funext fun u => (h0 u).symm)
  exact fun u => (congrFun (h.1 (right_mem_Icc.mpr (F.time _ ht))) u).symm

theorem admissible (ha : Admissible p φ (K 0)) (ht : t ∈ D) : Admissible p φ (K t) := by
  rcases ha with h|h|⟨he,h0⟩
  · exact Or.inl h
  · exact Admissible.of_weighted h _ _
  · exact Admissible.of_even _ he (F.even he h0 ht)

theorem centered (hc : Centered p φ (profile (K 0))) (ht : t ∈ D) :
    Centered p φ (profile (K t)) :=
  centered_preserved F.dim F.interval F.start F.path (fun s hs => (F.expands s hs).1)
    F.flow hc ht (F.time _ ht)

/-- Lemma 5.1 for both the ordinary and weighted entropy points. -/
theorem lemma_5_1 (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) (ht : t ∈ D) :
    point p φ (K t) = 0 := by
  have h := (point_spec F.dim (F.full F.start) F.weight F.pos ha).2
  rw [hc,gap_zero] at h
  exact point_zero F.dim F.weight F.pos (F.inside ht) (F.centered h ht)

theorem shifted_eq (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) (ht : t ∈ D) :
    shifted p φ (K t) = profile (K t) := by
  rw [shifted,F.lemma_5_1 ha hc ht,gap_zero]

theorem even_center (hφ : ∀ u, φ (-u) = φ u)
    (h0 : ∀ u, profile (K 0) (-u) = profile (K 0) u) : point p φ (K 0) = 0 :=
  point_even _ (F.full F.start) F.weight F.pos hφ h0

theorem maps (ha : Admissible p φ (K 0)) : MapsTo K D (bodies p φ) :=
  fun _ h => ⟨F.full h,F.admissible ha h⟩

theorem image_cont (ha : Admissible p φ (K 0)) :
    ContinuousOn (fun s => image p φ (K s)) D :=
  (image_continuous p F.dim F.weight F.pos).comp F.continuous (F.maps ha)

end Trajectory
end GaussFlow.Entropy
