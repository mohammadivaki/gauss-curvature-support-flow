import GaussFlow.AndrewsLimitCluster
import GaussFlow.PlanarLimits

/-! # The whole planar flow for p < 1

The curvature image determines a stationary limit along a sequence as
in §8.1. The estimates of §9 and the local gradient inequality give
convergence of the whole orbit to that same solution.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow.Andrews

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

open RadiiFlow.Motion

variable {p c : ℝ} {D : Set ℝ} {g : Profile 1} {Z L : Surface 1} {X : ℝ → Surface 1}

/-- The gradient inequality needed for the given initial surface and weight. -/
def Inequality (p : ℝ) (g : Profile 1) (Z : Surface 1) : Prop :=
  ∀ {φ s : Ambient 1 → ℝ} {z : ℝ → Spherical.Space 1},
    restrictSphere φ = g → Newton.Smooth φ → (∀ u : Sphere 1, 0 < φ u.val) →
    Start one_pos p φ s Z z → Local p (restrictSphere φ) z

theorem upgrade {ν : ℝ → Sphere 1 → Sphere 1}
    (G : Solution p g Z D X ν) (hp : -2 < p) (hp' : p < 1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z))
    {t : ℕ → D} (H : Image.C1Subsequence p g D X t L c) (hls : Inequality p g Z) :
    C1Limit p g D X L c ∧ FullLimit D X (Embedding.support L) := by
  obtain ⟨φ,s,z,a,r,rfl,hφ,F,P⟩ := Planar.estimates G hp hg hφ₀ hZ h₀ had
  obtain ⟨l,R,_,hh⟩ := F.bounds
  obtain ⟨x,hx,hlim⟩ := convergence F.started.evolution P.solution.estimates.some hp'
    (fun s hs u => (hh s hs u).2) (hls rfl hφ hφ₀ F)
  have hc := P.limit (t:=id) hx (hlim.comp P.end_time)
  have he : normalized (Spherical.Space.S 1 x) = Embedding.support L := by
    ext u
    have hu := ((Hausdorff.uniform_of_smooth hc.1).tendsto_at u.prop).comp H.time
    have hv := H.converges.1.tendsto_at u.prop
    simpa only [extend_dir] using tendsto_nhds_unique hu hv
  rw [he] at hc
  obtain ⟨Q,K,hQ,hK,_⟩ := H.bodies
  have ht := (Hausdorff.geometric_limit (Y:=fun t : D => rescale (X t.val))
    (fun t => (hQ t).enclosed) hK.enclosed hc).1
  exact ⟨⟨H.smooth,H.normal,H.volume,H.equation,⟨Q,K,hQ,hK,ht⟩,
    WeakRescale.radial_convergence one_pos hQ hK ht,Hausdorff.c1_of_smooth hc.1⟩,hc⟩

theorem theorem_A2 (hp : -2 < p) (hp1 : p ≠ 1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : UnifiedFlow.Symmetric g)
    (hZ : InitialHypersurface Z) (hs : UnifiedFlow.Symmetric (Embedding.support Z))
    (hls : p < 1 → Inequality p g Z) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      (∀ s ∈ D, UnifiedFlow.Symmetric (Motion.support X s)) ∧
      UnifiedFlow.Symmetric (Embedding.support L) ∧ C1Limit p g D X L c ∧
      FullLimit D X (Embedding.support L) := by
  obtain ⟨D,X,ν,_,L,c,G,hX,hL,H,_,hfull⟩ := GaussFlow.theorem_A2 hp hp1 hg hφ₀ he hZ hs
  refine ⟨D,X,ν,L,c,G,hX,hL,?_⟩
  rcases hp1.lt_or_gt with hp' | hp'
  · exact upgrade G hp hp' hg hφ₀ hZ (support_positive_of_even hZ hs)
      (Or.inl ⟨hs,he⟩) H (hls hp')
  exact hfull hp'

theorem theorem_A3 (hp : -2 < p) (hp' : p ≤ -1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere 1, (1 / (g u * Embedding.support Z u ^ (1-p))) • u.val ∂dω 1) = 0)
    (hls : Inequality p g Z) :
    ∃ D X ν L c, Solution p g Z D X ν ∧ C1Limit p g D X L c ∧
      FullLimit D X (Embedding.support L) := by
  obtain ⟨D,X,ν,_,L,c,G,H,_⟩ := GaussFlow.theorem_A3 hp hp' hg hφ₀ hZ h₀ hm
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hc := (centered_iff hφ.cont hφ₀ (Embedding.support Z).continuous h₀ (p:=p)).mpr hm
  exact ⟨D,X,ν,L,c,G,upgrade G hp (by linarith) hg hφ₀ hZ h₀
    (Or.inr ⟨hc,Or.inl (by simpa using hp')⟩) H hls⟩

end GaussFlow.Andrews
