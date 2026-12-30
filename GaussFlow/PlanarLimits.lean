module

public import GaussFlow.PlanarCurvature
public import UnifiedFlow.ImageDisk
public import UnifiedFlow.Higher

/-! # Theorems A1–A3 and 1.2 in the plane

For p ≠ 1 we first obtain the C¹ limit by the curvature image argument of
§8.1. Lemma 9.2 then gives smooth convergence on the same sequence. For
p = 1 the functional B is constant, and we use the monotonicity of A and
uniqueness in the even class as on p. 2157.

The sphere dimension in the library is one. The ambient dimension of the
paper is two. The endpoint p = −2 in A1 belongs to §8.2.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {p c : ℝ} {D : Set ℝ} {g : Profile 1} {Z L : Surface 1} {X : ℝ → Surface 1}

namespace Planar

/-- The family from §8.1 and the one satisfying the estimates in §9
coincide on the same maximal interval. -/
theorem estimates {X : ℝ → Surface 1} {ν : ℝ → Sphere 1 → Sphere 1}
    (G : Solution p g Z D X ν) (hp : -2 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    ∃ φ s z a r, restrictSphere φ = g ∧ Newton.Smooth φ ∧ Start one_pos p φ s Z z ∧
      Path one_pos p φ s Z D X ν z a r := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hp' : -(↑(1 : ℕ) : ℝ)-1 < p := by push_cast; linarith
  obtain ⟨s,z,F⟩ := start one_pos hp' hφ hφ₀ hZ h₀ had
  obtain ⟨E,Y,μ,H,a,r,U,h⟩ := start_motion F hφ hZ
  have he : E = D := Set.Subset.antisymm
    (G.maximal.unique H.domain H.initial H.flow).1
    (H.unique G.maximal.domain G.maximal.initial G.maximal.flow).1
  subst E
  obtain ⟨_,hxy,_⟩ := G.maximal.unique H.domain H.initial H.flow
  refine ⟨φ,s,z,a,r,rfl,hφ,F,G.maximal,regular F hφ hφ₀,U,fun t ht => ?_⟩
  unfold Motion.support
  rw [hxy ht]
  exact h t ht

/-- A limit of the whole family restricts to any cofinal sequence. -/
private theorem along (H : C1Limit p g D X L c) {t : ℕ → D}
    (mt : StrictMono t) (ht : Tendsto t atTop atTop) :
    Image.C1Subsequence p g D X t L c := by
  obtain ⟨B,K,hB,hK,hbk⟩ := H.bodies
  obtain ⟨R,Rlim,hR,hL,hr⟩ := H.radial
  exact ⟨mt,ht,H.smooth,H.normal,H.volume,H.equation,⟨B,K,hB,hK,hbk.comp ht⟩,
    ⟨R,Rlim,hR,hL,hr.1.seq_tendstoUniformlyOn t ht,hr.2.seq_tendstoUniformlyOn t ht⟩,
    H.converges.1.seq_tendstoUniformlyOn t ht,H.converges.2.seq_tendstoUniformlyOn t ht⟩

/-- §8.1, followed by the uniform estimates in §9. The coefficient c
and the limiting shape are determined before passing to higher derivatives. -/
theorem subsequence (hp : -2 < p) (hp1 : p ≠ 1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    ∃ D X ν t L c, Solution p g Z D X ν ∧
      Image.C1Subsequence p g D X t L c ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => Embedding.support (rescale (X (t i).val))) (Embedding.support L) ∧
      (UnifiedFlow.Symmetric (Embedding.support Z) → UnifiedFlow.Symmetric g →
        (∀ t ∈ D, UnifiedFlow.Symmetric (Motion.support X t)) ∧ UnifiedFlow.Symmetric (Embedding.support L)) := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hp' : -(↑(1 : ℕ) : ℝ)-1 < p := by push_cast; linarith
  obtain ⟨D,X,ν,t,L,c,G,H,hs⟩ := Image.section_8_1_c1 one_pos hp' hp1 hφ hφ₀ hZ h₀ had
  obtain ⟨ψ,s,z,a,r,_,_,_,F⟩ := estimates G hp hg hφ₀ hZ h₀ had
  exact ⟨D,X,ν,t,L,c,G,H,F.upgrade_along (q:=t) (L:=L) (w:=id) tendsto_id H.converges,hs⟩

end Planar

/-- Corollary 9.3 for the solution of any of the four planar problems.
The radius of curvature at u is R 0. -/
theorem corollary_9_3_solution {ν : ℝ → Sphere 1 → Sphere 1}
    (G : Solution p g Z D X ν) (hp : -2 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    ∃ C > (0:ℝ), ∀ t ∈ D, ∀ u R, PrincipalRadii (Motion.support X t) u R →
      Real.sqrt (V (Motion.support X t) / UnifiedFlow.ball 1) * (R 0)⁻¹ ≤ C := by
  obtain ⟨φ,s,z,a,r,rfl,hφ,F,P⟩ := Planar.estimates G hp hg hφ₀ hZ h₀ had
  obtain ⟨S,hS,C,hC,h⟩ := corollary_9_3 F hφ hφ₀ P.time
  refine ⟨C,hC,?_⟩
  intro t ht u R hr
  rw [P.repr t ht] at hr ⊢
  obtain ⟨Q,hQ,hσ⟩ := (hS t ht).1 u
  obtain ⟨σ,hσ'⟩ := hr.permutation hQ
  rw [hσ' 0,Subsingleton.elim (σ 0) 0,← Planar.single_radius Q,hσ]
  exact h _ ht u

/-- Theorem A1 for p > −2. The classification of Andrews for p < 1 and
the uniqueness theorem for p > 1 identify the limit in §8.1. -/
theorem theorem_A1 (hp : -2 < p) (hp1 : p ≠ 1)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere 1, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω 1) = 0) :
    ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 ∧ FullLimit D X 1 := by
  obtain ⟨D,X,ν,L,c,G,H,he⟩ := Image.theorem_A1_c1 hp hp1 hZ h₀ hm
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  have hg : ChristoffelMinkowski.Paper.Smooth (fun _ : Sphere 1 => (1:ℝ)) :=
    fun _ => ⟨fun _ => 1,contDiffAt_const,Eventually.of_forall fun _ => rfl⟩
  obtain ⟨φ,s,z,a,r,_,_,_,F⟩ := Planar.estimates G hp hg (fun _ => one_pos) hZ h₀
    (Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp1⟩⟩)
  refine ⟨D,X,ν,L,c,G,H,he,?_⟩
  rw [← he]
  obtain ⟨w,_,hw,_⟩ := F.sequence strictMono_id
  exact F.upgrade_along (q:=id) (L:=L) hw H.converges

/-- Theorem A2. The proof in §§8.1 and 9 gives a sequence when p < 1.
For p > 1 uniqueness gives convergence of the whole family. -/
theorem theorem_A2 (hp : -2 < p) (hp1 : p ≠ 1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : UnifiedFlow.Symmetric g)
    (hZ : InitialHypersurface Z) (hs : UnifiedFlow.Symmetric (Embedding.support Z)) :
    ∃ D X ν t L c, Solution p g Z D X ν ∧
      (∀ s ∈ D, UnifiedFlow.Symmetric (Motion.support X s)) ∧ UnifiedFlow.Symmetric (Embedding.support L) ∧
      Image.C1Subsequence p g D X t L c ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => Embedding.support (rescale (X (t i).val))) (Embedding.support L) ∧
      (1 < p → C1Limit p g D X L c ∧ FullLimit D X (Embedding.support L)) := by
  have h₀ := support_positive_of_even hZ hs
  have had : Admissible p g (Embedding.support Z) := Or.inl ⟨hs,he⟩
  rcases hp1.lt_or_gt with hp' | hp'
  · obtain ⟨D,X,ν,t,L,c,G,H,ht,h⟩ := Planar.subsequence hp hp1 hg hφ₀ hZ h₀ had
    exact ⟨D,X,ν,t,L,c,G,(h hs he).1,(h hs he).2,H,ht,fun h => (hp'.asymm h).elim⟩
  obtain ⟨D,X,ν,L,c,G,hX,H,hL⟩ := Image.theorem_1_c1 one_pos hp' hg hφ₀ he hZ h₀ hs
  obtain ⟨φ,s,z,a,r,_,_,_,F⟩ := Planar.estimates G hp hg hφ₀ hZ h₀ had
  obtain ⟨t,mt,ht,_⟩ := F.sequence strictMono_id
  have hfull : FullLimit D X (Embedding.support L) :=
    F.upgrade_along (q:=id) (L:=L) ht H.converges
  refine ⟨D,X,ν,t,L,c,G,hX,hL,Planar.along H mt ht,?_,fun _ => ⟨H,hfull⟩⟩
  exact ⟨fun m => (hfull.1 m).seq_tendstoUniformlyOn t ht,
    fun m => (hfull.2 m).seq_tendstoUniformlyOn t ht⟩

/-- Theorem A3, with the subsequential convergence proved in the paper.
The weighted center is prescribed in place of symmetry. -/
theorem theorem_A3 (hp : -2 < p) (hp' : p ≤ -1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere 1, (1 / (g u * Embedding.support Z u ^ (1-p))) • u.val ∂dω 1) = 0) :
    ∃ D X ν t L c, Solution p g Z D X ν ∧ Image.C1Subsequence p g D X t L c ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => Embedding.support (rescale (X (t i).val))) (Embedding.support L) := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hc := (centered_iff hφ.cont hφ₀ (Embedding.support Z).continuous h₀ (p := p)).mpr hm
  obtain ⟨D,X,ν,t,L,c,G,H,ht,_⟩ := Planar.subsequence hp (by linarith) hg hφ₀ hZ h₀
    (Or.inr ⟨hc,Or.inl (by simpa using hp')⟩)
  exact ⟨D,X,ν,t,L,c,G,H,ht⟩

/-- Theorem 1.2. The entropy A gives a smooth stationary limit.
Uniqueness for the even Minkowski problem removes the subsequence. -/
theorem theorem_1_2
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : UnifiedFlow.Symmetric g)
    (hZ : InitialHypersurface Z) (hs : UnifiedFlow.Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution 1 g Z D X ν ∧
      (∀ t ∈ D, UnifiedFlow.Symmetric (Motion.support X t)) ∧
      Limit 1 g D X L c ∧ UnifiedFlow.Symmetric (Embedding.support L) ∧
      FullLimit D X (Embedding.support L) := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have h₀ := support_positive_of_even hZ hs
  obtain ⟨s,z,F⟩ := start one_pos (p:=1) (by norm_num) hφ hφ₀ hZ h₀ (Or.inl ⟨hs,he⟩)
  obtain ⟨D,X,ν,H,a,r,U,h⟩ := start_motion F hφ hZ
  have P : Path one_pos 1 φ s Z D X ν z a r := ⟨H,Planar.regular F hφ hφ₀,U,h⟩
  have hy : ∀ t, 0 ≤ t → UnifiedFlow.Symmetric (supp z t) :=
    parity one_pos le_rfl hφ hφ₀ (convex_Ici _) le_rfl (Trajectory.global F.started.flow)
      he (by rwa [F.support]) F.initial
  obtain ⟨L,c,hL,hE,hf⟩ := P.limit_surface
  exact ⟨D,X,ν,L,c,P.result hφ,P.symmetric hy,hL,hE hy,
    hf (one_even P.solution.evolution P.solution.estimates.some le_rfl hy)⟩

end GaussFlow
