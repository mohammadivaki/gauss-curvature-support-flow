module

public import RadiiFlow.MaximalMotion

/-! # Equations (1.1) and (1.2)

The support of a solution in the initial labels solves the scalar equation.
Comparison on closed time intervals gives uniqueness of the support. The
expansion of the solution excludes a longer lifetime for (1.2).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion

namespace GaussFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {p t : ℝ} {D : Set ℝ} {g : Profile n} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}

/-- An origin-symmetric strictly convex initial hypersurface encloses the origin. -/
theorem support_positive_of_even (hZ : InitialHypersurface Z)
    (hs : ∀ u, Embedding.support Z (-u) = Embedding.support Z u) :
    ∀ u, 0 < Embedding.support Z u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨K,hK,_,⟨x,hx⟩,hr⟩ := hZ.boundary
  have hh (u : Sphere n) : ⟪x,u.val⟫ < Embedding.support Z u := by
    obtain ⟨⟨y,hy⟩,hm⟩ := Embedding.support_max Z u
    have hc : Embedding.Contact Z u y :=
      fun z => (hm (mem_range_self z)).trans_eq hy.symm
    obtain ⟨p,hp,he⟩ := InitialHypersurface.height_below_max hx u
    exact (he.trans_le (InitialHypersurface.maximum_on_body hK hr hc p hp)).trans_eq hy
  intro u
  have h := hh (-u)
  rw [coe_neg_sphere,inner_neg_right,hs u] at h
  linarith only [h,hh u]

private theorem closed_slab {H R : ℝ → Profile n} (F : ExpandsOn n p g D H R)
    (ht : Icc 0 t ⊆ D) : ExpandsOn n p g (Icc 0 t) H R := by
  intro s hs
  obtain ⟨hd,h⟩ := F s (ht hs)
  exact ⟨hd,fun u => ⟨(h u).1,(h u).2.mono ht⟩⟩

/-- The unique maximal solution of (1.2), in arbitrary dimension. -/
theorem support_equation_unique (G : MaximalMotion n p g Z D X ν)
    (hg : Continuous g) (hφ : ∀ u, 0 < g u) :
    Motion.support X 0 = Embedding.support Z ∧
    ∃ S, ExpandsOn n p g D (Motion.support X) S ∧
      ContinuousOn (Motion.support X).uncurry (D ×ˢ univ) ∧
      ContinuousOn S.uncurry (D ×ˢ univ) ∧
      ∀ {J : Set ℝ} {H R : ℝ → Profile n}, Lifetime J →
        ExpandsOn n p g J H R → ContinuousOn H.uncurry (J ×ˢ univ) →
        ContinuousOn R.uncurry (J ×ˢ univ) → H 0 = Embedding.support Z →
        J ⊆ D ∧ EqOn (Motion.support X) H J ∧ EqOn S R J := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hx : Motion.support X 0 = Embedding.support Z := by
    unfold Motion.support
    rw [G.initial]
  obtain ⟨S,hS,hX,hc⟩ := G.flow.support_flow G.domain.window le_rfl
  refine ⟨hx,S,hS,hX,hc,?_⟩
  intro J H R hJ F hH hR h₀
  have he (t : ℝ) (ht : t ∈ D) (hj : t ∈ J) : Motion.support X t = H t ∧ S t = R t := by
    have hu := (G.domain.slab ht).2
    have hv := (hJ.slab hj).2
    have he := (closed_slab hS hu).unique le_rfl hφ hg (closed_slab F hv)
      (hX.mono (prod_mono_left hu)) (hH.mono (prod_mono_left hv))
      (hc.mono (prod_mono_left hu)) (hR.mono (prod_mono_left hv)) (hx.trans h₀.symm)
    have ht' := right_mem_Icc.mpr (G.domain.slab ht).1
    exact ⟨he.1 ht',he.2 ht'⟩
  have hi : J ⊆ D := by
    intro t ht
    by_contra ht'
    have hinc : D ⊆ Icc 0 t := by
      intro r hr
      have hh := G.domain.slab hr
      exact ⟨hh.1,le_of_not_ge (fun htr => ht' (hh.2 ⟨(hJ.slab ht).1,htr⟩))⟩
    have hcont := hH.mono (prod_mono (hJ.slab ht).2 (Subset.rfl : (univ : Set (Sphere n)) ⊆ univ))
    obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont
    obtain ⟨r,hr,h⟩ := G.expansion A
    obtain ⟨u⟩ := directions_nonempty n
    have hgt := h u
    rw [(he r hr ((hJ.slab ht).2 (hinc hr))).1] at hgt
    exact hgt.not_ge ((Real.le_norm_self _).trans (hA (r,u) ⟨hinc hr,mem_univ _⟩))
  exact ⟨hi,fun t ht => (he t (hi ht) ht).1,fun t ht => (he t (hi ht) ht).2⟩

end GaussFlow
