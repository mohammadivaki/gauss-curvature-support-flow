module
public import GaussFlow.MonotoneExpansion
public import GaussFlow.CapTransport
public import ChristoffelMinkowski.FamilyEstimates

/-!
# Lemma 5.3 when p = 2

Here h^(2-p) = 1. Translating by the initial entropy point preserves
the flow. The centered calculation therefore applies even if the
initial point is nonzero.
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

namespace Trajectory

def translated (K : ℝ → ConvexBody (Ambient n)) (x : Ambient n) :=
  fun s => (-x) +ᵥ K s

theorem translate_profile (K : ℝ → ConvexBody (Ambient n)) (x : Ambient n) (s : ℝ) :
    supports (translated K x) s = Center.gap (K s) x :=
  (gap_eq (K s) x).symm

private theorem plus_const {E : Type*} [NormedAddCommGroup E] {y : ℝ → E}
    (hy : ContinuousOn y D) (x : E) : ContinuousOn (fun s => y s + x) D :=
  hy.add continuousOn_const

variable (F : Trajectory 2 (fun _ => 1) D K S)
include F

theorem translate_two {x : Ambient n} (hx : x ∈ interior (K 0 : Set (Ambient n))) :
    Trajectory 2 (fun _ => 1) D (translated K x) S := by
  refine ⟨F.dim,F.weight,F.pos,F.interval,F.start,F.time,?_,?_⟩
  · obtain ⟨y,hc,hd,he⟩ := F.path
    refine ⟨fun s => y s + Spherical.Space.L n (-x),plus_const (E := Spherical.Space n) hc _,
      hd.add (differentiableOn_const _),fun s hs => ?_⟩
    rw [translate_profile]
    funext u
    dsimp only
    rw [map_add,add_apply,Spherical.Space.restrict,he s hs]
    change supports K s u + ⟪-x,u.val⟫ = profile (K s) u - ⟪x,u.val⟫
    rw [inner_neg_left,sub_eq_add_neg]
    rfl
  · intro s hs
    obtain ⟨hS,hH⟩ := F.expands s hs
    refine ⟨?_,fun u => ⟨?_,?_⟩⟩
    · rw [translate_profile]
      intro u
      obtain ⟨r,hr,he⟩ := hS u
      exact ⟨r,hr.translate x,he⟩
    · rw [translate_profile]
      exact (gap_pos hx u).trans_le (sub_le_sub (F.increasing u F.start hs (F.time _ hs)) le_rfl)
    · have h := (hH u).2.sub_const ⟪x,u.val⟫
      simp only [translate_profile,Center.gap,RadiiFlow.speed,sub_self,Real.rpow_zero] at h ⊢
      exact h

theorem fixed_point_two (ht : t ∈ D) :
    point 2 (fun _ => 1) (K t) = point 2 (fun _ => 1) (K 0) := by
  have hp : (2:ℝ) ≠ 1 := by norm_num
  let x := point 2 (fun _ => 1) (K 0)
  have he := one_point F.dim hp (F.full F.start)
  have G := F.translate_two he.1
  have h0 : point 2 (fun _ => 1) (translated K x 0) = 0 := by
    rw [translated,point_vadd F.dim hp (F.full F.start)]
    exact neg_add_cancel _
  have h := G.lemma_5_1 (Admissible.of_one hp _) h0 ht
  rw [translated,point_vadd F.dim hp (F.full ht),neg_add_eq_zero] at h
  exact h.symm

theorem lemma_5_3_two :
    MonotoneOn (fun s => A 2 (fun _ => 1) (K s)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => A 2 (fun _ => 1) (K s)) t := by
  have hp : (2:ℝ) ≠ 1 := by norm_num
  let x := point 2 (fun _ => 1) (K 0)
  have he := one_point F.dim hp (F.full F.start)
  have G := F.translate_two he.1
  have h0 : point 2 (fun _ => 1) (translated K x 0) = 0 := by
    rw [translated,point_vadd F.dim hp (F.full F.start)]
    exact neg_add_cancel _
  have heq : EqOn (fun s => A 2 (fun _ => 1) (K s))
      (fun s => A 2 (fun _ => 1) (translated K x s)) D := by
    intro s hs
    simp only [translated,A,cap_vol_vadd,shifted_vadd F.dim hp (F.full hs)]
  obtain ⟨hm,hd⟩ := G.lemma_5_3_A (Admissible.of_one hp _) h0 (LogNormalization.one _ _)
  refine ⟨fun a ha b hb hab => (heq ha).trans_le ((hm ha hb hab).trans_eq (heq hb).symm),?_⟩
  intro t ht
  have hh : (fun s => A 2 (fun _ => 1) (K s)) =ᶠ[𝓝 t]
      (fun s => A 2 (fun _ => 1) (translated K x s)) :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ht) (fun _ hs => heq hs)
  rw [hh.deriv_eq]
  exact hd t ht

end Trajectory
end GaussFlow.Entropy
