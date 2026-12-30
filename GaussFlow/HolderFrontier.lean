module

public import GaussFlow.HolderPatch

/-! # The outer unit normal on the boundary of a convex body -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace
open Set Metric TauCeti InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d : ℕ} {L : ConvexBody (E (d + 2))}

/-- The hyperplane through `z` with outer unit normal `v` supports `L` at `z`. -/
def IsOuter (L : ConvexBody (E (d + 2))) (z : E (d + 2)) (v : Sphere (d + 2)) : Prop :=
  z ∈ L ∧ ⟪z, v.val⟫ = L.innerSupportFun v.val

theorem IsOuter.mem_frontier {z : E (d + 2)} {v : Sphere (d + 2)} (h : IsOuter L z v) :
    z ∈ frontier (L : Set (E (d + 2))) := by
  refine ⟨subset_closure h.1, fun hint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hm : z + (r / 2) • v.val ∈ L := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), hv, mul_one]
    exact half_lt_self hr
  have hle := ConvexBody.inner_le_innerSupportFun v.val hm
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, h.2,
    one_pow, mul_one] at hle
  exact (not_le_of_gt (lt_add_of_pos_right _ (half_pos hr))) hle

/-- A supporting hyperplane at each boundary point is obtained by separation. -/
theorem exists_outer (hi : (interior (L : Set (E (d + 2)))).Nonempty)
    {z : E (d + 2)} (hz : z ∈ frontier (L : Set (E (d + 2)))) :
    ∃ v : Sphere (d + 2), IsOuter L z v := by
  have hzL : z ∈ L := L.isCompact.isClosed.frontier_subset hz
  obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point L.convex hz.2 hi
  let y := (toDual ℝ (E (d + 2))).symm f
  have hy : y ≠ 0 := by simpa [y] using hf
  let v : Sphere (d + 2) := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖y‖⁻¹),
      inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne'])⟩
  refine ⟨v, hzL, le_antisymm (ConvexBody.inner_le_innerSupportFun _ hzL)
    (ConvexBody.innerSupportFun_le_iff.mpr fun w hw => ?_)⟩
  change ⟪w, ‖y‖⁻¹ • y⟫ ≤ ⟪z, ‖y‖⁻¹ • y⟫
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm y w, real_inner_comm y z]
  exact mul_le_mul_of_nonneg_left (by simpa only [y, toDual_symm_apply] using hle w hw)
    (by positivity)

/-- If each supporting hyperplane touches in a single point and each boundary
point has a unique outer normal, the Gauss map is a homeomorphism. -/
theorem gauss_homeomorph (hi : (interior (L : Set (E (d + 2)))).Nonempty)
    (huniq : ∀ {z w : E (d + 2)} {v : Sphere (d + 2)}, IsOuter L z v → IsOuter L w v → z = w)
    (hn : ∀ {z : E (d + 2)} {v w : Sphere (d + 2)}, IsOuter L z v → IsOuter L z w → v = w) :
    ∃ ν : (↥(frontier (L : Set (E (d + 2))))) ≃ₜ Sphere (d + 2),
      ∀ z, IsOuter L z.val (ν z) := by
  let B := ↥(frontier (L : Set (E (d + 2))))
  have hmem (z : B) : z.val ∈ L := L.isCompact.isClosed.frontier_subset z.property
  choose ν hν using fun z : B => exists_outer hi z.property
  have hbij : Function.Bijective ν := by
    refine ⟨fun z w hzw => Subtype.ext (huniq (hν z) (hzw.symm ▸ hν w)), fun v => ?_⟩
    obtain ⟨z, hz, heq⟩ := L.exists_mem_inner_eq_innerSupportFun v.val
    have ho : IsOuter L z v := ⟨hz, heq⟩
    exact ⟨⟨z, ho.mem_frontier⟩, hn (hν _) ho⟩
  have hcont : Continuous ν := by
    apply continuous_of_isClosed_graph
    have heq : Function.graph ν =
        {p : B × Sphere (d + 2) | ⟪p.1.val, p.2.val⟫ = L.innerSupportFun p.2.val} := by
      ext ⟨z, v⟩
      rw [Function.mem_graph]
      exact ⟨fun h => h ▸ (hν z).2, fun h => hn (hν z) ⟨hmem z, h⟩⟩
    rw [heq]
    have hs : Continuous L.innerSupportFun := by
      rw [← show supportFn L = L.innerSupportFun from funext (supportFn_eq_innerSupportFun L)]
      exact continuous_supportFn L
    exact isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))
      (hs.comp (continuous_subtypeVal.comp continuous_snd))
  let : CompactSpace B := isCompact_iff_compactSpace.mp
    (L.isCompact.of_isClosed_subset isClosed_frontier L.isCompact.isClosed.frontier_subset)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ν hbij) hcont, hν⟩

end GaussFlow.Holder
