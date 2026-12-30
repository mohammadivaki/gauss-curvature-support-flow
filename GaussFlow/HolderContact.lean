module

public import GaussFlow.HolderFrontier

/-! # Supporting hyperplanes and the inverse Gauss map -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace NNReal ContDiff Gradient Topology
open Set Metric TauCeti InnerProductSpace CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d k : ℕ} {α : ℝ≥0} {L : ConvexBody (E (d + 2))}

local notation "Ed" => E (d + 1)
local notation "Qd" => (E (d + 2) ≃ₗᵢ[ℝ] E (d + 2))

/-- The outer unit normal with slope coordinate `y`. -/
def normalDir (Q : Qd) (y : Ed) : Sphere (d + 2) :=
  sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)

/-- The graph of a height function in the orthogonal coordinates given by `Q`. -/
def graphPoint (Q : Qd) (b : Ed → ℝ) (x : Ed) : E (d + 2) :=
  Q (gnomonicEmbed (d + 1) x + b x • northPoleVec (d + 1))

theorem normalDir_open (Q : Qd) : Topology.IsOpenEmbedding (normalDir Q) :=
  (sphereHomeomorphOfLinearIsometryEquiv Q).isOpenEmbedding.comp
    (isOpenEmbedding_gnomonicSphere (d + 1))

theorem normalDir_cover (v : Sphere (d + 2)) :
    ∃ Q : Qd, normalDir Q 0 = v := by
  obtain ⟨Q, hQ⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp v.2)
  refine ⟨Q, Subtype.ext ?_⟩
  change Q (gnomonicSphere (0 : Ed)).val = v.val
  rw [show (gnomonicSphere (0 : Ed)).val = northPoleVec (d+1) by
    simp [gnomonicSphere, gnomonicLift, northPoleVec], hQ]

private theorem grad_touch {m : ℕ} {f : E m → ℝ} {a x : E m} {c : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hle : ∀ t, ⟪a, t⟫ + c ≤ f t) (he : ⟪a, x⟫ + c = f x) :
    ∇ f x = a := by
  let l := toDual ℝ (E m) a
  have hmin : IsLocalMin (fun t => f t - (l t + c)) x := by
    filter_upwards with t
    change f x - (⟪a, x⟫ + c) ≤ f t - (⟪a, t⟫ + c)
    rw [he, sub_self]
    exact sub_nonneg.mpr (hle t)
  have heq := hmin.hasFDerivAt_eq_zero
    (hf.hasFDerivAt.sub (l.hasFDerivAt.add_const c))
  have hl : HasFDerivAt f l x := (sub_eq_zero.mp heq) ▸ hf.hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr hl).gradient

theorem IsOuter.grad {z : E (d+2)} {v : Sphere (d+2)}
    (hz : IsOuter L z v) (hc : L.IsC2Plus) : ∇ L.innerSupportFun v.val = z := by
  have hv : v.val ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.2]; exact one_pos)
  apply grad_touch (c := 0)
    (((ConvexBody.isC2Plus_iff.mp hc).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hv)).differentiableAt
      (by norm_num))
  · simpa only [add_zero] using fun t => ConvexBody.inner_le_innerSupportFun t hz.1
  · rw [add_zero, hz.2]

theorem normal_homeomorph (hi : HasOriginInInterior L) (hc : L.IsC2Plus) :
    ∃ ν : (↥(frontier (L : Set (E (d+2))))) ≃ₜ Sphere (d+2),
      ∀ z v, IsOuter L z.val v ↔ ν z = v := by
  have hpos : ∀ u : E (d+2), ‖u‖ = 1 → 0 < L.innerSupportFun u := by
    intro u hu
    rw [← supportFn_eq_innerSupportFun]
    exact supportOnSphere_pos_of_hasOriginInInterior hi ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hh : ∀ {z : E (d+2)} {v w : Sphere (d+2)}, IsOuter L z v → IsOuter L z w → v = w :=
    fun {_ v w} hv hw => Subtype.ext (hc.gradient_injOn_sphere hpos
      (mem_sphere_zero_iff_norm.mp v.2) (mem_sphere_zero_iff_norm.mp w.2)
      ((hv.grad hc).trans (hw.grad hc).symm))
  obtain ⟨ν,hν⟩ := gauss_homeomorph (L := L) ⟨0, hi⟩
    (fun hz hw => (hz.grad hc).symm.trans (hw.grad hc)) hh
  exact ⟨ν, fun z v => ⟨fun h => hh (hν z) h, fun h => h ▸ hν z⟩⟩

private theorem inner_chart (Q : Qd) (z : E (d+2)) (y : Ed) :
    ⟪z, Q (gnomonicLift y)⟫ =
      ⟪gnomonicProj (d+1) (Q.symm z), y⟫ + Q.symm z (Fin.last (d+1)) := by
  rw [← Q.symm.inner_map_map, Q.symm_apply_apply, gnomonicLift, inner_add_right,
    inner_gnomonicEmbed_right, northPoleVec, EuclideanSpace.inner_single_right]
  simp

/-- At a point with normal `Q(y,1)/‖(y,1)‖`, the support plane has height
`u(y) - ⟪x,y⟫` over the horizontal coordinate `x`. -/
theorem IsOuter.height {z : E (d+2)} {Q : Qd} {y : Ed}
    (hz : IsOuter L z (normalDir Q y)) :
    ⟪gnomonicProj (d+1) (Q.symm z), y⟫ + Q.symm z (Fin.last (d+1)) =
      gnomonicSupportFn L Q y := by
  have heq := hz.2
  change ⟪z, Q (‖gnomonicLift y‖⁻¹ • gnomonicLift y)⟫ =
    L.innerSupportFun (Q (‖gnomonicLift y‖⁻¹ • gnomonicLift y)) at heq
  rw [map_smul, real_inner_smul_right,
    L.innerSupportFun_smul_of_nonneg _ (by positivity), inner_chart] at heq
  rw [gnomonicSupportFn, supportFn_eq_innerSupportFun]
  exact mul_left_cancel₀ (inv_ne_zero (norm_gnomonicLift_pos y).ne') heq

theorem IsOuter.projection {z : E (d+2)} {Q : Qd} {y : Ed}
    (hz : IsOuter L z (normalDir Q y))
    (hu : DifferentiableAt ℝ (gnomonicSupportFn L Q) y) :
    ∇ (gnomonicSupportFn L Q) y = gnomonicProj (d+1) (Q.symm z) := by
  refine grad_touch hu (fun t => ?_) hz.height
  rw [← inner_chart, gnomonicSupportFn, supportFn_eq_innerSupportFun]
  exact ConvexBody.inner_le_innerSupportFun _ hz.1

theorem graphPoint_iff {Q : Qd} {b : Ed → ℝ} {x : Ed} {z : E (d+2)} :
    z = graphPoint Q b x ↔
      gnomonicProj (d+1) (Q.symm z) = x ∧ Q.symm z (Fin.last (d+1)) = b x := by
  constructor
  · rintro rfl
    simp only [graphPoint, Q.symm_apply_apply]
    constructor
    · ext i
      simp [gnomonicProj, Fin.init]
    · simp
  · rintro ⟨hx,hz⟩
    apply Q.symm.injective
    rw [graphPoint, Q.symm_apply_apply]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hz]
    · rw [← hx]
      simp [gnomonicProj, Fin.init]

/-- A supporting hyperplane at a differentiable point of a graph has slope
equal to the derivative of the height. -/
theorem IsOuter.slope {Q : Qd} {x y : Ed} {b : Ed → ℝ} {U : Set Ed}
    (ho : IsOuter L (graphPoint Q b x) (normalDir Q y))
    (hU : IsOpen U) (hx : x ∈ U) (hb : DifferentiableAt ℝ b x)
    (hmem : ∀ t ∈ U, graphPoint Q b t ∈ L) :
    ∇ b x = -y := by
  let l := toDual ℝ Ed y
  have he (t : Ed) : ⟪graphPoint Q b t, Q (gnomonicLift y)⟫ = l t + b t := by
    obtain ⟨hp, ht⟩ := graphPoint_iff.mp (rfl : graphPoint Q b t = graphPoint Q b t)
    rw [inner_chart, hp, ht, real_inner_comm]
    rfl
  have heq : l x + b x = L.innerSupportFun (Q (gnomonicLift y)) := by
    rw [← he, inner_chart, ho.height, gnomonicSupportFn, supportFn_eq_innerSupportFun]
  have hmax : IsLocalMax (fun t => l t + b t) x := by
    filter_upwards [hU.mem_nhds hx] with t ht
    change l t + b t ≤ l x + b x
    rw [heq, ← he]
    exact ConvexBody.inner_le_innerSupportFun _ (hmem t ht)
  have heq' := hmax.hasFDerivAt_eq_zero (l.hasFDerivAt.add hb.hasFDerivAt)
  have hl : HasFDerivAt b (toDual ℝ Ed (-y)) x := by
    rw [map_neg, ← show fderiv ℝ b x = -toDual ℝ Ed y from eq_neg_of_add_eq_zero_right heq']
    exact hb.hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr hl).gradient

end GaussFlow.Holder
