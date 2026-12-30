module

public import GaussFlow.HolderContact
public import GaussFlow.HolderGradient
public import GaussFlow.HolderLegendre
public import GaussFlow.HolderTangential

/-! # The two descriptions of positive curvature in Fact 8.1

We use the open hemispheres on the sphere and orthogonal projection onto the
corresponding tangent planes on the boundary. In these coordinates the inverse
Gauss map is given by the gradient of the gnomonic support function.
-/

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

/-- Regularity of the support function on the sphere and positivity of its
principal radii. The parameter `k` is the order of the datum in Fact 8.1. -/
def RegularSupport (L : ConvexBody (E (d+2))) (k : ℕ) (α : ℝ≥0) : Prop :=
  (∀ Q : Qd, IsLocHolderContDiff α (k+2)
    (fun y => supportOnSphere L (normalDir Q y)) univ) ∧ L.IsC2Plus

/-- The boundary with its relative topology. -/
abbrev Boundary (L : ConvexBody (E (d+2))) := ↥(frontier (L : Set (E (d+2))))

/-- In a hemisphere with pole `Q eₙ`, write the boundary as the graph of `b`
over `U`. The two coordinate maps `f` and `g` represent the inverse Gauss map
and the Gauss map, respectively. -/
structure GaussChart (ν : Boundary L ≃ₜ Sphere (d+2)) (Q : Qd) (k : ℕ) (α : ℝ≥0) where
  U : Set Ed
  b : Ed → ℝ
  f : Ed → Ed
  g : Ed → Ed
  isOpen : IsOpen U
  height : IsLocHolderContDiff α (k+2) b U
  inverse : ContDiffOn ℝ (k+1 : ℕ) f univ
  normal : ContDiffOn ℝ (k+1 : ℕ) g U
  maps : ∀ y, f y ∈ U
  left : ∀ y, g (f y) = y
  right : ∀ x ∈ U, f (g x) = x
  parametrization : ∀ y, (ν.symm (normalDir Q y)).val = graphPoint Q b (f y)

/-- The boundary is of class `C^{k+2,α}` and the outer Gauss map is a
`C^{k+1}` diffeomorphism. The equation for supporting hyperplanes identifies
the map uniquely on the entire frontier. -/
def RegularBoundary (L : ConvexBody (E (d+2))) (k : ℕ) (α : ℝ≥0) : Prop :=
  ∃ ν : Boundary L ≃ₜ Sphere (d+2),
    (∀ z v, IsOuter L z.val v ↔ ν z = v) ∧
    ∀ Q : Qd, Nonempty (GaussChart (L := L) ν Q k α)

/-- The graph is exactly the relatively open part of the boundary whose
outer unit normals lie in this hemisphere. -/
theorem GaussChart.patch_eq {ν : Boundary L ≃ₜ Sphere (d+2)} {Q : Qd}
    (c : GaussChart (L := L) ν Q k α) :
    graphPoint Q c.b '' c.U = Subtype.val '' (ν ⁻¹' range (normalDir Q)) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨ν.symm (normalDir Q (c.g x)), ⟨c.g x, (ν.apply_symm_apply _).symm⟩, ?_⟩
    rw [c.parametrization, c.right x hx]
  · rintro ⟨p, ⟨y,hy⟩, rfl⟩
    exact ⟨c.f y, c.maps y, by rw [← c.parametrization, hy, ν.symm_apply_apply]⟩

theorem GaussChart.outer {ν : Boundary L ≃ₜ Sphere (d+2)}
    {Q : Qd} (c : GaussChart (L := L) ν Q k α)
    (hν : ∀ z v, IsOuter L z.val v ↔ ν z = v) {x : Ed} (hx : x ∈ c.U) :
    IsOuter L (graphPoint Q c.b x) (normalDir Q (c.g x)) := by
  have ho := (hν _ _).mpr (ν.apply_symm_apply (normalDir Q (c.g x)))
  rw [c.parametrization, c.right x hx] at ho
  exact ho

theorem GaussChart.slope {ν : Boundary L ≃ₜ Sphere (d+2)}
    {Q : Qd} (c : GaussChart (L := L) ν Q k α)
    (hν : ∀ z v, IsOuter L z.val v ↔ ν z = v) {x : Ed} (hx : x ∈ c.U) :
    ∇ c.b x = -c.g x := by
  have hb : ContDiffOn ℝ 1 c.b c.U := c.height.1.of_le (by exact_mod_cast Nat.succ_pos (k+1))
  exact (c.outer hν hx).slope c.isOpen hx
    ((hb.contDiffAt (c.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
    (fun _ ht => (c.outer hν ht).1)

/-- The normal of the graph is the normalization of `Q(-∇b(x),1)`. -/
theorem GaussChart.normal_at {ν : Boundary L ≃ₜ Sphere (d+2)}
    {Q : Qd} (c : GaussChart (L := L) ν Q k α)
    (hν : ∀ z v, IsOuter L z.val v ↔ ν z = v) {x : Ed} (hx : x ∈ c.U) :
    IsOuter L (graphPoint Q c.b x) (normalDir Q (-∇ c.b x)) := by
  rw [c.slope hν hx, neg_neg]
  exact c.outer hν hx

theorem RegularBoundary.graph_at (hb : RegularBoundary L k α) (z : Boundary L) :
    ∃ (Q : Qd) (U : Set Ed) (b : Ed → ℝ) (W : Set (Boundary L)),
      IsOpen U ∧ IsLocHolderContDiff α (k+2) b U ∧
      IsOpen W ∧ z ∈ W ∧ graphPoint Q b '' U = Subtype.val '' W := by
  obtain ⟨ν, _, hcharts⟩ := hb
  obtain ⟨Q,hQ⟩ := normalDir_cover (ν z)
  obtain ⟨c⟩ := hcharts Q
  exact ⟨Q, c.U, c.b, ν ⁻¹' range (normalDir Q), c.isOpen, c.height,
    (normalDir_open Q).isOpen_range.preimage ν.continuous, ⟨0,hQ⟩, c.patch_eq⟩

private theorem to_gnomonic (ha : α ≤ 1) (hs : RegularSupport L k α) (Q : Qd) :
    IsLocHolderContDiff α (k+2) (gnomonicSupportFn L Q) univ := by
  have hn := (contDiff_gnomonicLift (d+1)).norm ℝ gnomonicLift_ne_zero
  have h := isLocHolderContDiff_mul ha isOpen_univ
    (isLocHolderContDiff_of_contDiffOn_infty ha (k+2) isOpen_univ hn.contDiffOn) (hs.1 Q)
  refine isLocHolderContDiff_congr isOpen_univ (fun y _ => ?_) h
  rw [gnomonicSupportFn_eq_mul_supportOnSphere, norm_gnomonicLift]
  rfl

theorem of_gnomonic (ha : α ≤ 1) {Q : Qd}
    (hu : IsLocHolderContDiff α (k+2) (gnomonicSupportFn L Q) univ) :
    IsLocHolderContDiff α (k+2) (fun y => supportOnSphere L (normalDir Q y)) univ := by
  have hinv : ContDiff ℝ ∞ (fun y : Ed => ‖gnomonicLift y‖⁻¹) :=
    ((contDiff_gnomonicLift _).norm ℝ gnomonicLift_ne_zero).inv
      (fun y => (norm_gnomonicLift_pos y).ne')
  have hh := isLocHolderContDiff_mul ha isOpen_univ
    (isLocHolderContDiff_of_contDiffOn_infty ha (k+2) isOpen_univ hinv.contDiffOn) hu
  refine isLocHolderContDiff_congr isOpen_univ (fun y _ => ?_) hh
  rw [gnomonicSupportFn_eq_mul_supportOnSphere L Q y, norm_gnomonicLift,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  rfl

/-- The inverse function theorem applies to the gradient of the support
function. Its inverse gives the slope of the graph and recovers the last
derivative of the height. -/
theorem RegularSupport.boundary (hi : HasOriginInInterior L) (ha : α ≤ 1)
    (hs : RegularSupport L k α) : RegularBoundary L k α := by
  obtain ⟨ν,hν⟩ := normal_homeomorph hi hs.2
  refine ⟨ν,hν, fun Q => ?_⟩
  let u := gnomonicSupportFn L Q
  have hu : IsLocHolderContDiff α (k+2) u univ := to_gnomonic ha hs Q
  have hu2 : ContDiff ℝ 2 u := contDiffOn_univ.mp
    (hu.1.of_le (by exact_mod_cast (by omega : 2 ≤ k+2)))
  have hf : IsLocHolderContDiff α (k+1) (∇ u) univ :=
    isLocHolderContDiff_comp_clm (toDual ℝ Ed).symm.toContinuousLinearMap
      isOpen_univ (isLocHolderContDiff_fderiv isOpen_univ hu)
  obtain ⟨U, g, hU, hg1, hm, hl, hr⟩ := gradient_inverse hu2 (gnomonic_positive hs.2 Q)
  have hg := inverse_holder ha isOpen_univ hU hf hg1 (mapsTo_univ _ _) hr
  obtain ⟨hb, _⟩ := height_regular ha hu hU hg hr
  refine ⟨⟨U, fun x => u (g x) - ⟪x, g x⟫, ∇ u, g, hU, hb, hf.1, hg.1,
    hm, hl, hr, fun y => ?_⟩⟩
  have ho : IsOuter L (ν.symm (normalDir Q y)).val (normalDir Q y) :=
    (hν _ _).mpr (ν.apply_symm_apply _)
  have hx := ho.projection (hu2.differentiable (by norm_num) y)
  refine graphPoint_iff.mpr ⟨hx.symm, ?_⟩
  have hz := ho.height
  rw [← hx] at hz
  rw [hl y]
  exact eq_sub_of_add_eq' hz

/-- In a graph chart the slope identity yields Hölder regularity of the
Gauss map. We apply the inverse function estimate to obtain the same
exponent for the inverse Gauss map. -/
theorem GaussChart.holder {ν : Boundary L ≃ₜ Sphere (d+2)}
    {Q : Qd} (c : GaussChart (L := L) ν Q k α)
    (hν : ∀ z v, IsOuter L z.val v ↔ ν z = v) (ha : α ≤ 1) :
    IsLocHolderContDiff α (k+1) c.g c.U ∧ IsLocHolderContDiff α (k+1) c.f univ := by
  have hd : IsLocHolderContDiff α (k+1) (∇ c.b) c.U :=
    isLocHolderContDiff_comp_clm (toDual ℝ Ed).symm.toContinuousLinearMap
      c.isOpen (isLocHolderContDiff_fderiv c.isOpen c.height)
  have hg : IsLocHolderContDiff α (k+1) c.g c.U :=
    isLocHolderContDiff_congr c.isOpen
      (fun x hx => by change -∇ c.b x = c.g x; rw [c.slope hν hx, neg_neg])
      (isLocHolderContDiff_neg hd)
  exact ⟨hg, inverse_holder ha c.isOpen isOpen_univ hg
    (c.inverse.of_le (by exact_mod_cast Nat.succ_pos k)) (fun y _ => c.maps y)
    (fun y _ => c.left y)⟩

/-- The inverse Gauss map determines the first derivatives of the support
function. Convexity and the differentiability of the Gauss map imply that
the Hessian of the support function in this chart is positive definite. -/
theorem RegularBoundary.gnomonic (hb : RegularBoundary L k α) (ha : α ≤ 1) (Q : Qd) :
    IsLocHolderContDiff α (k+2) (gnomonicSupportFn L Q) univ ∧
    ∀ y v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ (gnomonicSupportFn L Q)) y v, v⟫ := by
  obtain ⟨ν,hν,hcharts⟩ := hb
  obtain ⟨c⟩ := hcharts Q
  have ho : ∀ y, IsOuter L (ν.symm (normalDir Q y)).val (normalDir Q y) :=
    fun y => (hν _ _).mpr (ν.apply_symm_apply _)
  have hu : gnomonicSupportFn L Q = fun y => ⟪c.f y, y⟫ + c.b (c.f y) := by
    funext y
    obtain ⟨hx, hz⟩ := graphPoint_iff.mp (c.parametrization y)
    rw [← hx, ← (ho y).height, hx, hz]
  have hf1 : ContDiffOn ℝ 1 c.f univ := c.inverse.of_le (by exact_mod_cast Nat.succ_pos k)
  have hb1 : ContDiffOn ℝ 1 c.b c.U := c.height.1.of_le (by exact_mod_cast Nat.succ_pos (k+1))
  have hu1 : ContDiffOn ℝ 1 (gnomonicSupportFn L Q) univ := by
    rw [hu]
    exact (hf1.inner ℝ contDiffOn_id).add (hb1.comp hf1 (fun y _ => c.maps y))
  have he : ∇ (gnomonicSupportFn L Q) = c.f := by
    funext y
    exact ((ho y).projection ((contDiffOn_univ.mp hu1).differentiable one_ne_zero y)).trans
      (graphPoint_iff.mp (c.parametrization y)).1
  have hreg : IsLocHolderContDiff α (k+2) (gnomonicSupportFn L Q) univ :=
    holder_of_gradient ha isOpen_univ hu1 (he.symm ▸ (c.holder hν ha).2)
  have hu2 : ContDiff ℝ 2 (gnomonicSupportFn L Q) := contDiffOn_univ.mp
    (hreg.1.of_le (by exact_mod_cast (by omega : 2 ≤ k+2)))
  exact ⟨hreg, gradient_positive hu2 (convexOn_gnomonicSupportFn L Q) c.isOpen
    (c.normal.of_le (by exact_mod_cast Nat.succ_pos k))
    (by rw [he]; exact c.maps) (by rw [he]; exact c.left)⟩

theorem RegularBoundary.support (hb : RegularBoundary L k α) (ha : α < 1) :
    RegularSupport L k α :=
  ⟨fun Q => of_gnomonic ha.le (hb.gnomonic ha.le Q).1,
    (patch_regular ha (hb.gnomonic ha.le)).2⟩

/-- The gradient of the homogeneous support function restricts to the inverse
of the outer Gauss map on the unit sphere. -/
theorem RegularBoundary.inverse_gauss (hb : RegularBoundary L k α) (ha : α < 1) :
    ∃ ν : Boundary L ≃ₜ Sphere (d+2),
      (∀ z v, IsOuter L z.val v ↔ ν z = v) ∧
      (∀ v, (ν.symm v).val = ∇ L.innerSupportFun v.val) ∧
      ∀ Q : Qd, ∃ c : GaussChart (L := L) ν Q k α,
        IsLocHolderContDiff α (k+1) c.g c.U ∧ IsLocHolderContDiff α (k+1) c.f univ := by
  have hc := (hb.support ha).2
  obtain ⟨ν,hν,hcharts⟩ := hb
  refine ⟨ν,hν, fun v => ?_, fun Q => ?_⟩
  · exact (((hν _ _).mpr (ν.apply_symm_apply v)).grad hc).symm
  · obtain ⟨c⟩ := hcharts Q
    exact ⟨c,c.holder hν ha.le⟩

/-- The support function characterization of the boundary regularity in
Fact 8.1. Neither implication uses the curvature equation. -/
theorem support_iff_boundary (hi : HasOriginInInterior L) (ha : α < 1) :
    RegularSupport L k α ↔ RegularBoundary L k α :=
  ⟨RegularSupport.boundary hi ha.le, fun hb => hb.support ha⟩

end GaussFlow.Holder
