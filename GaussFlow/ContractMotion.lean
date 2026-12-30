import GaussFlow.ContractGeometry

/-! # The contracting normal motion (1.4)

We apply the moving normal coordinates of RadiiFlow.Motion to the
contracting support function. The tangential velocity vanishes, and
the derivative of the support gives the normal velocity.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Motion UnifiedFlow LabelFlow Continuation Spherical.Space

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} {K : ℝ → Polar.Body n} {A : Polar.Body n}
    {s : ℝ → Ambient n → ℝ} {X Y : ℝ → Surface n}
    {ν μ : ℝ → Sphere n → Sphere n} {Z : Surface n}

/-- Equation (1.4) in ambient dimension n+1. -/
structure Solves (D : Set ℝ) (K : ℝ → Polar.Body n)
    (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n) : Prop where
  surface : ∀ t ∈ D, InitialHypersurface (X t)
  outward : ∀ t ∈ D, Embedding.Outward (X t) (ν t)
  represents : ∀ t ∈ D, Embedding.support (X t) = support (K t).K
  smooth : SmoothAlong D (fun t y => X t y)
  normal : SmoothAlong D (fun t y => (ν t y).val)
  equation : ∀ t ∈ D, ∀ y, HasDerivWithinAt (fun r => X r y)
    ((-(K t).K.gaussCurvature (ν t y) / ⟪X t y,(ν t y).val⟫^(n+1)) • (ν t y).val) D t

theorem Solves.follows (F : Solves D K X ν) (hD : Window D)
    (hg : Geometry D s) (he : ∀ t ∈ D, s t = (K t).K.innerSupportFun) :
    Follows D s ν := by
  intro t ht y
  have hx (r) (hr : r ∈ D) : G s r (ν r y).val = X r y := by
    refine (hg.gauss hr (F.outward r hr) ?_ y).symm
    rw [F.represents r hr,he r hr]
    exact fun _ => rfl
  obtain ⟨v,hv⟩ := F.normal.derivative hD ht y
  exact hv.congr_deriv (hg.recover hD ht (ν:=fun r => ν r y) hv
    ((F.equation t ht y).congr hx (hx t ht))).2

theorem Solves.unique (F : Solves D K X ν) (E : Solves D K Y μ)
    (H : Solution A D K) (hi : X 0 = Y 0) : EqOn X Y D ∧ EqOn ν μ D := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨s,hg,he⟩ := H.geometry
  have hD := H.lifetime.window
  have hν : ν 0 = μ 0 := by
    funext y
    apply (F.outward _ hD.start).unique
    rw [hi]
    exact (E.outward _ hD.start).supporting y
  have hv := Follows.unique hg hD (F.follows hD hg he) (E.follows hD hg he) hν
  refine ⟨fun t ht => ContinuousMap.ext fun y => ?_,hv⟩
  have hh (u : Directions n) : s t u.val = (K t).h u := congrFun (he t ht) u.val
  rw [hg.gauss ht (F.outward t ht) (by rw [F.represents _ ht]; exact hh),
    hg.gauss ht (E.outward t ht) (by rw [E.represents _ ht]; exact hh),hv ht]

private theorem transported (hD : Window D) (hg : Geometry D s)
    (P : Transport D s ν) :
    ∃ X : ℝ → Surface n, SmoothAlong D (fun t y => X t y) ∧
      ∀ t ∈ D, ∀ y, X t y = G s t (ν t y).val := by
  classical
  let R (t : ℝ) (y : Sphere n) := G s t (ν t y).val
  have H := P.smooth_position hg hD
  have hc (t : ℝ) (ht : t ∈ D) : Continuous (R t) := by
    obtain ⟨g,hg⟩ := H t ht
    have hu := hg t (right_mem_Icc.mpr (hD.nonneg t ht))
    have he : R t = fun u : Sphere n => g t u.val := funext fun _ => (hu _).1.symm
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (hu u).2.continuousAt.comp (f:=fun v : Sphere n => (t,v.val))
      (continuous_const.prodMk continuous_subtypeVal).continuousAt
  let X (t : ℝ) : Surface n := if ht : t ∈ D then ⟨R t,hc t ht⟩ else 0
  have hx t (ht : t ∈ D) (y : Sphere n) : X t y = R t y := by
    simp only [X,dite_eq_left ht]; rfl
  refine ⟨X,?_,hx⟩
  intro T hT
  obtain ⟨g,hg⟩ := H T hT
  exact ⟨g,fun t ht y => ⟨(hg _ ht y).1.trans (hx _ (hD.slab hT ht) _).symm,(hg _ ht y).2⟩⟩

private theorem shape (hg : Geometry D s) (P : Transport D s ν)
    (hx : ∀ t ∈ D, ∀ y, X t y = G s t (ν t y).val)
    (he : ∀ t ∈ D, s t = (K t).K.innerSupportFun) (t : ℝ) (ht : t ∈ D) :
    InitialHypersurface (X t) ∧ Embedding.Outward (X t) (ν t) ∧
      Embedding.support (X t) = support (K t).K := by
  obtain ⟨f,hf⟩ := P.labels t ht
  obtain ⟨B,h₀,hB⟩ := hg.model ht
  have hh (y) : X t y = (0 : Ambient n) + B.embedding (ν t y) := by
    rw [hx t ht,gauss_eq h₀,zero_add]
    rfl
  obtain ⟨ho,hi⟩ := translated_geometry hB hf.bijective hh
  have hs : Embedding.support (X t) = support (K t).K := by
    ext u
    rw [(translated_support hB hf.bijective hh).2,h₀,inner_zero_left,add_zero]
    exact congrFun (he t ht) u.val
  refine ⟨StrictInitial.initialHypersurface ⟨hi,hf.immersion hB hh,fun y => ⟨_,ho.supporting y⟩,
    ?_⟩,ho,hs⟩
  intro u
  rw [hs]
  obtain ⟨r,hr,_⟩ := (K t).density u
  exact ⟨r,hr⟩

theorem lift (H : Solution A D K) (hZ : InitialHypersurface Z)
    (hi : Embedding.support Z = support A.K) :
    ∃ X ν, X 0 = Z ∧ Solves D K X ν ∧
      ∀ Y μ, Y 0 = Z → Solves D K Y μ → EqOn X Y D ∧ EqOn ν μ D := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨s,hg,he⟩ := H.geometry
  have hD := H.lifetime.window
  choose w hw using hZ.supporting
  have ho : Embedding.Outward Z w :=
    ⟨hw,hZ.strictInitial.width,fun y => immersed_tangent hZ.immersion (hw y)⟩
  have hh : ∀ u : Sphere n, s 0 u.val = Embedding.support Z u := by
    rw [he _ hD.start,H.initial,hi]
    exact fun _ => rfl
  obtain ⟨ν,hν,P⟩ := hg.transport hD (initial_labels hD hg hZ.injective hZ.immersion ho hh)
  obtain ⟨X,hs,hx⟩ := transported hD hg P
  have hb (t) (ht : t ∈ D) := shape hg P hx he t ht
  have hi' : X 0 = Z := by
    ext y : 1
    rw [hx 0 hD.start,hν,hg.gauss hD.start ho hh]
  have F : Solves D K X ν := by
    refine ⟨fun _ ht => (hb _ ht).1,fun _ ht => (hb _ ht).2.1,fun _ ht => (hb _ ht).2.2,
      hs,P.smooth,?_⟩
    intro t ht y
    let u := ν t y
    have hd := hg.along ht (ν:=fun r => ν r y) (P.equation t ht y)
    have h₁ := has_dt ((hg.smooth t ht u).differentiableAt (by simp))
    have h₂ := (((H.flow t ht).2 u).2).congr (f₁:=fun q => s q u.val)
      (fun q hq => congrFun (he q hq) _) (congrFun (he _ ht) _)
    have hu := hD.unique ht
    have hv := (h₁.hasDerivWithinAt.derivWithin hu).symm.trans (h₂.derivWithin hu)
    have hw : ⟪X t y,(ν t y).val⟫ = (K t).h u := by
      rw [← Embedding.contact_value ((hb t ht).2.1.supporting y),(hb t ht).2.2]
      rfl
    rw [hg.cancel ht] at hd
    apply (hd.congr (fun q hq => hx q hq y) (hx _ ht _)).congr_deriv
    rw [hv,hw,density,height,Polar.Body.S,inv_inv]
  exact ⟨X,ν,hi',F,fun _ _ h₀ E => F.unique E H (hi'.trans h₀.symm)⟩

end GaussFlow.Contract
