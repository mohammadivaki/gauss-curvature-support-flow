import GaussFlow.ContractMotion

/-! # Equation (1.5) from (1.4)

The smooth maximum theorem identifies the support function along a
moving embedding, as in RadiiFlow.MotionSurface. Differentiating in
normal coordinates then gives its velocity at each fixed direction.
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
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}

namespace Solves

variable (F : Solves D K X ν) (hD : Lifetime D)
include F hD

open InitialHypersurface in
theorem smooth_support (t : ℝ) (ht : t ∈ D) (u : Directions n) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × Ambient n => (K q.1).K.innerSupportFun q.2)
      (D ×ˢ univ) (t,u.val) := by
  let _ : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨T,hT,hlt,_⟩ := hD.window.later t ht
  obtain ⟨Y,hY⟩ := F.smooth T hT
  let f := fun (q : ℝ × Ambient n) z => ⟪Y q.1 z,q.2⟫
  let b := fun (r : ℝ) w => sSup ((fun z : Sphere n => f (r,w) z.val) '' univ)
  have he (r) (hr : r ∈ Icc 0 T) (z : Sphere n) := (hY r hr z).1
  have ht' : t ∈ Icc 0 T := ⟨(hD.slab ht).1,hlt.le⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max (X t) u).1
  have ho : Embedding.Contact (X t) u y := fun z =>
    ((Embedding.support_max (X t) u).2 (mem_range_self z)).trans_eq hy.symm
  have hn : SmoothMaximum.Nondegenerate (f (t,u.val)) y := by
    intro c hc hs d hd a ha ha'
    refine (F.surface t ht).nondegenerate ho c hc hs d hd a ?_ ha'
    simpa only [f,he _ ht',radial_value] using ha
  have hb : ContDiffAt ℝ ∞ b.uncurry (t,u.val) := by
    apply SmoothMaximum.smooth (f:=f) (y:=y) _ _ hn
    · intro z
      have hh := (hY t ht' z).2.comp (f:=fun q : (ℝ × Ambient n) × Ambient n => (q.1.1,q.2))
        ((t,u.val),z.val) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
      exact hh.inner ℝ (contDiffAt_snd.comp _ contDiffAt_fst)
    · intro z hz
      simpa only [f,he _ ht'] using (F.surface t ht).strict_maximum ho z hz
  have hh (r) (hr : r ∈ Icc 0 T) :
      rawExtend (fun v : Sphere n => b r v.val) = (K r).K.innerSupportFun := by
    rw [← extend_support,← F.represents r (hD.window.slab hT hr),← rawExtend_eq_extend]
    apply congrArg rawExtend
    funext v
    simp only [b,f,he _ hr]
    rfl
  have hd := (rawExtend_smooth (f:=b) (u:=u) hb).contDiffWithinAt
    (s:=D ×ˢ (univ : Set (Ambient n)))
  apply hd.congr_of_eventuallyEq _ (congrFun (hh t ht').symm _)
  have hu : ∀ᶠ q : ℝ × Ambient n in 𝓝 (t,u.val), q.1 < T :=
    (continuous_fst.tendsto (t,u.val)).eventually (gt_mem_nhds hlt)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with q hq hq'
    using congrFun (hh q.1 ⟨(hD.slab hq.1).1,hq'.le⟩).symm _

theorem support_flow :
    ContractsOn D (height K) (density K) ∧ ContinuousOn (height K).uncurry (D ×ˢ univ) ∧
      ContinuousOn (density K).uncurry (D ×ˢ univ) := by
  obtain ⟨s,hg,he⟩ := geometry_of_support hD (F.smooth_support hD)
  obtain ⟨h₁,h₂⟩ := hg.continuous n
  have hh (t) (ht : t ∈ D) (u : Directions n) : s t u.val = height K t u := congrFun (he _ ht) _
  refine ⟨?_,h₁.congr (fun w hw => (hh _ hw.1 _).symm),h₂.congr ?_⟩
  · intro t ht
    refine ⟨(K t).density,fun u => ⟨(K t).h_pos u,?_⟩⟩
    let _ : Nonempty (Directions n) := ⟨u⟩
    obtain ⟨y,hy⟩ := (Embedding.support_max (X t) u).1
    have hu : ν t y = u := (F.outward t ht).unique u y (fun w =>
      ((Embedding.support_max _ u).2 (mem_range_self w)).trans_eq hy.symm)
    subst u
    have hx (r) (hr : r ∈ D) : G s r (ν r y).val = X r y := by
      refine (hg.gauss hr (F.outward r hr) ?_ y).symm
      rw [F.represents r hr]
      exact hh _ hr
    obtain ⟨v,hv⟩ := F.normal.derivative hD.window ht y
    have hw := (hg.recover hD.window ht (ν:=fun r => ν r y) hv
      ((F.equation t ht y).congr hx (hx t ht))).1
    have hd := has_dt ((hg.smooth t ht (ν t y)).differentiableAt (by simp))
    apply (hd.hasDerivWithinAt.congr (fun r hr => (hh _ hr _).symm) (hh _ ht _).symm).congr_deriv
    rw [hw,← Embedding.contact_value ((F.outward t ht).supporting y),F.represents _ ht,
      density,Polar.Body.S,inv_inv]
    rfl
  rintro ⟨t,u⟩ ht
  have hf := hg.hasDensity ht.1 n
  simp_rw [hh _ ht.1] at hf
  exact congrFun ((K t).density.unique hf) u

end Solves

end GaussFlow.Contract
