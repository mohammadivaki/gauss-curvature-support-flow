import GaussFlow.TraceTime

/-! # Continuity of the trace up to the initial time -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open UnifiedFlow GuanMa GuanMa.Parallel Pinching Continuation
variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t T : ℝ} (u : Directions n) 

open Spherical.Space

theorem transported (A : Polar.Body n) (B : Body n)
    (v : Directions n) (hp : 0 < regular u v.val) :
    sumR A v = ∑ i, dd A.K.innerSupportFun v.val
      (transport B u i v.val) (transport B u i v.val) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp A.dim
  have hn := unit_ne v
  have hv : Continuation.unit v.val = v.val := by simp [Continuation.unit]
  have ht (a) : ⟪v.val,transport B u a v.val⟫ = 0 := by
    simpa only [hv] using EvolutionTensor.tangent B u a hn hp
  let g (a) : Tangent v := ⟨_,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ht a)⟩
  have hg : Orthonormal ℝ g := by
    exact orthonormal_iff_ite.mpr fun a b =>
      orthonormal_iff_ite.mp (EvolutionTensor.orthonormal B u hn hp) a b
  let e := basis (model A) v
  let f := OrthonormalBasis.mk hg (hg.linearIndependent.span_eq_top_of_card_eq_finrank
    (Module.finrank_eq_card_basis e.toBasis).symm).ge
  rw [← entries A v f]
  apply Finset.sum_congr rfl
  intro i _
  simp [Polar.Body.entries,dd,f,g]

theorem continuous (hD : Motion.Window D) (hT : T ∈ D) :
    ContinuousOn (F P).uncurry (Icc 0 T ×ˢ univ) := by
  rintro ⟨s,v⟩ ⟨hs,_⟩
  let B := model (P.B s).dual
  obtain ⟨g,hg,hq⟩ := P.dual_extension (hD.slab hT hs) v
  let ι := fun z : ℝ × Directions n => (z.1,z.2.val)
  have hi : Continuous ι := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  let Y := fun z : ℝ × Directions n => ∑ i, dd (g z.1) z.2.val
    (transport B v i z.2.val) (transport B v i z.2.val)
  have hy : ContinuousAt Y (s,v) := by
    unfold ContinuousAt Y
    refine tendsto_finsetSum _ fun i _ => ?_
    have ht : ContinuousAt (fun z : ℝ × Directions n => transport B v i z.2.val) (s,v) :=
      (GRW.transport_c B v i).comp (f:=Prod.snd) (x:=(s,v)) continuous_snd.continuousAt
    have hc := (smooth_dx (smooth_dx hg)).continuousAt.comp (f:=ι) (x:=(s,v)) hi.continuousAt
    exact (hc.clm_apply ht).clm_apply ht
  have he : (F P).uncurry =ᶠ[𝓝[Icc 0 T ×ˢ univ] (s,v)] Y := by
    have hh : Tendsto ι (𝓝 (s,v)) (𝓝 (s,v.val)) := hi.continuousAt
    have he := hh.eventually (eventually_eventually_nhds.mpr hq)
    have h₁ := (show Tendsto (fun z : ℝ × Directions n => z.2.val) (𝓝 (s,v)) (𝓝 v.val) from
      (continuous_subtypeVal.comp continuous_snd).continuousAt).eventually (regular_near v)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,mem_nhdsWithin_of_mem_nhds h₁]
      with z hz hz' hd
    have ht' : Tendsto (fun x : Ambient n => (z.1,x)) (𝓝 z.2.val) (𝓝 (ι z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have ha : g z.1 =ᶠ[𝓝 z.2.val] (P.B z.1).dual.K.innerSupportFun :=
      (ht'.eventually hz').mono fun _ h => h (hD.slab hT hz.1)
    change F P z.1 z.2 = _
    rw [F,transported v _ B _ hd.2]
    exact Finset.sum_congr rfl fun _ _ => dd_congr _ _ ha.symm
  exact hy.continuousWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin ⟨hs,mem_univ _⟩)

end GaussFlow.Trace
