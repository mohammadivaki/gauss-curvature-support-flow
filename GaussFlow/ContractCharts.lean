module

public import GaussFlow.ContractChart

/-! # Convergence of radial directions and polar support functions -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology ConvexBody InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {ι : Type*} {l : Filter ι} {t : ℕ → ι} {B : ι → Body n} {A : Body n}
    {u : ℕ → Ambient n} {x : Ambient n} {m : ℕ}

theorem sphere_ne (hx : x ∈ sphere (0 : Ambient n) 1) : x ≠ 0 :=
  dir_ne ⟨x,hx⟩

theorem sphere_chart (A : Body n) (hx : x ∈ sphere (0 : Ambient n) 1) :
    chart A x ∈ sphere (0 : Ambient n) 1 := by
  rw [chart_dir A ⟨x,hx⟩]
  exact (A.dir ⟨x,hx⟩).prop

private theorem norm_jet (hu : ∀ i, u i ∈ sphere (0 : Ambient n) 1)
    (hx : x ∈ sphere (0 : Ambient n) 1) (ht : Tendsto u atTop (𝓝 x)) :
    Jet m u x (fun _ z => ‖z‖) (fun z => ‖z‖) :=
  Jet.fixed (fun i => contDiffAt_id.norm ℝ (sphere_ne (hu i)))
    (contDiffAt_id.norm ℝ (sphere_ne hx)) ht

private theorem inv_norm (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z => ‖z‖⁻¹) x :=
  (contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)

variable (h : UnifiedFlow.Convergence l (fun i => (B i).K.innerSupportFun) A.K.innerSupportFun)
include h

theorem grad_jet (ht : Tendsto t atTop l) (hu : ∀ i, u i ∈ sphere (0 : Ambient n) 1)
    (hx : x ∈ sphere (0 : Ambient n) 1) (hu' : Tendsto u atTop (𝓝 x)) (m : ℕ) :
    Jet m u x (fun i => grad (B (t i))) (grad A) := by
  have H := jets_of_convergence h (fun i _ hz => smooth (B i) (sphere_ne hz))
    (fun _ hz => smooth A (sphere_ne hz)) ht hu hx hu' (m+1)
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  exact H.der.post (W:=L) (fun _ => L.contDiff.contDiffAt) L.contDiff.contDiffAt

theorem chart_jet (ht : Tendsto t atTop l) (hu : ∀ i, u i ∈ sphere (0 : Ambient n) 1)
    (hx : x ∈ sphere (0 : Ambient n) 1) (hu' : Tendsto u atTop (𝓝 x)) (m : ℕ) :
    Jet m u x (fun i => chart (B (t i))) (chart A) := by
  have H := grad_jet h ht hu hx hu' m
  have H' := H.post (W:=fun z => ‖z‖⁻¹) (fun i => inv_norm (grad_ne _ (sphere_ne (hu i))))
    (inv_norm (grad_ne _ (sphere_ne hx)))
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Ambient n →L[ℝ] Ambient n)
  exact (norm_jet hu hx hu').bilin (H'.bilin H L) L

/-- The polar directions converge. Any subsequential limit is determined
by its image under the limiting radial parametrization. -/
theorem dual_direction (ht : Tendsto t atTop l) (hu : ∀ i, u i ∈ sphere (0 : Ambient n) 1)
    (_hx : x ∈ sphere (0 : Ambient n) 1) (hu' : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => chart (B (t i)).dual (u i)) atTop (𝓝 (chart A.dual x)) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  let v (i : ℕ) := chart (B (t (k i))).dual (u (k i))
  have hv (i) : v i ∈ sphere (0 : Ambient n) 1 := sphere_chart _ (hu _)
  obtain ⟨y,hy,r,mr,hr⟩ := (isCompact_sphere _ _).tendsto_subseq hv
  have H := (chart_jet h (ht.comp (hk.comp mr.tendsto_atTop))
    (fun i => hv (r i)) hy hr 0).value
  have he : x = chart A y := by
    refine tendsto_nhds_unique (hu'.comp (hk.comp mr.tendsto_atTop))
      (H.congr' (Eventually.of_forall fun i => ?_))
    exact (inverse_pair (B (t (k (r i))))).right _ (sphere_ne (hu _))
  refine ⟨r,?_⟩
  rw [he,(inverse_pair A).left _ (sphere_ne hy)]
  exact hr

theorem polar_jet (ht : Tendsto t atTop l) (hu : ∀ i, u i ∈ sphere (0 : Ambient n) 1)
    (hx : x ∈ sphere (0 : Ambient n) 1) (hu' : Tendsto u atTop (𝓝 x)) (m : ℕ) :
    Jet m u x (fun i => (B (t i)).dual.K.innerSupportFun) A.dual.K.innerSupportFun := by
  have hd := dual_direction h ht hu hx hu'
  have hv (i) := sphere_chart (B (t i)).dual (hu i)
  have hy := sphere_chart A.dual hx
  have H := Pair.inverse (fun i => inverse_pair (B (t i))) (inverse_pair A)
    (fun i => sphere_ne (hu i)) (sphere_ne hx) hd (chart_jet h ht hv hy hd) m
  have H' := (H.comp (grad_jet h ht hv hy hd m)).post (W:=fun z => ‖z‖⁻¹)
    (fun i => inv_norm (grad_ne _ (sphere_ne (hv i)))) (inv_norm (grad_ne _ (sphere_ne hy)))
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  apply ((norm_jet hu hx hu').bilin H' L).congr
  · intro i
    exact (eventually_ne_nhds (sphere_ne (hu i))).mono fun _ hz =>
      (dual_value (B (t i)) hz).symm
  · exact (eventually_ne_nhds (sphere_ne hx)).mono fun _ hz => (dual_value A hz).symm

theorem polar_convergence [l.IsCountablyGenerated] :
    UnifiedFlow.Convergence l (fun i => (B i).dual.K.innerSupportFun) A.dual.K.innerSupportFun :=
  convergence_of_jets fun _ ht _ _ hu hx hu' => polar_jet h ht hu hx hu'

end GaussFlow.Contract
