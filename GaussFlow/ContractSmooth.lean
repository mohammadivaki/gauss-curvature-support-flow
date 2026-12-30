module

public import GaussFlow.ContractScale

/-! # Smooth convergence passes to the polar body, §8.2

The normalization of the polar is performed after passing to the
inverse parametrization. The two volume factors need not coincide.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology ConvexBody InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar UnifiedFlow

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {ι : Type*} {l : Filter ι} {B : ι → Polar.Body n} {A : Polar.Body n}

private theorem gauss (A : Polar.Body n) {x : Ambient n} (hx : x ≠ 0) :
    Orbit.inverseGauss (support A.K) x = grad A x := by
  have he := inner_gradient_self_eq (isC2Plus_iff.mp A.smooth.isC2Plus).1
    (fun z _ hz => A.K.innerSupportFun_smul_of_nonneg z hz) hx
  rw [inner_gradient_left] at he
  rw [Orbit.inverseGauss,extend_support,he,add_sub_cancel]
  rfl

theorem smooth_of_convergence [l.IsCountablyGenerated]
    (h : UnifiedFlow.Convergence l (fun i => (B i).K.innerSupportFun) A.K.innerSupportFun) :
    UnifiedFlow.SmoothLimit l (fun i => support (B i).K) (support A.K) := by
  constructor
  · simp only [extend_support]; exact h
  apply convergence_of_jets
  intro t ht u x hu hx hu' m
  exact (grad_jet h ht hu hx hu' m).congr
    (fun i => (eventually_ne_nhds (sphere_ne (hu i))).mono fun _ hz => (gauss (B (t i)) hz).symm)
    ((eventually_ne_nhds (sphere_ne hx)).mono fun _ hz => (gauss A hz).symm)

theorem convergence_of_smooth
    (h : UnifiedFlow.SmoothLimit l (fun i => support (B i).K) (support A.K)) :
    UnifiedFlow.Convergence l (fun i => (B i).K.innerSupportFun) A.K.innerSupportFun := by
  simpa only [extend_support] using h.1

theorem polar_smooth [l.IsCountablyGenerated]
    (h : UnifiedFlow.SmoothLimit l (fun i => support (B i).K) (support A.K)) :
    UnifiedFlow.SmoothLimit l (fun i => support (B i).dual.K) (support A.dual.K) :=
  smooth_of_convergence (polar_convergence (convergence_of_smooth h))

private theorem normed_convergence [l.IsCountablyGenerated]
    (h : UnifiedFlow.Convergence l (fun i => (B i).K.innerSupportFun) A.K.innerSupportFun) :
    UnifiedFlow.Convergence l (fun i => (normed (B i)).K.innerSupportFun)
      (normed A).K.innerSupportFun := by
  have ht := Hausdorff.tendsto_body (Hausdorff.uniform_of_smooth h)
  have hv : Tendsto (fun i => V (support (B i).K)) l (𝓝 (V (support A.K))) := by
    change Tendsto (fun i => V (WeakRescale.sh _)) l (𝓝 (V (WeakRescale.sh _)))
    simp only [WeakRescale.volume_eq]
    exact ConvexBody.continuous_volume_real.continuousAt.tendsto.comp ht
  have hd : Tendsto (fun i => dilation (support (B i).K)) l (𝓝 (dilation (support A.K))) :=
    (tendsto_const_nhds.div hv (volume_pos A).ne').rpow_const
      (Or.inl (div_pos (ball_pos _) (volume_pos A)).ne')
  have he (K : Polar.Body n) : (normed K).K.innerSupportFun = dilation (support K.K) •
      K.K.innerSupportFun := funext fun _ => scaled_value K _ _
  apply convergence_of_jets
  intro t hs u x hu hx hu' m
  have H := jets_of_convergence h (fun i _ hz => smooth (B i) (sphere_ne hz))
    (fun _ hz => smooth A (sphere_ne hz)) hs hu hx hu' m
  refine ⟨fun i => smooth _ (sphere_ne (hu i)),smooth _ (sphere_ne hx),?_⟩
  intro k hk
  dsimp only [Function.comp_apply]
  rw [he,iteratedFDeriv_const_smul_apply (H.limit.of_le (by simp))]
  refine ((hd.comp hs).smul (H.conv k hk)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [he]
  exact (iteratedFDeriv_const_smul_apply ((H.smooth i).of_le (by simp))).symm

/-- If the volume-normalized bodies converge smoothly to A, their
volume-normalized polars converge smoothly to the normalized polar of A. -/
theorem normalized_polar_smooth [l.IsCountablyGenerated]
    (h : UnifiedFlow.SmoothLimit l (fun i => normalized (support (B i).K)) (support A.K)) :
    UnifiedFlow.SmoothLimit l (fun i => normalized (support (B i).dual.K))
      (normalized (support A.dual.K)) := by
  have h' : UnifiedFlow.SmoothLimit l (fun i => support (normed (B i)).K) (support A.K) := by
    simpa only [normed_support] using h
  have H := smooth_of_convergence (normed_convergence (convergence_of_smooth (polar_smooth h')))
  simpa only [normed_support,normed_dual] using H

end GaussFlow.Contract
