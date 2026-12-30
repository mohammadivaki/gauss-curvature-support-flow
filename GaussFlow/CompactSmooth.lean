module

public import GaussFlow.ContractSmooth

/-!
# Compactness for homogeneous support functions

The bounds on the sphere extend to a fixed annulus by homogeneity.
For each derivative along a sequence, compactness of the sphere bounds
the finitely many exceptional terms. We then apply
the smooth compactness theorem on the annulus. Hausdorff convergence
determines the limit of every convergent subsequence.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar UnifiedFlow

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {ι : Type*} {l : Filter ι} {K : ι → Polar.Body n} {L : Polar.Body n}

private theorem on_annulus {A : Polar.Body n} {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : Sphere n, ‖iteratedFDeriv ℝ m A.K.innerSupportFun u.val‖ ≤ C)
    {x : Ambient n} (hx : ‖x‖ ∈ Ioo (1/2 : ℝ) 2) :
    ‖iteratedFDeriv ℝ m A.K.innerSupportFun x‖ ≤ 2 * (C * 2^m) := by
  let G := ‖x‖⁻¹ • ContinuousLinearMap.id ℝ (Ambient n)
  have hn : 0 < ‖x‖ := by linarith [hx.1]
  have hu : G x ∈ sphere (0 : Ambient n) 1 := by
    simp [G,norm_smul,hn.ne']
  have he : A.K.innerSupportFun = ‖x‖ • (A.K.innerSupportFun ∘ G) := by
    funext y
    change A.K.innerSupportFun y = ‖x‖ * A.K.innerSupportFun (‖x‖⁻¹ • y)
    rw [innerSupportFun_smul_of_nonneg _ _ (inv_nonneg.mpr hn.le),mul_inv_cancel_left₀ hn.ne']
  let U := ({0} : Set (Ambient n))ᶜ
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  have ho' := ho.preimage G.continuous
  have hm : G x ∈ U := sphere_ne hu
  have hs : ContDiffOn ℝ ∞ A.K.innerSupportFun U :=
    fun z hz => (smooth A hz).contDiffWithinAt
  have hc := G.iteratedFDerivWithin_comp_right hs ho.uniqueDiffOn ho'.uniqueDiffOn hm
    (show (m : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen m ho' hm,iteratedFDerivWithin_of_isOpen m ho hm] at hc
  have hd := (smooth A (sphere_ne hu)).comp_continuousLinearMap G
  have hg : ‖G‖ ≤ 2 := by
    unfold G
    rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    exact (inv_le_iff_one_le_mul₀ hn).mpr (by linarith [hx.1])
  rw [he,iteratedFDeriv_const_smul_apply (hd.of_le (by simp)),hc,norm_smul,
    Real.norm_eq_abs,abs_of_pos hn]
  refine mul_le_mul hx.2.le ?_ (norm_nonneg _) (by norm_num)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    mul_le_mul (h ⟨_,hu⟩) (pow_le_pow_left₀ (norm_nonneg G) hg m) (by positivity) hC

private theorem sequence_bound {B : ℕ → Polar.Body n} {m : ℕ} {M : ℝ}
    (h : ∀ᶠ i in atTop, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ m (B i).K.innerSupportFun u.val‖ ≤ M) :
    ∃ C ≥ 0, ∀ i, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ m (B i).K.innerSupportFun u.val‖ ≤ C := by
  have h₀ (i : ℕ) : ∃ c : ℝ, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ m (B i).K.innerSupportFun u.val‖ ≤ c := by
    have hc : ContinuousOn (iteratedFDeriv ℝ m (B i).K.innerSupportFun)
        (sphere (0 : Ambient n) 1) :=
      fun x hx => ((smooth _ (sphere_ne hx)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨c,hc'⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
    exact ⟨c,fun u => hc' _ u.prop⟩
  choose c hc using h₀
  classical
  let p (i : ℕ) := ∀ u : Sphere n, ‖iteratedFDeriv ℝ m (B i).K.innerSupportFun u.val‖ ≤ M
  let a (i : ℕ) := if p i then M else c i
  have hb : IsBoundedUnder (· ≤ ·) atTop a := by
    refine ⟨M,?_⟩
    change ∀ᶠ i in atTop, a i ≤ M
    exact h.mono fun i hi => (ite_eq_left (show p i from hi)).le
  obtain ⟨C,hC⟩ := hb.bddAbove_range
  refine ⟨max C 0,le_max_right _ _,fun i u => ?_⟩
  refine le_trans ?_ ((hC (mem_range_self i)).trans (le_max_left _ _))
  simp only [a]
  split
  · exact ‹p i› u
  · exact hc _ _


private theorem support_limit (h : Tendsto (fun i => (K i).K) l (𝓝 L.K)) (x : Ambient n) :
    Tendsto (fun i => (K i).K.innerSupportFun x) l (𝓝 (L.K.innerSupportFun x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_iff_dist_tendsto_zero.mp h).mul_const ‖x‖
  rw [zero_mul] at ht
  exact squeeze_zero (fun i => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact abs_innerSupportFun_sub_le_dist_mul_norm _ _ _) ht

theorem convergence_of_estimates [l.IsCountablyGenerated]
    (h : Tendsto (fun i => (K i).K) l (𝓝 L.K))
    (hb : ∀ j : ℕ, ∃ M ≥ 0, ∀ᶠ i in l, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (K i).K.innerSupportFun u.val‖ ≤ M) :
    UnifiedFlow.Convergence l (fun i => (K i).K.innerSupportFun) L.K.innerSupportFun := by
  apply convergence_of_jets
  intro t ht u x hu hx hu' m
  refine ⟨fun i => smooth _ (sphere_ne (hu i)),smooth _ (sphere_ne hx),?_⟩
  intro k _
  apply tendsto_of_subseq_tendsto
  intro r hr
  let B (i : ℕ) := K (t (r i))
  have hb' (j : ℕ) : ∃ C ≥ 0, ∀ i, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (B i).K.innerSupportFun u.val‖ ≤ C := by
    obtain ⟨M,_,hM⟩ := hb j
    exact sequence_bound ((ht.comp hr).eventually hM)
  choose C hC hC' using hb'
  let U := {z : Ambient n | ‖z‖ ∈ Ioo (1/2 : ℝ) 2}
  have ho : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hs : sphere (0 : Ambient n) 1 ⊆ U := by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa using hz
    norm_num [U,hz']
  have hd (i : ℕ) : ContDiffOn ℝ ∞ (B i).K.innerSupportFun U := by
    intro z hz
    have hn : 0 < ‖z‖ := by linarith [hz.1]
    exact (smooth _ (norm_ne_zero_iff.mp hn.ne')).contDiffWithinAt
  obtain ⟨A,hA,hsa,hau⟩ := exists_compact_between (isCompact_sphere _ _) ho hs
  obtain ⟨σ,g,hσ,hg,hlim⟩ := Compactness.smooth_subseq
    (f := fun i => (B i).K.innerSupportFun) (B := fun j => 2 * (C j * 2^j))
    ho hA hau hd (fun j i _ hz => on_annulus (hC j) (hC' j i) hz)
  have he : g =ᶠ[𝓝 x] L.K.innerSupportFun := by
    filter_upwards [isOpen_interior.mem_nhds (hsa hx)] with z hz
    have H := (hlim 0).tendsto_at hz
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at H
    have hzg : Tendsto (fun i => (B (σ i)).K.innerSupportFun z) atTop (𝓝 (g z)) := by
      simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
        ((continuousMultilinearCurryFin0 ℝ (Ambient n) ℝ).continuous.tendsto _).comp H
    exact tendsto_nhds_unique hzg ((support_limit h z).comp
      (ht.comp (hr.comp hσ.tendsto_atTop)))
  have hc := (hg.contDiffAt (isOpen_interior.mem_nhds (hsa hx))).continuousAt_iteratedFDeriv
    (k := k) (by simp)
  have hw : Tendsto (u ∘ (r ∘ σ)) atTop (𝓝[interior A] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu'.comp (hr.comp hσ.tendsto_atTop),
      Eventually.of_forall fun i => hsa (hu _)⟩
  have H := (hlim k).tendsto_comp hc.continuousWithinAt hw
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds] at H
  exact ⟨σ,H⟩


/-- Smooth convergence after volume normalization, including the inverse Gauss maps. -/
theorem normalized_smooth_of_estimates [l.IsCountablyGenerated]
    (h : Tendsto (fun i => (K i).K) l (𝓝 L.K))
    (hb : ∀ j : ℕ, ∃ M ≥ 0, ∀ᶠ i in l, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (K i).K.innerSupportFun u.val‖ ≤ M) :
    UnifiedFlow.SmoothLimit l (fun i => normalized (support (K i).K))
      (normalized (support L.K)) := by
  have hv : Tendsto (fun i => V (support (K i).K)) l (𝓝 (V (support L.K))) := by
    change Tendsto (fun i => V (WeakRescale.sh _)) l (𝓝 (V (WeakRescale.sh _)))
    simp only [WeakRescale.volume_eq]
    exact ConvexBody.continuous_volume_real.continuousAt.tendsto.comp h
  have hd : Tendsto (fun i => dilation (support (K i).K)) l (𝓝 (dilation (support L.K))) :=
    (tendsto_const_nhds.div hv (volume_pos L).ne').rpow_const
      (Or.inl (div_pos (ball_pos _) (volume_pos L)).ne')
  have hn : Tendsto (fun i => (normed (K i)).K) l (𝓝 (normed L).K) := hd.smul h
  simp_rw [← normed_support]
  refine smooth_of_convergence (convergence_of_estimates hn ?_)
  intro j
  obtain ⟨M,hM,hM'⟩ := hb j
  have hp := dilation_pos (volume_pos L)
  refine ⟨(dilation (support L.K)+1)*M,by positivity,?_⟩
  filter_upwards [hM',hd.eventually (gt_mem_nhds
    (lt_add_one (dilation (support L.K))))] with i hi hi'
  intro u
  have he : (normed (K i)).K.innerSupportFun =
      dilation (support (K i).K) • (K i).K.innerSupportFun :=
    funext fun _ => scaled_value (K i) _ _
  rw [he,iteratedFDeriv_const_smul_apply ((smooth _ (sphere_ne u.prop)).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (dilation_pos (volume_pos _))]
  exact mul_le_mul (le_of_lt hi') (hi u) (norm_nonneg _) (by positivity)

end GaussFlow.Contract
