import GaussFlow.InnerOuter
import GaussFlow.Affine

/-! # The rescaled flow cannot stay bounded up to its maximal time -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

open Transform

theorem height_inverse (T : Ambient n ≃ₗ[ℝ] Ambient n) (A : Body n) (u : Directions n) :
    (body T.symm (body T A)).h u = A.h u := by
  change (image T.symm (body T A)).innerSupportFun u.val = _
  rw [Transform.support,Function.comp_apply]
  change (image T A).innerSupportFun (transpose T.symm u.val) = _
  rw [Transform.support,Function.comp_apply]
  exact congrArg A.K.innerSupportFun (Affine.adjoint_inverse T u.val)

theorem moved (T : Ambient n ≃ₗ[ℝ] Ambient n) (he : Escapes P) :
    Escapes (family T P) := by
  intro M
  obtain ⟨s,hs,u,h⟩ := he (‖transpose T.symm‖ * max M 0)
  change _ < (P.B s).h u at h
  rw [← height_inverse T, height] at h
  refine ⟨s,hs,direction T.symm u,?_⟩
  apply lt_of_not_ge
  intro h'
  apply h.not_ge
  refine mul_le_mul ?_ (h'.trans (le_max_left M 0))
    ((body T (P.B s)).h_pos _).le (norm_nonneg _)
  simpa only [show ‖u.val‖ = 1 by simp,mul_one] using
    (transpose T.symm).le_opNorm u.val

theorem late (hD : Lifetime D) (he : Escapes P) (ht : t ∈ D)
    {d : ℝ} (hd : 0 < d) (hc : 0 < c) : Escapes (dilate P t d hc) := by
  have hh := (continuous P).1.mono (prod_mono_left (hD.slab ht).2)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hh
  intro R
  obtain ⟨s,hs,u,hu⟩ := he (max M (R/c))
  obtain ⟨hm,hr⟩ := max_lt_iff.mp hu
  have hts : t ≤ s := by
    by_contra! h
    exact hm.not_ge ((Real.le_norm_self _).trans (hM (s,u) ⟨⟨(hD.slab hs).1,h.le⟩,mem_univ _⟩))
  have hs' : t+d*((s-t)/d) = s := by field_simp;ring
  refine ⟨(s-t)/d,⟨div_nonneg (sub_nonneg.mpr hts) hd.le,by rwa [hs']⟩,u,?_⟩
  rw [dilate_h,hs',mul_comm]
  exact (div_lt_iff₀ hc).mp hr

end GaussFlow.Window
