import GaussFlow.TransformDensity

/-! # Equivariance of (1.2) at the critical exponent -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
open CurvatureImageIterations (linearImage coe_linearImage supportFn supportFn_eq_innerSupportFun)
namespace GaussFlow.Transform
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} (T : Ambient n ≃ₗ[ℝ] Ambient n) (A : Body n)
    {x : Ambient n} (u : Directions n) 

variable {D : Set ℝ} (P : Polar.Family n D)

def family : Polar.Family n D where
  B := fun t => body T (P.B t)
  F := fun t x => ‖transpose T x‖ * P.F t (Continuation.unit (transpose T x))
  agrees := by
    intro t ht
    funext y
    change _ = (image T (P.B t)).innerSupportFun y
    rw [support,Function.comp_apply,P.agrees t ht]
    by_cases h : y = 0
    · simp [h,innerSupportFun_zero]
    rw [← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),Continuation.unit,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr (nonzero T h))]
  smooth := by
    intro t ht v
    have hc : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient n => transpose T z.2) (t,v.val) :=
      (transpose T).contDiff.contDiffAt.comp _ contDiffAt_snd
    have hn := nonzero T (EvolutionTensor.unit_ne v)
    have h := (Continuation.unit_smooth hn).comp (t,v.val) hc
    let Y := fun z : ℝ × Ambient n => (z.1,Continuation.unit (transpose T z.2))
    have hY : ContDiffAt ℝ ∞ Y (t,v.val) := contDiffAt_fst.prodMk h
    have hg : ContDiffAt ℝ ∞ P.F.uncurry (Y (t,v.val)) := P.smooth t ht (direction T v)
    exact (hc.norm ℝ hn).mul (hg.comp (t,v.val) hY)

theorem speed_eq :
    RadiiFlow.speed (Critical.index n) 1 (A.h u) (A.S u) =
      A.h u * (A.h u ^ (n+2) * A.S u) := by
  rw [RadiiFlow.speed,show 2 - Critical.index n = ((↑((n+2)+1)):ℝ) by
    unfold Critical.index; push_cast; ring,Real.rpow_natCast,pow_succ]
  ring

theorem expands (hd : LinearMap.det T.toLinearMap = 1)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S) :
    ExpandsOn n (Critical.index n) (Critical.one n) D (family T P).h (family T P).S := by
  intro t ht
  refine ⟨(body T (P.B t)).density,fun v => ⟨(body T (P.B t)).h_pos v,?_⟩⟩
  have he : (fun s => (family T P).h s v) =
      (fun s => ‖transpose T v.val‖ * P.h s (direction T v)) :=
    funext fun s => height T (P.B s) v
  rw [he]
  refine (((hf t ht).2 (direction T v)).2.const_mul _).congr_deriv ?_
  change _ * RadiiFlow.speed _ 1 ((P.B t).h _) ((P.B t).S _) =
    RadiiFlow.speed _ 1 ((body T (P.B t)).h _) ((body T (P.B t)).S _)
  rw [speed_eq,speed_eq,centroaffine T (P.B t) v hd,height,mul_assoc]

end GaussFlow.Transform
