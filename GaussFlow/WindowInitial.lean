import GaussFlow.RoundSequence
import GaussFlow.Escape
import GaussFlow.RoundSlab

/-! # The initial data of the comparison intervals in §8.2 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

open CurvatureImageIterations (linearImage unitBall supportOnSphere_unitBall
  supportOnSphere_eq_innerSupportFun)
open RadiiFlow.Parabolic

variable {hn : 0 < n} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    (F : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (U : Unscale n (Critical.index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u)


theorem uniform {J : ℕ → ConvexBody (Ambient n)}
    (hj : Tendsto J atTop (𝓝 (unitBall (n+1)))) :
    AtBall 1 (fun i u => (J i).innerSupportFun u.val) := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hj ε hε] with i hi u
  rw [← WeakRescale.metric] at hi
  have hh := (ContinuousMap.dist_apply_le_dist u).trans_lt hi
  have he : (unitBall (n+1)).innerSupportFun u.val = 1 :=
    (supportOnSphere_eq_innerSupportFun _ u).symm.trans (supportOnSphere_unitBall u)
  rw [Real.dist_eq] at hh
  change |(J i).innerSupportFun u.val - (unitBall (n+1)).innerSupportFun u.val| < ε at hh
  rwa [he] at hh

def frame (T : Ambient n ≃ₗ[ℝ] Ambient n) (J : ConvexBody (Ambient n)) : Profile n :=
  fun u => (linearImage T.toLinearMap J).innerSupportFun u.val

include F U H in
theorem frame_value (T : Ambient n ≃ₗ[ℝ] Ambient n) (ht : t ∈ D) (u : Directions n) :
    (Transform.family T P).h t u = a (r t) * frame T (C (r t)) u := by
  have hr : r t ∈ r '' D := ⟨t,ht,rfl⟩
  rw [U.range] at hr
  have he : (P.B t).K = a (r t) • C (r t) := by
    apply dist_eq_zero.mp
    rw [← WeakRescale.metric]
    apply dist_eq_zero.mpr
    ext v
    change P.h t v = (a (r t) • C (r t)).innerSupportFun v.val
    rw [H _ ht,stretched,innerSupportFun_eq_supportFun_toDual,
      supportFun_smul_eq_mul_of_nonneg (U.pos _).le,← innerSupportFun_eq_supportFun_toDual,
      F.support _ hr]
  change (linearImage T.toLinearMap (P.B t).K).innerSupportFun u.val = _
  rw [he]
  have hs : linearImage T.toLinearMap (a (r t) • C (r t)) =
      a (r t) • linearImage T.toLinearMap (C (r t)) := by
    apply ConvexBody.ext
    rw [CurvatureImageIterations.coe_linearImage,ConvexBody.coe_smul,ConvexBody.coe_smul,
      CurvatureImageIterations.coe_linearImage]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨T y,⟨y,hy,rfl⟩,(map_smul T _ _).symm⟩
    rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨a (r t) • y,⟨y,hy,rfl⟩,map_smul T _ _⟩
  rw [hs,innerSupportFun_eq_supportFun_toDual,supportFun_smul_eq_mul_of_nonneg
    (U.pos _).le,← innerSupportFun_eq_supportFun_toDual]
  rfl

end GaussFlow.Window
