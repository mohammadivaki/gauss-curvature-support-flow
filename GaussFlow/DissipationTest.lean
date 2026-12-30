import GaussFlow.DissipationFrame

/-! # The evolution of a fixed test function on the sphere

The support function is differentiated in the uniform norm before
integration. Pulling back the direction and multiplying by its length
are bounded linear operations on continuous functions.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open UnifiedFlow
open GaussFlow.Critical (one index)

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n} {t : ℝ}
    (P : Image.Family hn (index n) (one n) z C L)
    (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)

def test (T : Ambient n ≃ₗ[ℝ] Ambient n) (C : ℝ → ConvexBody (Ambient n)) (w : Profile n)
    (t : ℝ) := mean (fun u => w u * height T C t u)

theorem height_continuous : Continuous (height T C t) :=
  Convex.continuous_innerSupportFun_sphere _

theorem direction_continuous : Continuous (Transform.direction T) := by
  have hc : Continuous (fun u : Directions n => Transform.transpose T u.val) :=
    (Transform.transpose T).continuous.comp continuous_subtypeVal
  exact ((hc.norm.inv₀ (fun u => (Transform.length_pos T u).ne')).smul hc).subtype_mk _

include P hT

theorem rate_continuous (ht : 0 ≤ t) : Continuous (rate T C t) := by
  have he : rate T C t = rho z t ∘ Transform.direction T := funext (rate_eq P T hT ht)
  rw [he]
  exact (rho_continuous hn).comp (direction_continuous T)

theorem test_derivative (ht : 0 < t) {w : Profile n} (hw : Continuous w) :
    HasDerivAt (test T C w)
      (mean (fun u => w u * (height T C t u * (rate T C t u - E C t)))) t := by
  let d : ContinuousMap (Directions n) (Directions n) :=
    ⟨Transform.direction T,direction_continuous T⟩
  let m : ContinuousMap (Directions n) ℝ :=
    ⟨fun u => w u * ‖Transform.transpose T u.val‖,
    hw.mul ((Transform.transpose T).continuous.comp continuous_subtypeVal).norm⟩
  have hm : t ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici,mem_Ioi]
  have hz := (P.flow.diff.differentiableAt (isOpen_interior.mem_nhds hm)).hasDerivAt
  have hs := (Spherical.Space.S n).hasFDerivAt.comp_hasDerivAt (f:=z) t hz
  have hd := (ContinuousMap.compCLM ℝ ℝ d).hasFDerivAt.comp_hasDerivAt t hs
  have hmul := (hasDerivAt_const t m).mul hd
  rw [zero_mul,zero_add] at hmul
  have hf := ((integrate (dω n)).hasFDerivAt.comp_hasDerivAt t hmul).div_const
    ((dω n).real univ)
  have he (v : Directions n) :
      Spherical.Space.S n (deriv z t) v = supp z t v * (rho z t v - E C t) :=
    ((ContinuousMap.evalCLM (M:=ℝ) ℝ v).hasFDerivAt.comp_hasDerivAt t hs).unique
      (support_derivative P ht v)
  apply HasDerivAt.congr_of_eventuallyEq (hf.congr_deriv ?_)
  · filter_upwards [Ici_mem_nhds ht] with s hst
    change mean (fun u => w u * height T C s u) =
      mean (fun u => w u * ‖Transform.transpose T u.val‖ * supp z s (Transform.direction T u))
    simp_rw [height_eq P T hst,mul_assoc]
  · change mean (fun u => w u * ‖Transform.transpose T u.val‖ *
        Spherical.Space.S n (deriv z t) (Transform.direction T u)) = _
    simp_rw [he,height_eq P T ht.le,rate_eq P T hT ht.le,mul_assoc]

end GaussFlow.Dissipation
