import GaussFlow.VolterraInverse
import GaussFlow.ActionAnalytic

/-! # Reduction of the stationary planar equation to its two initial data -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace GaussFlow.Shooting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open PaperLib.ContinuousMap (nemytskii analyticAt_nemytskii hasFDerivAt_nemytskii)

def A (g : Y) (p : ℝ) (x : X) :=
  x - (ContinuousLinearMap.inr ℝ ℝ Y) (J (g * nemytskii (fun s : ℝ => s^(p-1)) (H x) - H x))

theorem analytic_power (r : ℝ) {s : ℝ} (hs : 0 < s) :
    AnalyticAt ℝ (fun y : ℝ => y^r) s := by
  have ha : AnalyticAt ℝ (fun y => Real.exp (Real.log y * r)) s :=
    analyticAt_rexp.comp ((analyticAt_log hs).mul analyticAt_const)
  refine ha.congr ?_
  filter_upwards [Ioi_mem_nhds hs] with y hy
  exact (Real.rpow_def_of_pos hy r).symm

theorem analytic_A (g : Y) (p : ℝ) {x : X} (hx : ∀ t, 0 < H x t) :
    AnalyticAt ℝ (A g p) x := by
  have hh := H.analyticAt x
  have hn := (analyticAt_nemytskii (fun t => analytic_power (p-1) (hx t))).comp hh
  have hi := (J.analyticAt _).comp (((analyticAt_const (v := g)).mul hn).sub hh)
  exact analyticAt_id.sub (((ContinuousLinearMap.inr ℝ ℝ Y).analyticAt _).comp hi)

theorem invertible_A (g : Y) (p : ℝ) {x : X} (hx : ∀ t, 0 < H x t) :
    (fderiv ℝ (A g p) x).IsInvertible := by
  let d := nemytskii (deriv (fun s : ℝ => s^(p-1))) (H x)
  have hh := H.hasFDerivAt (x := x)
  have hn := (hasFDerivAt_nemytskii (fun t => analytic_power (p-1) (hx t))).comp x hh
  have hi := J.hasFDerivAt.comp x ((hn.const_mul g).sub hh)
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub
    ((ContinuousLinearMap.inr ℝ ℝ Y).hasFDerivAt.comp x hi)).fderiv
  apply invertible (g * d - 1)
  intro y
  have h := congrArg (fun L : X →L[ℝ] X => L y) hd
  change fderiv ℝ (A g p) x y = y - (0,J (g * (d * H y) - H y)) at h
  rw [h,sub_mul,one_mul,mul_assoc]
  exact Prod.ext (sub_zero _) rfl

abbrev Pair := EuclideanSpace ℝ (Fin 2)

def P : X →L[ℝ] Pair :=
  let L : (Fin 2 → ℝ) →L[ℝ] Pair :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  L.comp (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ Y,
    (ContinuousMap.evalCLM ℝ left).comp (ContinuousLinearMap.snd ℝ ℝ Y)])

def B : Pair →L[ℝ] X :=
  (EuclideanSpace.proj 0).prod (K.comp (EuclideanSpace.proj 1))

theorem error_norm (g : Y) (p : ℝ) (x : X) :
    ‖A g p x - B (P x)‖ =
      ‖x.2 - J (g * nemytskii (fun s : ℝ => s^(p-1)) (H x) - H x) - K (x.2 left)‖ := by
  rw [Prod.norm_def]
  change max ‖x.1 - 0 - x.1‖ ‖x.2 - J (g * nemytskii (fun s : ℝ => s^(p-1)) (H x)
    - H x) - K (x.2 left)‖ = _
  rw [sub_zero,sub_self,norm_zero,max_eq_right (norm_nonneg _)]

end GaussFlow.Shooting
