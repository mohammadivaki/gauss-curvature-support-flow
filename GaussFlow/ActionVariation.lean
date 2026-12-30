module

public import GaussFlow.ActionAnalytic

/-! # The first variation of the action -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
open PaperLib.ContinuousMap (nemytskii analyticAt_nemytskii hasFDerivAt_nemytskii)

namespace GaussFlow.Shooting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

theorem variation_U (g : Y) (p : ℝ) {x : X} (hx : ∀ t, 0 < H x t)
    (hp : H x right = x.1) (y : X) :
    fderiv ℝ (U g p) x y =
      total (-((g * nemytskii (fun s : ℝ => s^(p-1)) (H x) - H x) * H y) - x.2 * y.2) +
      x.2 left * (H y right - y.1) := by
  let f := nemytskii (fun s : ℝ => s^(p-1)) (H x)
  have hh := H.hasFDerivAt (x := x)
  have hv := (ContinuousLinearMap.snd ℝ ℝ Y).hasFDerivAt (x := x)
  have ha := (ContinuousLinearMap.fst ℝ ℝ Y).hasFDerivAt (x := x)
  have ht := ((derivative_nemytskii_G p hx).comp x hh).const_mul g
  have hf := ((hh.mul hh).sub (hv.mul hv)).mul_const (K (1/2))
  have he := total.hasFDerivAt.comp x (hf.sub ht)
  have hl := (ContinuousMap.evalCLM ℝ left).hasFDerivAt.comp x hv
  have hr := (ContinuousMap.evalCLM ℝ right).hasFDerivAt.comp x hh
  have hd := (he.add (hl.mul (hr.sub ha))).fderiv
  have h := congrArg (fun L : X →L[ℝ] ℝ => L y) hd
  change fderiv ℝ (U g p) x y =
    total (K (1/2) * ((H x * H y + H x * H y) - (x.2 * y.2 + x.2 * y.2)) -
      g * (f * H y)) +
    (x.2 left * (H y right - y.1) + (H x right - x.1) * y.2 left) at h
  rw [h,hp,sub_self,zero_mul,add_zero]
  congr 2
  ext t
  simp only [sub_apply,mul_apply,add_apply,neg_apply,K_apply,f]
  ring

end GaussFlow.Shooting
