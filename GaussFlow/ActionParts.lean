module

public import GaussFlow.ActionVariation

/-!
# Integration of the variation over one period

For periodic data the endpoint term in U cancels the contribution of
the initial velocity. The remaining endpoint and integral both contain
the error in the integrated differential equation.
-/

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

theorem J_parts (q : Y) (y : X) :
    total (q * H y + J q * y.2) = J q right * H y right := by
  let v : ℝ → ℝ := fun t => y.1 + prim y.2 t
  have du := dprim q
  have dv (t : ℝ) : HasDerivAt v (ext y.2 t) t := (dprim y.2 t).const_add y.1
  have cu : Continuous (prim q) := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (a:=0) (b:=period)
    cu.continuousOn cv.continuousOn (fun t _ => du t) (fun t _ => dv t)
    ((cont q).intervalIntegrable ..) ((cont y.2).intervalIntegrable ..)
  rw [show prim q 0 = 0 from J_left q,zero_mul,sub_zero] at h
  rw [total_apply]
  refine Eq.trans ?_ (show _ = J q right * H y right from h.trans (by rw [H_apply]; rfl))
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le pos.le] at ht
  simp only [ext,projIcc_of_mem _ ht,add_apply,mul_apply,H_apply,J_apply,v]

theorem total_K_mul (a : ℝ) (y : X) :
    total (K a * y.2) = a * (H y right - y.1) := by
  have he : K a * y.2 = a • y.2 := by ext t; simp [K_apply]
  rw [he,map_smul,smul_eq_mul,H_apply,add_sub_cancel_left]
  rfl

theorem variation_parts (q : Y) (x y : X) (hv : x.2 left = x.2 right) :
    total (-(q * H y) - x.2 * y.2) + x.2 left * (H y right - y.1) =
      let e := x.2 - J q - K (x.2 left)
      e right * H y right - total (e * y.2) := by
  have h := J_parts q y
  rw [map_add] at h
  dsimp only
  rw [sub_apply,sub_apply,K_apply,← hv,sub_mul _ _ y.2,sub_mul _ _ y.2,map_sub,map_neg,map_sub,map_sub,
    total_K_mul]
  linarith only [h]

theorem variation_error (g : Y) (p : ℝ) {x : X} (hx : ∀ t, 0 < H x t)
    (hp : H x right = x.1) (hv : x.2 left = x.2 right) (y : X) :
    fderiv ℝ (U g p) x y =
      let e := x.2 - J (g * nemytskii (fun s : ℝ => s^(p-1)) (H x) - H x) - K (x.2 left)
      e right * H y right - total (e * y.2) := by
  rw [variation_U g p hx hp y]
  exact variation_parts _ _ _ hv

end GaussFlow.Shooting
