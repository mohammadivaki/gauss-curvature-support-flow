import GaussFlow.TraceBody
import GaussFlow.Covariance

/-! # The trace evolution on the polar family, pp. 2144–2145 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open UnifiedFlow GuanMa GuanMa.Parallel Pinching Continuation
variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t T : ℝ} (u : Directions n) 

def F (t : ℝ) (u : Directions n) := sumR (P.B t).dual u

theorem time (ht : t ∈ interior D) :
    HasDerivAt (fun s => F P s u)
      (∑ i, dd (P.w t) u.val (direction (model (P.B t).dual) u i)
        (direction (model (P.B t).dual) u i)) t := by
  let e := basis (model (P.B t).dual) u
  have he : (fun s => F P s u) = (fun s => ∑ i, Polar.Body.entries e (P.b s) i i) :=
    funext fun s => (entries (P.B s).dual u e).symm
  rw [he]
  exact HasDerivAt.fun_sum fun i _ => P.entries_time ht e i i

variable (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
include hf

theorem speed_eq (ht : t ∈ interior D) :
    -P.w t u.val = ((P.star t u)^(n+1)*P.density t u)⁻¹ := by
  have hp : 0 < P.star t u := (P.B t).dual.h_pos u
  rw [P.velocity hf ht u hp,Polar.Family.Θ,Polar.Body.psi_eq,
    show (n:ℝ)+1+Critical.index n = 0 by unfold Critical.index; push_cast; ring,
    Real.rpow_zero,show Critical.one n _ = 1 from rfl,one_mul,
    neg_mul,neg_neg,div_mul_cancel₀ _ (sub_pos.mpr hp).ne',← div_mul_eq_div_div,one_div]
  rfl

theorem law (ht : t ∈ interior D) :
    Law (model (P.B t).dual) u (P.w t) := by
  let A := (P.B t).dual
  let B := model A
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (P.B t).dim
  filter_upwards [regular_near u] with y hy
  let v : Directions n := ⟨_,unit_mem hy.1⟩
  have hw : P.w t y = ‖y‖ * P.w t v.val := by
    have hh := P.w_homogeneous ht v (norm_pos_iff.mpr hy.1)
    rw [show ‖y‖ • v.val = y from smul_inv_smul₀ (norm_ne_zero_iff.mpr hy.1) _] at hh
    exact hh
  have hb : B.s y = ‖y‖ * P.star t v := by
    rw [← show B.s v.val = P.star t v from congrFun (support A) v.val,
      ← (hom A).hom _ (norm_nonneg _),show ‖y‖ • v.val = y from
        smul_inv_smul₀ (norm_ne_zero_iff.mpr hy.1) _]
  have hσ : EvolutionTensor.σ B u n y = P.density t v := by
    rw [← show sigma n (B.radii v) = P.density t v from density A v,
      EvolutionTensor.σ,sigma,(EvolutionTensor.principal B u hy.1 (hom A) hy.2).matrixPk_eq]
  change -P.w t y * (B.s y)^(n+1) * EvolutionTensor.σ B u n y = _
  rw [hw,hb,hσ,← mul_neg,speed_eq P v hf ht,mul_pow,pow_succ _ (n+1)]
  have hs : 0 < P.star t v := A.h_pos v
  have hd : 0 < P.density t v := A.S_pos v
  field_simp

theorem differential (ht : t ∈ interior D) (hm : ∀ v, F P t v ≤ F P t u) :
    ∃ V, HasDerivAt (fun s => F P s u) V t ∧
      V ≤ ((P.star t u)^(n+1)*P.density t u)⁻¹ * (F P t u *
        (((n:ℝ)+1) / P.star t u - invSum ((model (P.B t).dual).radii u))) := by
  have hw : P.w t u.val < 0 := by
    have hs : 0 < P.star t u := (P.B t).dual.h_pos u
    have hd : 0 < P.density t u := (P.B t).dual.S_pos u
    rw [← neg_pos,speed_eq P u hf ht]
    positivity
  have he := reaction _ u (hom (P.B t).dual) (strict _) (P.smooth_w ht u) hw (law P u hf ht) hm
  rw [speed_eq P u hf ht,support] at he
  exact ⟨_,time P u ht,he⟩

end GaussFlow.Trace
