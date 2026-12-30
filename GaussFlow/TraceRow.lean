module

public import GaussFlow.TraceMaximum

/-!
# Evolution of the polar trace at a spatial maximum

The coefficient is the negative (n+1)-st power of the polar support.
We carry out (4.3) and (4.4) together by completing the square in the
two logarithmic derivatives. The term from the second derivative of
the radial factor cancels the zeroth order part of the density.
-/
@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open GuanMa GuanMa.Parallel Pinching
variable {n : ℕ} (B : Body n) (u : Directions n) (i : Fin n)
  {w : Ambient n → ℝ}

def Law (w : Ambient n → ℝ) :=
  (fun x => -w x * (B.s x)^(n+1) * σ B u n x) =ᶠ[𝓝 u.val]
    (fun x => ‖x‖^((n+1)+1))

theorem row (h : Hom B.s) (hs : B.Strict) (hw : ContDiffAt ℝ ∞ w u.val)
    (hw₀ : w u.val < 0) (hl : Law B u w) :
    dd w u.val (direction B u i) (direction B u i) ≤
      (-w u.val) * (J B u i + B.radii u i * (((n:ℝ)+1) / B.s u.val -
        invSum (B.radii u))) := by
  let v := direction B u i
  have hp := B.positive u
  have hσ : 0 < σ B u n u.val := by
    rw [σ_initial B u n h,sigma]
    simpa using pk_pos (le_refl n) (hs u)
  have he := L_congr v hl
  have hh : -w u.val ≠ 0 := neg_ne_zero.mpr hw₀.ne
  rw [L_mul v (hw.neg.mul ((B.smooth u).pow _)) (σ_c B u n)
       (mul_ne_zero hh (pow_ne_zero _ hp.ne')) hσ.ne',
      L_mul v hw.neg ((B.smooth u).pow _) hh (pow_ne_zero _ hp.ne'),
      L_neg v hw hw₀.ne,L_pow v (B.smooth u) hp.ne',
      L_pow v (norm_c u) (by simp)] at he
  have hN : L (fun x : Ambient n => ‖x‖) u.val v = 1 := by
    simp [L,v,dd_norm,d_norm]
  have hB : L B.s u.val v ≤ B.radii u i / B.s u.val := by
    have hu : dd B.s u.val v v = B.radii u i := by
      simpa [H,R,diag,v] using H_initial B u i i h
    rw [L,hu]
    exact sub_le_self _ (sq_nonneg _)
  have hd := (eq_4_1 B u i h hs).trans (sub_le_self _ (by positivity))
  simp only [hN,Nat.cast_succ,div_eq_mul_inv] at he hB ⊢
  refine (square_bound v hw₀).trans (mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr hw₀.le))
  change -L w u.val v ≤ _
  dsimp only [v] at *
  linarith only [he,hd,mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (n:ℝ)+1)]

theorem reaction (h : Hom B.s) (hs : B.Strict) (hw : ContDiffAt ℝ ∞ w u.val)
    (hw₀ : w u.val < 0) (hl : Law B u w)
    (hm : ∀ v, total (B.radii v) ≤ total (B.radii u)) :
    (∑ i, dd w u.val (direction B u i) (direction B u i)) ≤
      (-w u.val) * (total (B.radii u) * (((n:ℝ)+1) / B.s u.val - invSum (B.radii u))) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => row B u i h hs hw hw₀ hl).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_left (elliptic B u h hs hm))
    (neg_nonneg.mpr hw₀.le)

end GaussFlow.Trace
