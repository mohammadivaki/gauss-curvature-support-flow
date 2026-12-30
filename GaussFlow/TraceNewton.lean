module

public import GaussFlow.TraceMaximum

/-! # Newton's inequality in (4.2), up to a dimensional factor -/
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

variable {n : ℕ} {r : Fin n → ℝ} {a b d D q s : ℝ}

theorem newton (hr : ∀ i, 0 < r i) :
    total r ≤ (n:ℝ) * (∏ i, r i) * (invSum r)^(n-1) := by
  let S := ∏ i, r i
  have hp : 0 < S := Finset.prod_pos fun i _ => hr i
  have h (i : Fin n) : r i ≤ S * (invSum r)^(n-1) := by
    let s := Finset.univ.erase i
    have hc : s.card = n-1 := by simp [s]
    have he : r i = S * ∏ j ∈ s, (r j)⁻¹ := by
      have hh : S = r i * ∏ j ∈ s, r j :=
        (Finset.mul_prod_erase _ r (Finset.mem_univ _)).symm
      rw [hh,Finset.prod_inv_distrib,mul_assoc,mul_inv_cancel₀ (Finset.prod_pos
        (fun j (_ : j ∈ s) => hr j)).ne',mul_one]
    rw [he,← hc,← Finset.prod_const]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact Finset.prod_le_prod₀ (fun j _ => (inv_pos.mpr (hr j)).le)
      (fun j _ => Finset.single_le_sum (f:=fun k => (r k)⁻¹)
        (fun k _ => (inv_pos.mpr (hr k)).le) (Finset.mem_univ _))
  simpa [total,S,← mul_assoc] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i

def expn (n : ℕ) := ((↑(n-1) : ℝ))⁻¹

theorem expn_pos (hn : 1 < n) : 0 < expn n := inv_pos.mpr (by exact_mod_cast Nat.sub_pos_of_lt hn)

theorem eq_4_2 (hn : 1 < n) (hr : ∀ i, 0 < r i) (hd : 0 < D) (hD : (∏ i, r i) ≤ D) :
    (total r)^(expn n) / ((n:ℝ)*D)^(expn n) ≤ invSum r := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hi : 0 ≤ invSum r := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hr i)).le
  have ht : 0 ≤ total r := Finset.sum_nonneg fun i _ => (hr i).le
  have he := (newton hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD hn'.le) (pow_nonneg hi _))
  rw [div_le_iff₀ (by positivity),mul_comm]
  have h₁ := Real.rpow_le_rpow ht he (expn_pos hn).le
  rw [Real.mul_rpow (by positivity) (by positivity),expn,← Real.rpow_natCast_mul hi,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'),Real.rpow_one] at h₁
  exact h₁

end GaussFlow.Trace
