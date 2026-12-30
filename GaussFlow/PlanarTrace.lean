module

public import GaussFlow.PlanarReaction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

/-! # The trace estimate at the first contact in Lemma 9.2

In ambient dimension n+1 the second order term in the estimate is
controlled by the trace when p ≤ n+1. We keep ρ = |F| in the estimate.
-/

@[expose] public section
noncomputable section

open Set

namespace GaussFlow.Contact

set_option maxHeartbeats 850000

variable {γ M p h ρ R V G k T : ℝ} {n : ℕ}

def bound (γ M p k : ℝ) : ℝ :=
  1 + |2-p|/γ + |2+k-p| * ((k+1)+k*(|M|+|2-p|/γ))

theorem bound_pos (hγ : 0 < γ) (M p : ℝ) (hk : 0 < k) : 0 < bound γ M p k := by
  unfold bound
  positivity

theorem drift_upper {g L : Fin n → ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (hh : h/ρ ∈ Icc γ 1) (hg : ∀ i, |g i| ≤ ρ) (hL : ∀ i, |L i| ≤ M)
    (hG : G = ∑ i, g i * (L i + (2-p)*(g i/h))) :
    G ≤ (n:ℝ) * (|M|+|2-p|/γ)*ρ := by
  have hh' := (le_div_iff₀ hρ).mp hh.1
  have hpos := (mul_pos hγ hρ).trans_le hh'
  have hu (i : Fin n) : |g i / h| ≤ 1/γ := by
    rw [abs_div,abs_of_pos hpos,div_le_div_iff₀ hpos hγ,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (hg i) hγ.le).trans hh'
  have hi (i) : g i * (L i + (2-p)*(g i/h)) ≤ ρ * (|M|+|2-p|/γ) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hg _) ?_ (abs_nonneg _) hρ.le
    refine (abs_add_le ..).trans (add_le_add ((hL i).trans (le_abs_self _)) ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)).trans_eq (by ring)
  rw [hG]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem reaction (hγ : 0 < γ) (hρ : 0 < ρ) (hk : 0 < k)
    (hp : p ≤ k+1) (hh : h/ρ ∈ Icc γ 1) (hR : ρ^2 = R)
    (hd : G ≤ k*(|M|+|2-p|/γ)*ρ) (hT : bound γ M p k / ρ < T) :
    0 ≤ (2-p)/h + T - (2+k-p)/R*((k+1)*h+G) := by
  have hlo := (le_div_iff₀ hρ).mp hh.1
  have hhi := (div_le_one hρ).mp hh.2
  have hh₀ := (mul_pos hγ hρ).trans_le hlo
  have hb : 0 ≤ 2+k-p := by linarith only [hp]
  have hu : -(|2-p|/(γ*ρ)) ≤ (2-p)/h := by
    refine (neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hγ hρ) hlo)).trans ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le _) hh₀.le
  have hw : (2+k-p)/R*((k+1)*h+G) ≤ (2+k-p)/ρ*((k+1)+k*(|M|+|2-p|/γ)) := by
    rw [← hR]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ k+1)) hd)
      (div_nonneg hb (sq_nonneg _))).trans_eq ?_
    field_simp
  rw [bound,abs_of_nonneg hb] at hT
  have h : 0 < 1 / ρ := by positivity
  rw [add_div,add_div,show |2-p|/γ/ρ = |2-p|/(γ*ρ) by ring,
    show (2+k-p)*((k+1)+k*(|M|+|2-p|/γ))/ρ =
      (2+k-p)/ρ*((k+1)+k*(|M|+|2-p|/γ)) by ring] at hT
  linarith only [hu,hw,hT,h]

def cut (γ M p : ℝ) (n : ℕ) :=
  min (Planar.threshold γ M p)⁻¹ ((bound γ M p n / (n:ℝ))⁻¹ ^ n)

theorem cut_pos (hγ : 0 < γ) (M p : ℝ) (hn : 0 < n) : 0 < cut γ M p n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact lt_min (inv_pos.mpr (zero_lt_one.trans_le (Planar.threshold_ge hγ M p)))
    (pow_pos (inv_pos.mpr (div_pos (bound_pos hγ _ _ hn') hn')) _)

theorem density_large {A σ : ℝ} (hn : 0 < n) (hA : 0 < A) (hρ : 0 < ρ)
    (hσ : (A / ρ / (n:ℝ))⁻¹ ^ n ≤ σ) :
    (A / (n:ℝ))⁻¹ ^ n ≤ σ / ρ ^ n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ (pow_pos hρ _),← mul_pow]
  exact le_trans (le_of_eq (congrArg (· ^ n)
    (show (A / (n:ℝ))⁻¹ * ρ = (A / ρ / (n:ℝ))⁻¹ by field_simp))) hσ

theorem speed_ratio {φ σ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (n : ℕ) :
    (φ*h^(2-p)*σ)/ρ^(2+(n:ℝ)-p) = φ*(h/ρ)^(2-p)*(σ/ρ^n) := by
  rw [Real.div_rpow hh.le hρ.le,show 2+(n:ℝ)-p = (2-p)+n by ring,
    Real.rpow_add hρ,Real.rpow_natCast]
  ring

theorem ratio_log (β : ℝ) (hV : 0 < V) (hρ : 0 < ρ) (hR : ρ^2 = R) :
    Real.log V - (β/2)*Real.log (R/2) =
      Real.log (V / ρ^β) + β/2 * Real.log 2 := by
  rw [← hR,Real.log_div (by positivity) (by norm_num),Real.log_pow,
    Real.log_div hV.ne' (by positivity),Real.log_rpow hρ]
  push_cast
  ring

theorem density_small {q φ σ : ℝ} (hn : 0 < n) (hγ : 0 < γ) (hq : 0 < q)
    (hh : 0 < h) (hσ : 0 < σ) (hρ : 0 < ρ) (hR : ρ^2 = R) (hV : 0 < V)
    (he : V = φ*h^(2-p)*σ) (hw : q ≤ φ*(h/ρ)^(2-p))
    (hχ : Real.log V - ((2+(n:ℝ)-p)/2)*Real.log (R/2) <
      Real.log (q * cut γ M p n) + (2+(n:ℝ)-p)/2 * Real.log 2) :
    σ/ρ^n < cut γ M p n := by
  have ha := cut_pos hγ M p hn
  rw [ratio_log _ hV hρ hR,add_lt_add_iff_right,
    Real.log_lt_log_iff (by positivity) (by positivity),he,speed_ratio hh hρ n] at hχ
  exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hw (by positivity)).trans_lt hχ) hq.le

theorem barrier_log {I : ℝ} (β : ℝ) (hV : 0 < V) (hρ : 0 < ρ) (hR : ρ^2 = R)
    (hχ : I ≤ Real.log V - β/2 * Real.log (R/2)) :
    ρ^β < Real.exp (1-I+β/2*Real.log 2) * V := by
  rw [ratio_log β hV hρ hR,Real.log_div hV.ne' (by positivity)] at hχ
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' hV.ne', Real.log_exp]
  linarith only [hχ]

end GaussFlow.Contact
