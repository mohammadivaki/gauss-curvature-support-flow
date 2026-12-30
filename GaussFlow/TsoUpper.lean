module

public import GaussFlow.TsoComparison

/-! # The upper Gauss curvature bound in Lemma 4.2 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

variable {n : ℕ} {a b p t T : ℝ} {H S : ℝ → Profile n}

variable {φ : Profile n}

open Tso

/-- The initial minimum depends only on the initial support and the
parameters. In particular it is independent of the final time. -/
private theorem Tso.initial (p b : ℝ) (φ H₀ : Profile n) :
    ∃ m > 0, ∀ (H S : ℝ → Profile n) (v : Sphere n), H 0 = H₀ →
      HasDensity n (H 0) (S 0) → 0 < quotient p b φ H S 0 v →
      (∀ u, quotient p b φ H S 0 v ≤ quotient p b φ H S 0 u) →
      quotient p b φ H S 0 v = m := by
  by_cases h : ∃ (G R : ℝ → Profile n) (w : Sphere n), G 0 = H₀ ∧
      HasDensity n (G 0) (R 0) ∧ 0 < quotient p b φ G R 0 w ∧
      ∀ u, quotient p b φ G R 0 w ≤ quotient p b φ G R 0 u
  · obtain ⟨G,R,w,hG,hR,hp,hmin⟩ := h
    refine ⟨_,hp,?_⟩
    intro H S v hH hS _ hm
    have hh := hH.trans hG.symm
    rw [hh] at hS
    have hq (u) : quotient p b φ H S 0 u = quotient p b φ G R 0 u := by
      rw [quotient,hh,hS.unique hR,quotient]
    exact le_antisymm ((hm w).trans_eq (hq w)) ((hmin v).trans_eq (hq v).symm)
  exact ⟨1,one_pos,fun H S v hH hS hp hm => (h ⟨H,S,v,hH,hS,hp,hm⟩).elim⟩

/-- Lemma 4.2. The constants c and d depend only on the support bounds,
the exponent, the dimension and the weight. Here m is the initial minimum
of Tso's quotient and d(cT + 1/m) is the upper bound for the curvature. -/
theorem lemma_4_2 (hn : 0 < n) (p : ℝ) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ c > 0, ∃ d > 0, ∀ H₀ : Profile n, ∃ m > 0,
      ∀ {T : ℝ} {H S : ℝ → Profile n}, 0 < T →
      ExpandsOn n p φ (Icc 0 T) H S → Local.SmoothOn T H →
      H 0 = H₀ → (∀ t ∈ Icc 0 T, ∀ u, H t u ∈ Icc a b) →
      (∃ v, quotient p b φ H S 0 v = m ∧ ∀ u, m ≤ quotient p b φ H S 0 u) ∧
      0 < d * (c*T + 1/m) ∧
      ∀ t ∈ Icc 0 T, ∀ u, 1 / (c*T + 1/m) ≤ 1 / (c*t + 1/m) ∧
        1 / (c*t + 1/m) ≤ quotient p b φ H S t u ∧
        (S t u)⁻¹ ≤ d * (c*T + 1/m) := by
  have hb := ha.trans_le hab
  obtain ⟨_,Q,_,hQ,hq⟩ := Estimates.weight_bounds (2-p) ha hab hφ hφ₀
  let c := Lower.loss n p a b
  have hc : 0 < c := loss_pos hn p ha hb
  refine ⟨c,hc,Q/b,div_pos hQ hb,fun H₀ => ?_⟩
  obtain ⟨m,hm,hi⟩ := Tso.initial p b φ H₀
  refine ⟨m,hm,?_⟩
  intro T H S hT hf hs h₀ hh
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  obtain ⟨v,hv,he⟩ := comparison hn hT hf hs hφ hφ₀ ha hh
  have heq := hi H S v h₀ (hf _ hz).1 (pos hf hφ₀ hz (hh _ hz _).2) hv
  rw [heq] at hv
  simp_rw [heq] at he
  refine ⟨⟨v,heq,hv⟩,by positivity,?_⟩
  intro t ht u
  have h₁ : 1 / (c*T + 1/m) ≤ 1 / (c*t + 1/m) :=
    one_div_le_one_div_of_le
      (add_pos_of_nonneg_of_pos (mul_nonneg hc.le ht.1) (by positivity))
      (add_le_add_left (mul_le_mul_of_nonneg_left ht.2 hc.le) _)
  refine ⟨h₁,he _ ht u,?_⟩
  have hH := (hh t ht u).2
  have hS := (hf _ ht).1.pos le_rfl u
  have hp : 0 < c*T + 1/m := by positivity
  have hh' := (div_le_div_iff₀ hp (show 0 < 2*b-H t u by linarith)).mp (h₁.trans (he _ ht u))
  rw [one_mul] at hh'
  have hu := (hq u _ (hh t ht u)).2
  have hle : b ≤ Q * S t u * (c*T + 1/m) := by
    refine (show b ≤ 2*b-H t u by linarith).trans (hh'.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hS.le) hp.le
  rw [div_mul_eq_mul_div,inv_eq_one_div,div_le_div_iff₀ hS hb,one_mul,mul_right_comm]
  exact hle

end GaussFlow
