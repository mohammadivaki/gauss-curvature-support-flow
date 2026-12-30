module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Estimates for the variation of a scalar test along the flow -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {a b k D M : ℝ} {f g : ℝ → ℝ}

private lemma drop (hab : a < b) (F : ℝ → ℝ)
    (h : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivAt F d t ∧ (t ∈ Ioo a b → d ≤ 0)) :
    F b ≤ F a := by
  have hc : ContinuousOn F (Icc a b) := fun t ht =>
    (h t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ F (interior (Icc a b)) := fun t ht =>
    (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  have hn : ∀ t ∈ interior (Icc a b), deriv F t ≤ 0 := by
    intro t ht
    obtain ⟨d,hder,hneg⟩ := h t (interior_subset ht)
    rw [hder.deriv]
    exact hneg (by rwa [interior_Icc] at ht)
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc hd hn
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le

lemma test_short (hab : a < b) (he : g b - g a = D)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t)
    (h : ∀ t ∈ Ioo a b, ∀ r : ℝ, 0 < r →
      2 * r * deriv g t ≤ r^2 * D + k * deriv f t) :
    D ≤ k * (b-a) * (f b - f a) := by
  have hp := sub_pos.mpr hab
  let r := (b-a)⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  have hdrop := drop hab (fun t => 2*r*g t - r^2*D*t - k*f t) (by
    intro t ht
    refine ⟨_, (((hg t ht).hasDerivAt.const_mul (2*r)).sub
        ((hasDerivAt_id' t).const_mul (r^2*D))).sub ((hf t ht).hasDerivAt.const_mul k), ?_⟩
    intro hi
    linarith only [h t hi r hr])
  have hd : 2*r*D ≤ r^2*D*(b-a) + k*(f b - f a) := by
    linarith only [hdrop, congrArg (fun x => 2*r*x) he]
  have hi : r * (b-a) = 1 := inv_mul_cancel₀ hp.ne'
  have hu : r*D ≤ k*(f b - f a) := by
    linear_combination hd + r * D * hi
  calc
    D = r*D*(b-a) := by rw [mul_right_comm,hi,one_mul]
    _ ≤ _ := by rw [mul_right_comm k]; exact mul_le_mul_of_nonneg_right hu hp.le

private lemma test_sqrt (hab : a < b) (hk : 0 < k) (hD : 0 ≤ D) (he : g b - g a = D)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t)
    (h : ∀ t ∈ Ioo a b, ∀ r : ℝ, 0 < r →
      2 * r * deriv g t ≤ r^2 * D + k * deriv f t)
    (hub : ∀ t ∈ Icc a b, f t ≤ 1) (hM : 0 < M)
    (hgap : ∀ t ∈ Ioo a b, 1 - f t ≤ M * deriv f t)
    (δ : ℝ) (hδ : 0 < δ) :
    D ≤ (δ*M*D + k/δ) * Real.sqrt (1 - f a) := by
  let K := δ*M*D + k/δ
  have hK : 0 < K := by unfold K; positivity
  -- Regularize the square root to include the case of zero deficit.
  have heps (ε : ℝ) (hε : 0 < ε) :
      2*D ≤ 2*K * Real.sqrt (1-f a+ε^2) + δ*ε*D*(b-a) := by
    let u := fun t => Real.sqrt (1-f t+ε^2)
    have hpos (t) (ht : t ∈ Icc a b) : 0 < 1-f t+ε^2 :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hub t ht)) (sq_pos_of_pos hε)
    have hu (t) (ht : t ∈ Icc a b) : 0 < u t := Real.sqrt_pos.mpr (hpos t ht)
    have hdrop := drop hab (fun t => 2*g t + 2*K*u t - δ*ε*D*t) (by
      intro t ht
      have hdu : HasDerivAt u (-deriv f t / (2*u t)) t :=
        (((hf t ht).hasDerivAt.const_sub 1).add_const (ε^2)).sqrt (hpos t ht).ne'
      refine ⟨_, (((hg t ht).hasDerivAt.const_mul 2).add (hdu.const_mul (2*K))).sub
          ((hasDerivAt_id' t).const_mul (δ*ε*D)), ?_⟩
      intro hi
      have hut := hu t ht
      have hepsu : ε ≤ u t := by
        calc
          ε = Real.sqrt (ε^2) := (Real.sqrt_sq hε.le).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sub_nonneg.mpr (hub t ht)))
      have hu2 : u t ^ 2 ≤ M * deriv f t + ε*u t := by
        rw [show u t ^ 2 = 1-f t+ε^2 from Real.sq_sqrt (hpos t ht).le, sq ε]
        exact add_le_add (hgap t hi) (mul_le_mul_of_nonneg_left hepsu hε.le)
      have hr := mul_pos hδ hut
      apply nonpos_of_mul_nonpos_right _ hr
      have hi' : δ*u t * (2*deriv g t + 2*K*(-deriv f t / (2*u t)) - δ*ε*D*1) =
          2*(δ*u t)*deriv g t - k*deriv f t - δ^2*M*D*deriv f t - δ^2*ε*D*u t := by
        unfold K
        field_simp
        ring
      rw [hi']
      linarith only [h t hi (δ*u t) hr, mul_le_mul_of_nonneg_left hu2
        (mul_nonneg (sq_nonneg δ) hD)])
    change 2*D ≤ 2*K*u a + δ*ε*D*(b-a)
    linarith only [hdrop,he,mul_pos (show 0 < 2*K by positivity) (hu b (right_mem_Icc.mpr hab.le))]
  have hc : Continuous (fun ε : ℝ => 2*K * Real.sqrt (1-f a+ε^2) + δ*ε*D*(b-a)) := by
    fun_prop
  have hl := ge_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Ioi 0))
    (eventually_mem_nhdsWithin.mono fun ε hε => heps ε hε)
  change 2 * D ≤ 2*K * Real.sqrt (1-f a+0^2) + δ*0*D*(b-a) at hl
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, zero_mul] at hl
  change D ≤ K * Real.sqrt (1-f a)
  linarith only [hl]

lemma test_uniform (hab : a < b) (hk : 0 < k) (hD : 0 ≤ D) (he : g b - g a = D)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t)
    (h : ∀ t ∈ Ioo a b, ∀ r : ℝ, 0 < r →
      2 * r * deriv g t ≤ r^2 * D + k * deriv f t)
    (hub : ∀ t ∈ Icc a b, f t ≤ 1) (hM : 0 < M)
    (hgap : ∀ t ∈ Ioo a b, 1 - f t ≤ M * deriv f t) :
    D ≤ 4*k*M*(1 - f a) := by
  have hs := test_sqrt hab hk hD he hf hg h hub hM hgap
  rcases (sub_nonneg.mpr (hub a (left_mem_Icc.mpr hab.le))).eq_or_lt with hz | hp
  · simpa only [← hz, Real.sqrt_zero, mul_zero] using hs 1 one_pos
  have hu := Real.sqrt_pos.mpr hp
  have hi := hs (2*M*Real.sqrt (1-f a))⁻¹ (by positivity)
  rw [div_inv_eq_mul,show (2*M*Real.sqrt (1-f a))⁻¹*M*D = D/(2*Real.sqrt (1-f a)) by
    field_simp] at hi
  rw [add_mul,div_mul_eq_mul_div,show D*Real.sqrt (1-f a) / (2*Real.sqrt (1-f a)) = D/2 by
    field_simp,← mul_assoc k, mul_assoc (k * (2*M)), ← sq, Real.sq_sqrt hp.le] at hi
  linarith only [hi]

end GaussFlow.Dissipation
