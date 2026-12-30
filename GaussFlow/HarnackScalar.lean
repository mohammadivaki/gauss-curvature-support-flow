import GaussFlow.TraceTime

/-! # The reaction term in the Harnack estimate

At a spatial minimum of Q the second time variation yields a sum
of squares with n+1 copies of the logarithmic support derivative
and n derivatives of the principal entries. The dimension is n+1.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


def alpha (n : ℕ) : ℝ := (n:ℝ) / ((n:ℝ)+1)

theorem alpha_nonneg (n : ℕ) : 0 ≤ alpha n := by unfold alpha; positivity

theorem alpha_pos {n : ℕ} (hn : 0 < n) : 0 < alpha n := by unfold alpha; positivity

theorem alpha_lt_one (n : ℕ) : alpha n < 1 := by
  rw [alpha,div_lt_one (by positivity)]
  linarith

variable {n : ℕ} {t Q V x : ℝ}

/-- Without sign assumptions, the weighted Cauchy--Schwarz inequality
uses all 2n+1 terms. -/
theorem reaction_without_sign {y : Fin n → ℝ} (h : Q + ((n:ℝ)+1)*x + (∑ i, y i) = 0)
    (hv : Q^2 + (((n:ℝ)+1)*x^2 + ∑ i, (y i)^2) ≤ V) :
    Q^2 ≤ ((2*(n:ℝ)+1) / (2*(n:ℝ)+2)) * V := by
  let d := 2*(n:ℝ)+1
  have hc : 0 ≤ ∑ i, (d * y i + Q)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ i, (d*y i+Q)^2) = d^2 * (∑ i, (y i)^2) +
      (2*d*Q) * (∑ i, y i) + n*Q^2 := by
    simp only [Finset.mul_sum]
    rw [show (n:ℝ)*Q^2 = ∑ _ : Fin n, Q^2 by simp,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs] at hc
  have hd : 0 < d := by unfold d; positivity
  have hst : Q^2 ≤ d * (((n:ℝ)+1)*x^2 + ∑ i, (y i)^2) := by
    apply le_of_mul_le_mul_left _ hd
    have hh := congrArg (fun z : ℝ => 2 * d * Q * z) h
    dsimp [d] at hh hc ⊢
    linarith only [hc,hh,mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (sq_nonneg ((2*(n:ℝ)+1)*x+Q))]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left hv hd.le
  unfold d at he hst
  linarith only [hst, he]

/-- At a negative minimum of the logarithmic speed derivative, contraction
implies that the sum of the n logarithmic radius derivatives is at least
`-Q`. Applying the Cauchy--Schwarz inequality to these n terms gives the
limiting exponent of [27, Lemma 15], equal to 1/2 in [29, Lemma 6.1]. -/
theorem reaction {y : Fin n → ℝ} (hQ : Q < 0) (hx : x < 0)
    (h : Q + ((n:ℝ)+1)*x + (∑ i, y i) = 0)
    (hv : Q^2 + (((n:ℝ)+1)*x^2 + ∑ i, (y i)^2) ≤ V) :
    Q^2 ≤ alpha n * V := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hn' : 0 ≤ (n:ℝ)+1 := by positivity
  have hs : -Q ≤ ∑ i, y i := by
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos hn' hx.le]
  have hc : Q^2 ≤ (n:ℝ) * ∑ i, (y i)^2 := by
    calc
      Q^2 = (-Q)^2 := (neg_sq Q).symm
      _ ≤ (∑ i, y i)^2 := pow_le_pow_left₀ (neg_nonneg.mpr hQ.le) hs 2
      _ ≤ (n:ℝ) * ∑ i, (y i)^2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y))
  have hd : Q^2 + (∑ i, (y i)^2) ≤ V := by
    linarith only [hv, mul_nonneg hn' (sq_nonneg x)]
  rw [alpha, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hc, mul_le_mul_of_nonneg_left hd hn]

/-- At a local minimum the first derivative vanishes and the second
derivative is nonnegative. Adapted from
ChristoffelMinkowski.WeakLimit.second_nonneg. -/
theorem second_nonneg {f d : ℝ → ℝ} (hm : IsLocalMin f t)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt f (d s) s) (hdd : HasDerivAt d V t) :
    d t = 0 ∧ 0 ≤ V := by
  have hd₀ := hm.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨hd₀,?_⟩
  by_contra! h
  have hneg : ∀ᶠ s in 𝓝[>] t, HasDerivAt f (d s) s ∧ d s < 0 ∧ f t ≤ f s := by
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (hdd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually_lt_const h,
      (show ∀ᶠ s in 𝓝 t, f t ≤ f s from hm).filter_mono nhdsWithin_le_nhds]
      with s hs hst hds hfs
    rw [slope_def_field,hd₀,sub_zero] at hds
    rw [div_lt_iff₀ (sub_pos.mpr (show t < s from hst)),zero_mul] at hds
    exact ⟨hs,hds,hfs⟩
  obtain ⟨r, hr, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hneg
  have hcont : ContinuousOn f (Icc t r) := by
    intro s hs
    rcases hs.1.eq_or_lt with he | hlt
    · subst s
      exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hI ⟨hlt, hs.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d hr hcont
    (fun _ hs => (hI (Ioo_subset_Ioc_self hs)).1)
  have hcn := (hI (Ioo_subset_Ioc_self hc)).2.1
  rw [he] at hcn
  exact hcn.not_ge (div_nonneg (sub_nonneg.mpr (hI ⟨hr,le_rfl⟩).2.2)
    (sub_nonneg.mpr hr.le))

theorem log_derivative {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f (g t) t) (hg : HasDerivAt g b t)
    (h : 0 < f t) (ha : b ≤ Q * g t) (he : a = g t / f t) :
    ∃ c : ℝ, HasDerivAt (fun s => g s / f s) c t ∧ c ≤ Q*a - a^2 := by
  refine ⟨_,hg.div hf h.ne',?_⟩
  rw [he]
  have hh := mul_le_mul_of_nonneg_right ha h.le
  field_simp
  linarith only [hh]

end GaussFlow.Harnack

