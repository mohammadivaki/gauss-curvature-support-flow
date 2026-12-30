module

public import GaussFlow.TsoPolar
public import UnifiedFlow.Lemma6
public import RadiiFlow.Path

/-!
# Tso's quotient in Lemma 4.2

The differential inequality on p. 2143 is evaluated at a spatial minimum
of the quotient. Its reciprocal attains a spatial maximum there.
-/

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

namespace Tso

variable {φ : Profile n}

/-- The speed divided by the gap between 2b and the support. -/
def quotient (p b : ℝ) (φ : Profile n) (H S : ℝ → Profile n) (t : ℝ) (u : Sphere n) :=
  speed p (φ u) (H t u) (S t u) / (2*b - H t u)

theorem pos (hf : ExpandsOn n p φ (Icc 0 T) H S)
    (hφ₀ : ∀ u, 0 < φ u) (ht : t ∈ Icc 0 T) {u : Sphere n} (hu : H t u ≤ b) :
    0 < quotient p b φ H S t u := by
  have hh := ((hf t ht).2 u).1
  exact div_pos (mul_pos (mul_pos (hφ₀ _) (Real.rpow_pos_of_pos hh _))
    ((hf t ht).1.pos le_rfl _)) (by linarith)

theorem loss_pos (hn : 0 < n) (p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < Lower.loss n p a b := by
  unfold Lower.loss
  positivity

/-- Smoothness in space and time suffices to differentiate in the C² norm.
The density of the lifted path is the original density. -/
theorem lift (hn : 0 < n) (hT : 0 < T)
    (hf : ExpandsOn n p φ (Icc 0 T) H S) (hs : Local.SmoothOn T H) :
    ∃ z : ℝ → Spherical.Space n, ContinuousOn z (Ico 0 T) ∧ DifferentiableOn ℝ z (Ioo 0 T) ∧
      ExpandsOn n p φ (Ico 0 T) (supp z) (dens n z) ∧
      (∀ s ∈ Ico 0 T, supp z s = H s) ∧
      ∀ (b s : ℝ), s ∈ Ico 0 T → ∀ u, Lower.J p b φ z (s,u) = (quotient p b φ H S s u)⁻¹ := by
  obtain ⟨z,hc,hd,he⟩ := Local.SmoothOn.path hT hs
  rw [interior_Ico] at hd
  have hh (s) (hz : s ∈ Ico 0 T) : supp z s = H s := he _ hz
  have hdens (s) (hz : s ∈ Ico 0 T) : dens n z s = S s := by
    have hg := Entropy.prescribed_density (hf _ (Ico_subset_Icc_self hz)).1 le_rfl
    rw [← hh s hz] at hg
    let A := Spherical.Space.model n n hn
    have heq : ⇑(Spherical.Space.P n n (z s)) = fun u => (n.choose n : ℝ) * S s u :=
      A.prescribed _ _ hg
    funext u
    rw [dens,heq]
    simp
  refine ⟨z,hc,hd,?_,hh,?_⟩
  · intro s hz
    rw [hh _ hz,hdens _ hz]
    have hi := Ico_subset_Icc_self hz
    refine ⟨(hf _ hi).1,fun v => ⟨((hf _ hi).2 v).1,?_⟩⟩
    exact (((hf _ hi).2 v).2.mono Ico_subset_Icc_self).congr_of_mem
      (fun r hr => congrFun (hh r hr) v) hz
  intro b s hz u
  change (2*b-supp z s u) / speed p (φ u) (supp z s u) (dens n z s u) = _
  rw [hh s hz,hdens s hz,quotient,inv_div]

/-- At every spatial minimum of q one has ∂ₜq ≥ −cq². -/
theorem differential (hn : 0 < n) (hT : 0 < T)
    (hf : ExpandsOn n p φ (Icc 0 T) H S) (hs : Local.SmoothOn T H)
    (hφ₀ : ∀ u, 0 < φ u) (ha : 0 < a)
    (hh : ∀ t ∈ Icc 0 T, ∀ u, H t u ∈ Icc a b)
    (ht : t ∈ Ioo 0 T) (u : Sphere n)
    (hm : ∀ v, quotient p b φ H S t u ≤ quotient p b φ H S t v) :
    ∃ d, HasDerivAt (fun s => quotient p b φ H S s u) d t ∧
      -Lower.loss n p a b * (quotient p b φ H S t u)^2 ≤ d := by
  obtain ⟨z,_,hd,he,hz,hj⟩ := lift hn hT hf hs
  have h₀ : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
  have h₁ := Ico_subset_Icc_self h₀
  have hq := pos hf hφ₀ h₁ (hh _ h₁ u).2
  have hm' (v : Sphere n) : Lower.J p b φ z (t,v) ≤ Lower.J p b φ z (t,u) := by
    rw [hj _ _ h₀,hj _ _ h₀]
    exact inv_anti₀ hq (hm v)
  obtain ⟨d,hder,h⟩ := Lower.derivative hn he (by rwa [interior_Ico])
    (hd.differentiableAt (isOpen_Ioo.mem_nhds ht)) u hφ₀ ha
    (by rw [hz _ h₀]; exact hh _ h₁ u) hm'
  have hnz : Lower.J p b φ z (t,u) ≠ 0 := by rw [hj _ _ h₀]; exact (inv_pos.mpr hq).ne'
  refine ⟨-d * (quotient p b φ H S t u)^2,?_,mul_le_mul_of_nonneg_right
    (neg_le_neg h) (sq_nonneg _)⟩
  refine ((hder.inv hnz).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [hj _ _ h₀,div_eq_mul_inv,inv_pow,inv_inv]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hst
  change quotient p b φ H S s u = (Lower.J p b φ z (s,u))⁻¹
  rw [hj b s ⟨hst.1.le,hst.2⟩,inv_inv]

end Tso
end GaussFlow
