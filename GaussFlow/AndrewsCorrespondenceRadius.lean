module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The change of speed in the remark after Theorem A3 on p. 2135. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped ContDiff

namespace GaussFlow.AndrewsCorrespondence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000


def radius (h : ℝ → ℝ) (θ : ℝ) : ℝ := deriv (deriv h) θ + h θ

def R (p φ h : ℝ) : ℝ := h ^ (p - 1) / φ

def ψ (p φ : ℝ) : ℝ := φ ^ (1 / (p - 1))

def speed (p φ r : ℝ) : ℝ := ψ p φ * (1 / r) ^ (1 / (1 - p))

variable {p φ h r : ℝ}

theorem R_pos (hφ : 0 < φ) (hh : 0 < h) : 0 < R p φ h :=
  div_pos (Real.rpow_pos_of_pos hh _) hφ

theorem ψ_pow (hp : p ≠ 1) (hφ : 0 < φ) : ψ p φ ^ (p - 1) = φ := by
  rw [ψ, ← Real.rpow_mul hφ.le, one_div, inv_mul_cancel₀ (sub_ne_zero.mpr hp), Real.rpow_one]

private theorem speed_eq (hφ : 0 < φ) (hr : 0 < r) :
    speed p φ r = (φ * r) ^ (1 / (p - 1)) := by
  rw [speed, ψ, one_div r, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    Real.mul_rpow hφ.le hr.le, show -(1 / (1 - p)) = 1 / (p - 1) by
      rw [← div_neg, neg_sub]]

theorem speed_R (hp : p ≠ 1) (hφ : 0 < φ) (hh : 0 < h) :
    ψ p φ * (1 / R p φ h) ^ (1 / (1 - p)) = h := by
  change speed p φ _ = _
  rw [speed_eq hφ (R_pos hφ hh), R, mul_div_cancel₀ _ hφ.ne',
    ← Real.rpow_mul hh.le, one_div, mul_inv_cancel₀ (sub_ne_zero.mpr hp), Real.rpow_one]

theorem R_speed (hp : p ≠ 1) (hφ : 0 < φ) (hr : 0 < r) :
    R p φ (speed p φ r) = r := by
  rw [R, speed_eq hφ hr, ← Real.rpow_mul (mul_pos hφ hr).le, one_div,
    inv_mul_cancel₀ (sub_ne_zero.mpr hp), Real.rpow_one, mul_div_cancel_left₀ _ hφ.ne']

/-- The factor `a` allows both Andrews' original clock and the clock of (1.2). -/
theorem derivative_iff {D : Set ℝ} {t a d : ℝ} {H : ℝ → ℝ} (ht : t ∈ D)
    (hp : p ≠ 1) (hφ : 0 < φ) (hh : ∀ s ∈ D, 0 < H s) :
    HasDerivWithinAt (fun s => R p φ (H s)) (a * d) D t ↔
      HasDerivWithinAt H (a / (p - 1) * φ * H t ^ (2 - p) * d) D t := by
  have ht' := hh t ht
  have hp' := sub_ne_zero.mpr hp
  constructor
  · intro h
    have hg := (h.const_mul φ).rpow_const (p := 1 / (p - 1))
      (Or.inl (mul_pos hφ (R_pos hφ ht')).ne')
    have hid (s) (hs : s ∈ D) : H s = (φ * R p φ (H s)) ^ (1 / (p - 1)) :=
      (speed_R hp hφ (hh s hs)).symm.trans (speed_eq hφ (R_pos hφ (hh s hs)))
    refine (hg.congr hid (hid t ht)).congr_deriv ?_
    dsimp only [R]
    rw [mul_div_cancel₀ _ hφ.ne', ← Real.rpow_mul ht'.le,
      show (p - 1) * (1 / (p - 1) - 1) = 2 - p by field_simp; ring]
    ring
  · intro h
    refine ((h.rpow_const (p := p - 1) (Or.inl ht'.ne')).div_const φ).congr_deriv ?_
    have he : H t ^ (2 - p) * H t ^ (p - 1 - 1) = 1 := by
      rw [← Real.rpow_add ht', show 2 - p + (p - 1 - 1) = 0 by ring, Real.rpow_zero]
    field_simp
    linear_combination a * d * he

theorem flow_iff {D : Set ℝ} {t θ : ℝ} {H : ℝ → ℝ → ℝ} (ht : t ∈ D)
    (hp : p ≠ 1) (hφ : 0 < φ) (hh : ∀ s ∈ D, 0 < H s θ) :
    HasDerivWithinAt (fun s => R p φ (H s θ)) ((p - 1) * radius (H t) θ) D t ↔
      HasDerivWithinAt (fun s => H s θ) (φ * H t θ ^ (2 - p) * radius (H t) θ) D t := by
  simpa only [div_self (sub_ne_zero.mpr hp), one_mul] using
    (derivative_iff (d := radius (H t) θ) (a := p - 1) (H := fun s => H s θ) ht hp hφ hh)

end GaussFlow.AndrewsCorrespondence
