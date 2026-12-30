module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The planar estimate at the first contact in Lemma 9.2

Write ρ = |F|, r = 1/K, g = ∂θ h and L = ∂θ log φ. At a first contact
we divide lengths by ρ. The term in 1/r dominates the terms of lower order
when r/ρ is small. This is the last inequality on p. 2161.
-/

@[expose] public section
noncomputable section

open Set

namespace GaussFlow.Planar

set_option maxHeartbeats 850000

variable {γ M p h r g L ρ R V η U W G : ℝ}

def threshold (γ M p : ℝ) : ℝ :=
  1 + |2-p|/γ + |3-p| *(1+2+(|M|+|2-p|/γ)) + |(3-p)*(1-p)|

theorem threshold_ge (hγ : 0 < γ) (M p : ℝ) : 1 ≤ threshold γ M p := by
  unfold threshold
  apply le_add_of_le_of_nonneg _ (abs_nonneg _)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

/-- The factor |(3-p)(1-p)| is needed for arbitrary p in the plane. -/
private theorem reaction_unit (hγ : 0 < γ) (hh : h ∈ Icc γ 1)
    (hg : |g| ≤ 1) (hL : |L| ≤ M) (hr : 0 < r) (hr' : r ≤ (threshold γ M p)⁻¹) :
    0 ≤ (2-p)/h + r⁻¹ +
      (3-p)*(r - 2*h - g*(L + (2-p)*(g/h))) + (3-p)*(1-p)*r*g^2 := by
  have hh₀ := hγ.trans_le hh.1
  have hA := threshold_ge hγ M p
  have hA₀ := zero_lt_one.trans_le hA
  have h₁ := hr'.trans (inv_le_one_of_one_le₀ hA)
  have hc : threshold γ M p ≤ r⁻¹ := (le_inv_comm₀ hA₀ hr).mpr hr'
  have ha : |(2-p)/h| ≤ |2-p|/γ := by
    rw [abs_div,abs_of_pos hh₀]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hγ hh.1
  have hd : |g*(L + (2-p)*(g/h))| ≤ |M|+|2-p|/γ := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hg).trans
      ((abs_add_le ..).trans (add_le_add (hL.trans (le_abs_self _)) ?_))
    rw [show (2-p)*(g/h) = (2-p)/h*g by ring,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg).trans ha
  have hb : |(3-p)*(r - 2*h - g*(L + (2-p)*(g/h)))| ≤
      |3-p| *(1+2+(|M|+|2-p|/γ)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ hd)) (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add (by rwa [abs_of_pos hr]) ?_)
    rw [abs_of_pos (by positivity)]
    linarith only [hh.2]
  have he : |(3-p)*(1-p)*r*g^2| ≤ |(3-p)*(1-p)| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg g),abs_mul _ r,abs_of_pos hr]
    have hg' := pow_le_pow_left₀ (abs_nonneg g) hg 2
    rw [sq_abs,one_pow] at hg'
    exact (mul_le_of_le_one_right (by positivity) hg').trans
      (mul_le_of_le_one_right (abs_nonneg _) h₁)
  unfold threshold at hc
  linarith only [hc,(abs_le.mp ha).1,(abs_le.mp hb).1,(abs_le.mp he).1]

theorem reaction (hγ : 0 < γ) (hρ : 0 < ρ) (hh : h/ρ ∈ Icc γ 1)
    (hg : |g| ≤ ρ) (hL : |L| ≤ M) (hr : 0 < r) (hr' : r/ρ ≤ (threshold γ M p)⁻¹)
    (hR : ρ^2 = R) (hG : G = g*(L + (2-p)*(g/h))) :
    0 ≤ (2-p)/h + r⁻¹ + (3-p)/R*(r - 2*h - G) + (3-p)*(1-p)*r*g^2/R^2 := by
  have hh₀ := (div_pos_iff_of_pos_right hρ).mp (hγ.trans_le hh.1)
  have hg' : |g/ρ| ≤ 1 := by rw [abs_div,abs_of_pos hρ]; exact (div_le_one hρ).mpr hg
  have H := reaction_unit hγ hh hg' hL (div_pos hr hρ) hr'
  apply nonneg_of_mul_nonneg_right _ hρ
  convert H using 1
  rw [← hR,hG]
  field_simp

/-- At the spatial minimum of log V − ((3−p)/2) log(R/2), the
first derivatives agree and the second derivatives are ordered. -/
theorem derivative_nonneg (hV : 0 < V) (hR : 0 < R) (hr : 0 < r) (hh : 0 < h)
    (hs : (3-p)/2*(W/(R/2) - (r*g/(R/2))^2) ≤
      U/V - ((3-p)/2*(r*g/(R/2)))^2)
    (hc : 0 ≤ (2-p)/h + r⁻¹ + (3-p)/R*(r - 2*h - G) + (3-p)*(1-p)*r*g^2/R^2) :
    0 ≤ (V*(U*r⁻¹) + (2-p)*V^2/h + V^2*r⁻¹ - (3-p)*η*V)/V -
      (3-p)/2*((V*(W*r⁻¹) + 2*h*V - η*R + V*G - V*(r^2*r⁻¹))/(R/2)) := by
  have H := add_nonneg (mul_nonneg hV.le hc)
    (mul_nonneg (div_pos hV hr).le (sub_nonneg.mpr hs))
  convert H using 1
  field_simp
  ring

/-- The degree of φ h^(2-p) r is 3-p. -/
theorem speed_ratio {φ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) :
    (φ*h^(2-p)*r)/ρ^(3-p) = φ*(h/ρ)^(2-p)*(r/ρ) := by
  rw [Real.div_rpow hh.le hρ.le,show 3-p = (2-p)+1 by ring,Real.rpow_add_one hρ.ne']
  ring

end GaussFlow.Planar
