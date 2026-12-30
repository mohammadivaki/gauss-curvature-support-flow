import GaussFlow.ActionBasic
import GaussFlow.CircleAngle
import GaussFlow.CircleIntegral
import GaussFlow.AndrewsLimitTest
import UnifiedFlow.WeakStart

/-! # The angular equation and the dissipation

The discrepancy in the stationary equation is bounded by the sum of
the change of the multiplier and the square root of its time derivative.
The lower bound for the support function permits the use of the same
weight as in the volume derivative.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow.Andrews

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

open RadiiFlow.Entropy RadiiFlow.Motion

private theorem weighted_bound {w v : Profile 1} {m e : ℝ} (hw : Continuous w)
    (hw₀ : ∀ u, 0 ≤ w u) (hv : Continuous v) (hm : 0 < m)
    (hmass : (∫ u, w u ∂dω 1) = m)
    (he : 2 * (∫ u, w u * v u ^ 2 ∂dω 1) = m * e) :
    (∫ u, w u * |v u| ∂dω 1) ≤ m * Real.sqrt e := by
  let r := (∫ u, w u * |v u| ∂dω 1) / m
  have hr : r*m = ∫ u, w u * |v u| ∂dω 1 := div_mul_cancel₀ _ hm.ne'
  have hl := (integrable_cont (dω 1) (hw.mul hv.abs)).const_mul (2*r)
  have hc := (integrable_cont (dω 1) hw).const_mul (r^2)
  have hd : Integrable (fun u => w u * v u ^ 2) (dω 1) := integrable_cont _ (hw.mul (hv.pow 2))
  have hi := integral_mono hl (hc.add hd) (fun u => by
    change 2*r*(w u*|v u|) ≤ r^2*w u + w u * v u ^ 2
    have hs := mul_nonneg (hw₀ u) (sq_nonneg (r - |v u|))
    rw [sub_sq,sq_abs] at hs
    linarith only [hs])
  simp only [Pi.add_apply,Pi.mul_apply] at hi
  rw [integral_add hc hd,integral_const_mul,integral_const_mul,hmass,← hr] at hi
  rw [← hr,mul_comm m]
  refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) hm.le
  apply le_of_mul_le_mul_left _ hm
  linarith only [he,hi,mul_nonneg hm.le (sq_nonneg r)]

private theorem discrepancy {p a h g : ℝ} (ha : 0 < a) (hh : a ≤ h) (hg : 0 < g)
    (S c d : ℝ) :
    a * |S - c * h^(p-1)/g| ≤
      h^p/g * |g*h^(1-p)*S-d| + h^p/g * |c-d| := by
  have hh₀ := ha.trans_le hh
  have he : h * (S - c * h^(p-1)/g) = h^p/g * ((g*h^(1-p)*S-d) - (c-d)) := by
    have heq : h^p*h^(1-p) = h := by rw [← Real.rpow_add hh₀,add_sub_cancel,Real.rpow_one]
    rw [Real.rpow_sub_one hh₀.ne']
    field_simp
    linear_combination -S * g * heq
  calc
    _ ≤ h * |S - c * h^(p-1)/g| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ = _ := by
      rw [← abs_of_pos hh₀,← abs_mul,abs_of_pos hh₀,he,abs_mul,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos hh₀ _) hg)]
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _)
        (div_pos (Real.rpow_pos_of_pos hh₀ _) hg).le

variable {p : ℝ} {g : Profile 1} {z : ℝ → Spherical.Space 1}

theorem residual_estimate_of_lower (F : RadiiFlow.Orbit.Evolution one_pos p g z)
    {a : ℝ} (ha : 0 < a) (hlo : ∀ t, 0 ≤ t → ∀ u, a ≤ supp z t u) :
    ∃ M > (0:ℝ), ∀ (c t : ℝ), 0 < t →
      Shooting.residual p c (g ∘ Circle.u) (supp z t ∘ Circle.u) ≤
        M * (|c - Image.eta 1 g z t| + Real.sqrt (deriv (Image.eta 1 g z) t)) := by
  let _ : Nonempty (Sphere 1) := directions_nonempty 1
  have hm := mass_pos (dω 1) F.contφ F.posφ
  refine ⟨mass (dω 1) g / a, div_pos hm ha, fun c t ht => ?_⟩
  let d := Image.eta 1 g z t
  let w (u : Directions 1) := supp z t u ^ p / g u
  let v := relative p g z t
  let Δ (u : Directions 1) := |dens 1 z t u - c * supp z t u ^ (p-1) / g u|
  have hh : Continuous (supp z t) := (Spherical.Space.S 1 (z t)).continuous
  have hd : Continuous (dens 1 z t) := Orbit.density_cont (Orbit.Model 1 one_pos) (z t)
  have hh₀ (u) : 0 < supp z t u := ha.trans_le (hlo t ht.le u)
  have hr (q : ℝ) : Continuous (fun u => supp z t u ^ q) :=
    hh.rpow_const (fun u => Or.inl (hh₀ u).ne')
  have hw : Continuous w := (hr p).div F.contφ (fun u => (F.posφ u).ne')
  have hw₀ (u) : 0 ≤ w u := (div_pos (Real.rpow_pos_of_pos (hh₀ u) p) (F.posφ u)).le
  have hv : Continuous v := ((F.contφ.mul (hr (1-p))).mul hd).sub continuous_const
  have hΔ : Continuous Δ :=
    (hd.sub ((continuous_const.mul (hr (p-1))).div F.contφ (fun u => (F.posφ u).ne'))).abs
  have hmass : (∫ u, w u ∂dω 1) = mass (dω 1) g := F.conserved ht.le
  have hE := weighted_bound hw hw₀ hv hm hmass (derivative_eta F ht)
  have he : Shooting.residual p c (g ∘ Circle.u) (supp z t ∘ Circle.u) =
      ∫ u, Δ u ∂dω 1 := by
    rw [← Circle.integral hΔ,Shooting.residual]
    have hden : HasDensity 1 (supp z t) (dens 1 z t) := (F.motion _ ht.le).1
    simp only [Function.comp_apply,Circle.ode hden]
    rfl
  have hi : Integrable (fun u => w u * |v u|) (dω 1) := integrable_cont _ (hw.mul hv.abs)
  have hj : Integrable (fun u => w u * |c-d|) (dω 1) :=
    (integrable_cont _ hw).mul_const _
  have h := integral_mono ((integrable_cont (dω 1) hΔ).const_mul a) (hi.add hj)
    (fun u => discrepancy (p:=p) ha (hlo t ht.le u) (F.posφ u) (dens 1 z t u) c d)
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,integral_const_mul,integral_mul_const |c-d|,hmass] at h
  rw [he,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a,mul_add,
    add_comm (mass (dω 1) g * |c - Image.eta 1 g z t|)]
  exact h.trans (add_le_add hE le_rfl)

theorem residual_estimate {φ s : Ambient 1 → ℝ} {Z : Surface 1}
    (F : Start one_pos p φ s Z z) (c : ℝ) :
    ∃ M > (0:ℝ), ∀ t : ℝ, 0 < t →
      Shooting.residual p c (restrictSphere φ ∘ Circle.u) (supp z t ∘ Circle.u) ≤
        M * (|c - Image.eta 1 (restrictSphere φ) z t| +
          Real.sqrt (deriv (Image.eta 1 (restrictSphere φ) z) t)) := by
  obtain ⟨a,_,ha,hlo⟩ := F.bounds
  obtain ⟨M,hM,h⟩ := residual_estimate_of_lower F.started.evolution ha
    (fun t ht u => (hlo t ht u).1)
  exact ⟨M,hM,h c⟩

end GaussFlow.Andrews
