module

public import GaussFlow.AndrewsCorrespondence
public import GaussFlow.CircleIntegral

/-! The first moment in the remark on p. 2135 is exactly the obstruction
to solving the inverse problem by a periodic support. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped ContDiff

namespace GaussFlow.AndrewsCorrespondence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000


open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

private theorem periodic_deriv {v : ℝ → ℝ} (h : Function.Periodic v (2 * π)) :
    Function.Periodic (deriv v) (2 * π) := by
  intro t
  rw [← deriv_comp_add_const, show (fun x => v (x + 2 * π)) = v from funext h]

/-- The transformation in Andrews' original time variable. In either
range of `p` the rescaling of (1.2) is positive. -/
theorem signed_flow {T p : ℝ} {w : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (hp : p ≠ 1) (hw : ∀ θ, 0 < w θ) (hws : ContDiff ℝ ∞ w)
    (hwp : Function.Periodic w (2 * π)) (hV : Smooth T V)
    (hper : ∀ s ∈ Ico 0 T, Function.Periodic (V s) (2 * π))
    (hr : ∀ s ∈ Ico 0 T, ∀ θ, 0 < radius (V s) θ)
    (hv : ∀ s ∈ Ico 0 T, ∀ θ, HasDerivWithinAt (fun τ => V τ θ)
      ((if p < 1 then (-1:ℝ) else 1) * (w θ * (1 / radius (V s) θ) ^ (1 / (1 - p))))
      (Ico 0 T) s) :
    let H := fun s θ => w θ * (1 / radius (V s) θ) ^ (1 / (1 - p))
    let c := (if p < 1 then (-1:ℝ) else 1) / (p - 1)
    0 < c ∧ Smooth T H ∧ ∀ s ∈ Ico 0 T,
      Function.Periodic (H s) (2 * π) ∧ ∀ θ, 0 < H s θ ∧
        HasDerivWithinAt (fun τ => H τ θ)
          (c * w θ ^ (p - 1) * H s θ ^ (2 - p) * radius (H s) θ) (Ico 0 T) s := by
  intro H c
  let φ := fun θ => w θ ^ (p - 1)
  have hφ (θ) : 0 < φ θ := Real.rpow_pos_of_pos (hw θ) _
  have hφs : ContDiff ℝ ∞ φ := hws.rpow_const_of_ne fun θ => (hw θ).ne'
  have he : H = transformed p φ V := by
    funext s θ
    dsimp only [H, transformed, speed, ψ, φ]
    rw [← Real.rpow_mul (hw θ).le, one_div (p - 1), mul_inv_cancel₀ (sub_ne_zero.mpr hp),
      Real.rpow_one]
  refine ⟨clock_pos hp, he.symm ▸ transformed_smooth hφ hφs hV hr, ?_⟩
  intro s hs
  constructor
  · intro θ
    dsimp only [H, radius]
    rw [hwp θ, hper s hs θ, periodic_deriv (periodic_deriv (hper s hs)) θ]
  · intro θ
    refine ⟨mul_pos (hw θ) (Real.rpow_pos_of_pos (one_div_pos.mpr (hr s hs θ)) _), ?_⟩
    rw [he]
    apply forward hp hφ hφs hV hr _ hs θ
    intro τ hτ x
    rw [← he]
    exact hv τ hτ x

theorem moment_iff {f : Profile 1} (hc : Continuous f) :
    Moment (f ∘ Circle.u) ↔ (∫ u : Sphere 1, f u • u.val ∂dω 1) = 0 := by
  let M := ∫ u : Sphere 1, f u • u.val ∂dω 1
  have hc' : Continuous (fun u : Sphere 1 => f u • u.val) := hc.smul continuous_subtypeVal
  have hi : Integrable (fun u : Sphere 1 => f u • u.val) (dω 1) :=
    hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (i : Fin 2) :
      (∫ x in (0:ℝ)..2*π, (Circle.u x).val i * f (Circle.u x)) = M i := by
    let P : Ambient 1 →L[ℝ] ℝ := EuclideanSpace.proj i
    have H := Circle.integral (P.continuous.comp hc')
    rw [show (P ∘ fun u : Sphere 1 => f u • u.val) =
        (fun u => P (f u • u.val)) by rfl, P.integral_comp_comm hi] at H
    simpa [P, M, mul_comm] using H
  have he₀ : (∫ x in (0:ℝ)..2*π, cos x * (f ∘ Circle.u) x) = M 0 := he 0
  have he₁ : (∫ x in (0:ℝ)..2*π, sin x * (f ∘ Circle.u) x) = M 1 := he 1
  change Moment _ ↔ M = 0
  rw [Moment, he₀, he₁]
  constructor
  · intro hm
    ext i
    fin_cases i
    · exact hm.1
    · exact hm.2
  · intro heq
    simp [heq]

theorem paper_moment {φ h : Profile 1} {p : ℝ} (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hc : Continuous h) (hh : ∀ u, 0 < h u) :
    Moment (fun θ => R p (φ (Circle.u θ)) (h (Circle.u θ))) ↔
      (∫ u : Sphere 1, (1 / (φ u * h u ^ (1-p))) • u.val ∂dω 1) = 0 := by
  let f : Profile 1 := fun u => R p (φ u) (h u)
  have hf : Continuous f := (hc.rpow_const (fun u => Or.inl (hh u).ne')).div
    hφ (fun u => (hφ₀ u).ne')
  have he (u) : 1 / (φ u * h u ^ (1 - p)) = f u := by
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (hh u).le]
    simp [f, R, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  exact moment_iff hf

/-- Remark after Theorem A3. The first moment of the initial datum
vanishes if and only if (1.2) lifts to the signed curvature flow.
The backward implication uses periodicity at time zero alone. -/
theorem remark {T p : ℝ} {φ : Profile 1} {h : ℝ → Profile 1}
    (hp : p ≠ 1) (hT : 0 < T)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφs : ContDiff ℝ ∞ (φ ∘ Circle.u))
    (hc : Continuous (h 0)) (hh : ∀ s ∈ Ico 0 T, ∀ u, 0 < h s u)
    (hs : Smooth T (fun s => h s ∘ Circle.u))
    (hflow : ∀ s ∈ Ico 0 T, ∀ θ, HasDerivWithinAt (fun τ => h τ (Circle.u θ))
      (φ (Circle.u θ) * h s (Circle.u θ) ^ (2 - p) * radius (h s ∘ Circle.u) θ) (Ico 0 T) s) :
    (∫ u : Sphere 1, (1 / (φ u * h 0 u ^ (1-p))) • u.val ∂dω 1) = 0 ↔
    ∃ V : ℝ → ℝ → ℝ, ∀ s ∈ Ico 0 T,
      ContDiff ℝ ∞ (V s) ∧ Function.Periodic (V s) (2 * π) ∧
      ∀ θ, 0 < radius (V s) θ ∧
        transformed p (φ ∘ Circle.u) V s θ = h s (Circle.u θ) ∧
        HasDerivWithinAt (fun τ => V τ θ)
          ((p - 1) * transformed p (φ ∘ Circle.u) V s θ) (Ico 0 T) s := by
  have hz : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  rw [← paper_moment hφ hφ₀ hc (hh 0 hz)]
  constructor
  · intro hm
    have H := reversal (φ := φ ∘ Circle.u) hp (fun θ => hφ₀ _) hφs
      (Circle.value_periodic φ) hT hs (fun s hs θ => hh s hs _)
      (fun s _ => Circle.value_periodic (h s)) hflow hm
    refine ⟨reconstructed (initial (fun θ => R p (φ (Circle.u θ)) (h 0 (Circle.u θ))))
      (p - 1) (fun s => h s ∘ Circle.u), ?_⟩
    intro s hst
    obtain ⟨hcd, hper, heq⟩ := H.2 s hst
    exact ⟨hcd, hper, fun θ => (heq θ).2⟩
  · rintro ⟨V, hV⟩
    obtain ⟨hs₀, hper, heq⟩ := hV 0 hz
    have he : (fun θ => R p (φ (Circle.u θ)) (h 0 (Circle.u θ))) = radius (V 0) := by
      funext θ
      rw [← (heq θ).2.1]
      exact R_speed hp (hφ₀ _) (heq θ).1
    rw [he]
    exact radius_moment hs₀ hper

end GaussFlow.AndrewsCorrespondence
