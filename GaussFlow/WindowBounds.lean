import GaussFlow.WindowClock
import GaussFlow.HarnackInterior

/-! # The estimates on the rescaled comparison intervals -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

open CurvatureImageIterations (linearImage unitBall supportOnSphere_unitBall
  supportOnSphere_eq_innerSupportFun)
open RadiiFlow.Parabolic

variable {hn : 0 < n} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    (F : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (U : Unscale n (Critical.index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u)


open Dissipation

variable (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (he : Escapes P) {x y : ℝ} (hb : separated (exponent n) b x y)



include F U H hT hf he hb

theorem estimates (ht : t ∈ D)
    (hi : ∀ u, height T C (r t) u ∈ Icc x y) :
    let Q := rescaled n P T t a r U.pos
    let J := after D t ((a (r t))⁻¹ ^ (-exponent n))
    Lifetime J ∧ ExpandsOn n (Critical.index n) (Critical.one n) J Q.h Q.S ∧
    Icc 0 b ⊆ J ∧ (∀ v ∈ Icc 0 b, ∀ u, Q.h v u ∈ Icc x (radius (exponent n) y 1 b)) ∧
      (∀ u, Q.h (b/8) u ≤ radius (exponent n) y 1 (b/8)) ∧
      (∀ u, radius (exponent n) x 1 (b/4) ≤ Q.h (b/4) u) := by
  let Q := rescaled n P T t a r U.pos
  have hc := inv_pos.mpr (U.pos (r t))
  have hd := Real.rpow_pos_of_pos hc (-exponent n)
  have hl := domain hd U.domain ht
  have hg := expand (Transform.family T P) hc t (Transform.expands T P hT hf)
  have hu := late (Transform.family T P) U.domain (moved P T he) ht hd hc
  refine ⟨hl,hg,pinched Q hl hu hg hb ?_⟩
  intro u
  rw [show Q.h 0 u = _ from at_zero P F U H T ht u]
  exact hi u

omit hT in
theorem interior_estimates (j : ℕ) :
    ∃ M ≥ 0, ∀ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 → ∀ t ∈ D, (∀ u, height T C (r t) u ∈ Icc x y) →
      shifted a r n b t ∈ D ∧ ∀ u : Sphere n,
        ‖iteratedFDeriv ℝ j ((rescaled n P T t a r U.pos).B b).K.innerSupportFun u.val‖ ≤ M := by
  have hy : 0 < y := zero_lt_one.trans hb.2.2.2.1
  have hr := radius_pos hy hb.2.2.2.2.1
  have hp := radius_pos hy (period _ negative hb.2.2.2.2.1 (show b/8 ≤ b by linarith [hb.1]))
  obtain ⟨M,hM,h⟩ := Harnack.higher hn hb.2.1 hr hb.1 hp hb.2.2.2.2.2 j
  refine ⟨M,hM,?_⟩
  intro T hT t ht hi
  obtain ⟨hD,hg,hs,h₁,h₂,h₃⟩ := estimates P F U H T hT hf he hb ht hi
  exact ⟨(hs ⟨hb.1.le,le_rfl⟩).2,h (rescaled n P T t a r U.pos) hD hg hs h₁ h₂ h₃ b
    ⟨by linarith [hb.1],le_rfl⟩⟩

theorem duration {v : ℝ} (ht : t ∈ D) (hv : v ∈ D) (htv : t < v)
    (hi : ∀ u, height T C (r t) u ∈ Icc x y)
    (hl : ∀ u, 1/2 ≤ height T C (r v) u)
    (h : 2 * radius (exponent n) y 1 b / E C 0 ≤ r v - r t) :
    shifted a r n b t ≤ v := by
  by_contra! h'
  let d := (a (r t))⁻¹ ^ (-exponent n)
  have hd : 0 < d := Real.rpow_pos_of_pos (inv_pos.mpr (U.pos _)) _
  let w := (v-t)/d
  have hw : w ∈ Icc 0 b := by
    refine ⟨div_nonneg (sub_nonneg.mpr htv.le) hd.le,(div_le_iff₀ hd).mpr ?_⟩
    change v < t+d*b at h'
    linarith
  have hw' : shifted a r n w t = v := by
    change t+d*((v-t)/d) = v
    field_simp;ring
  obtain ⟨u⟩ := directions_nonempty n
  have hb' := ((estimates P F U H T hT hf he hb ht hi).2.2.2.1 w hw u).2
  rw [value P F U H T (show shifted a r n w t ∈ D by rwa [hw']),hw'] at hb'
  have hg := longer F U (nonneg_time U ht) (U.mono ht hv htv)
  have h₀ := (div_le_iff₀ (positive F le_rfl)).mp h
  have h₁ := mul_le_mul_of_nonneg_left (hl u)
    (mul_pos (inv_pos.mpr (U.pos (r t))) (U.pos (r v))).le
  linarith only [h₁,h₀,hg,hb']

end GaussFlow.Window
