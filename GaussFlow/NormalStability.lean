import GaussFlow.Stability
import GaussFlow.CompactSmoothFrame
import GaussFlow.DissipationLimit
import GaussFlow.Trap
import GaussFlow.RoundTransfer

/-! # The linearization argument on p. 2157

The comparison estimates on a fixed time interval put the transformed
solution in the neighbourhood where the linearization controls the
deficit. Its integral controls the displacement. This keeps the solution
in one fixed frame and gives convergence to a single ellipsoid. -/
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



include F U H hf he in
theorem full_of_round (hr :
    ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      Tendsto (fun i => linearImage (T i).toLinearMap (C (s i))) atTop
        (𝓝 (unitBall (n+1)))) :
    ∃ B : Polar.Body n, IsEllipsoid B.K ∧ Tendsto C atTop (𝓝 B.K) ∧
      SmoothLimit atTop (fun t : ℝ => normalized (Contract.support (C t)))
        (normalized (Contract.support B.K)) := by
  obtain ⟨b,x,y,hb⟩ := choose_balls (negative (n:=n))
  obtain ⟨η,M,d,hη,hη',hx,hy,hM,hd,h⟩ := stability P F U H hf he hb
  obtain ⟨T,hT,ht⟩ := trap_of_round F hr hη hη' hM hd h
  obtain ⟨α,hα⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and ht)
  have hg : ∀ᶠ β : ℝ in atTop, 1 - E C β ≤ M * deriv (E C) β := by
    filter_upwards [eventually_ge_atTop (α+d)] with β hβ
    exact h T hT α β (hα _ le_rfl).1 hβ fun t ht => (hα t ht.1).2
  have hw : ∀ᶠ t : ℝ in atTop, ∀ u, height T C t u ∈ Icc x y ∧
      height T C t u ∈ Icc (1/2) 2 := by
    filter_upwards [ht] with t ht u
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ht u)
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨B,hB,hlim⟩ := Dissipation.convergence F T hT
    (hw.mono fun _ hw u => (hw u).2) ⟨M,hM,hg⟩
  have hder := all_orders P F U H T hT hf he hb
    (hw.mono fun _ hw u => ⟨(hw u).1,(hw u).2.1⟩)
  exact ⟨B,hB,hlim,Contract.smooth_original F T hder hlim⟩

include F U H hf he in
theorem full :
    ∃ B : Polar.Body n, IsEllipsoid B.K ∧ Tendsto C atTop (𝓝 B.K) ∧
      SmoothLimit atTop (fun t : ℝ => normalized (Contract.support (C t)))
        (normalized (Contract.support B.K)) :=
  full_of_round P F U H hf he (round_from_smooth P F U H hf he)

end GaussFlow.Window
