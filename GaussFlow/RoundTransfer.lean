import GaussFlow.PinchingLimit
import GaussFlow.CriticalPhysical

/-!
# The volume at the comparison times in §8.2

In the entropy normalization, the volume tends to that of the
unit ball. A special linear map preserves the volume. Thus the
dilation in the smooth convergence theorem tends to one.
-/

noncomputable section

open Set Metric Filter Topology ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
open CurvatureImageIterations (linearImage unitBall)
open RadiiFlow.Parabolic
open GaussFlow.Contract (support)

namespace GaussFlow.Window

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D)
    {hn : 0 < n} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    (F : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (U : Unscale n (Critical.index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (he : Escapes P)

theorem remove_normalization {J : ℕ → ConvexBody (Ambient n)} {K : ConvexBody (Ambient n)}
    (hd : Tendsto (fun i => dilation (support (J i))) atTop (𝓝 1))
    (h : SmoothLimit atTop (fun i => normalized (support (J i))) (support K)) :
    Tendsto J atTop (𝓝 K) := by
  have hh := Hausdorff.uniform_of_smooth h.1
  simp only [normalized,Spherical.Space.extend_smul,Contract.extend_support] at hh
  have hu : Tendsto (fun i => normalized (support (J i))) atTop (𝓝 (support K)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh _ (half_pos hε)] with i hi
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [ContinuousMap.dist_le (half_pos hε).le]
    intro u
    rw [dist_comm]
    exact (hi u.val u.prop).le
  have hi := (hd.inv₀ one_ne_zero).smul hu
  rw [inv_one,one_smul] at hi
  have hm : Tendsto (fun i => support (J i)) atTop (𝓝 (support K)) := by
    refine hi.congr' ?_
    filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one)] with i h₀
    exact inv_smul_smul₀ (ne_of_gt h₀) _
  rw [Metric.tendsto_nhds]
  intro ε hε
  simpa only [WeakRescale.metric] using
    (Metric.tendsto_nhds.mp (show Tendsto (fun i => WeakRescale.sh (J i)) atTop
      (𝓝 (WeakRescale.sh K)) from hm) ε hε)

/-- The convergence on p. 2157, in the time variable fixing the polar volume. -/
def SmoothRound (C : ℝ → ConvexBody (Ambient n)) : Prop :=
    ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      Tendsto s atTop atTop ∧ (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => normalized (Contract.support (linearImage (T i).toLinearMap (C (s i)))))
        (Contract.support (unitBall (n+1)))

include F in
theorem remove_round_dilation (hr : SmoothRound C) :
    ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      Tendsto (fun i => linearImage (T i).toLinearMap (C (s i))) atTop
        (𝓝 (unitBall (n+1))) := by
  obtain ⟨τ,T,hτ,hT,h⟩ := hr
  let J (i : ℕ) := linearImage (T i).toLinearMap (C (τ i))
  have hd : Tendsto (fun i => dilation (support (J i))) atTop (𝓝 1) := by
    have H := ((Dissipation.tendsto_one F).comp hτ).inv₀ one_ne_zero
    rw [inv_one] at H
    have H' := H.rpow_const (p := ((n:ℝ)+1)⁻¹) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at H'
    refine H'.congr fun i => ?_
    have hv : V (support (J i)) = Image.vol (C (τ i)) := by
      change V (WeakRescale.sh _) = _
      rw [WeakRescale.volume_eq]
      exact Critical.volume_map (T i) (hT i) _
    simp only [Function.comp_apply,Dissipation.E,inv_div,dilation,hv]
  have hlim := remove_normalization hd h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hτ.eventually (eventually_gt_atTop 0))
  exact ⟨fun i => τ (i+N),fun i => T (i+N),fun i => hN _ (Nat.le_add_left _ _),
    hτ.comp (tendsto_add_atTop_nat N),fun i => hT _,hlim.comp (tendsto_add_atTop_nat N)⟩

include F U H hf he in
theorem round_from_smooth :
    ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      Tendsto (fun i => linearImage (T i).toLinearMap (C (s i))) atTop
        (𝓝 (unitBall (n+1))) := by
  obtain ⟨t,A,ht,hA,hlim⟩ := page_2157 P F U H hf he
  apply remove_round_dilation F
  refine ⟨fun i => r (t i).val,A,(Critical.physical_end U).comp ht,hA,?_⟩
  exact Contract.smooth_congr hlim
    (Eventually.of_forall fun i => physical_frame_normalized P F U H (A i) (t i))

end GaussFlow.Window
