module

public import GaussFlow.CircleSlice
public import GaussFlow.ActionBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The angular action along the planar trajectory

For the quadratic part we integrate by parts on one period. The
remaining integral is constant by conservation of the pth moment,
or of the logarithmic moment when p = 0.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic UnifiedFlow GaussFlow.Shooting

namespace GaussFlow.Circle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {p c t : ℝ} {g : Profile 1} {x : Spherical.Space 1} {z : ℝ → Spherical.Space 1}

theorem close (x : Spherical.Space 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ θ : ℝ, |v y θ - v x θ| < ε ∧
      |deriv (v y) θ - deriv (v x) θ| < ε := by
  have h₀ : ∀ᶠ y in 𝓝 x, dist (Spherical.Space.S 1 y) (Spherical.Space.S 1 x) < ε :=
    ((Spherical.Space.S 1).continuous.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa only [dist_self] using hε))
  have h₁ : ∀ᶠ y in 𝓝 x, dist (Spherical.Space.first 1 y) (Spherical.Space.first 1 x) < ε :=
    ((Spherical.Space.first 1).continuous.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa only [dist_self] using hε))
  filter_upwards [h₀,h₁] with y hy hy' θ
  constructor
  · rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (u θ)).trans_lt hy
  rw [(dv y θ).deriv,(dv x θ).deriv,← Real.norm_eq_abs]
  change ‖(Spherical.Space.first 1 y (u θ) - Spherical.Space.first 1 x (u θ))
    (tangent θ).val‖ < ε
  refine ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_).trans_lt
    ((ContinuousMap.dist_apply_le_dist (u θ)).trans_lt hy')
  rw [norm_eq_of_mem_sphere,mul_one,dist_eq_norm]

theorem continuous_v : Continuous (Function.uncurry v) := by
  change Continuous (fun q : Spherical.Space 1 × ℝ => Spherical.Space.S 1 q.1 (u q.2))
  have := continuous_u
  fun_prop

theorem continuous_dv : Continuous (fun q : Spherical.Space 1 × ℝ => deriv (v q.1) q.2) := by
  simp_rw [fun x t => (dv x t).deriv]
  have hc : Continuous (fun t => (tangent t).val) :=
    continuous_iff_continuousAt.mpr fun t => (dtangent t).continuousAt
  have hd : Continuous (fun q : Spherical.Space 1 × ℝ => Spherical.Space.first 1 q.1 (u q.2)) := by
    have := continuous_u
    fun_prop
  exact hd.clm_apply (hc.comp continuous_snd)

private theorem G_cont {Y : Type*} [TopologicalSpace Y] {h : Y → ℝ} (p : ℝ)
    (hh : Continuous h) (hp : ∀ y, 0 < h y) : Continuous (fun y => G p (h y)) := by
  by_cases he : p = 0
  · simp only [G,ite_eq_left he]
    exact hh.log fun y => (hp y).ne'
  simp only [G,ite_eq_right he]
  exact (hh.rpow_const (fun y => Or.inl (hp y).ne')).div_const _

def positive : Set (Spherical.Space 1) := {y | ∀ θ, 0 < v y θ}

theorem continuous_action (hg : Continuous g) (hg₀ : ∀ w, 0 < g w) (p c : ℝ) :
    ContinuousOn (fun y => action p c (g ∘ u) (v y)) positive := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e (y : positive) (θ : ℝ) :=
    ((v y.val θ)^2 - deriv (v y.val) θ ^ 2)/2 - c * G p (v y.val θ) / g (u θ)
  have he : Continuous (Function.uncurry e) := by
    have hc : Continuous (fun q : positive × ℝ => (q.1.val,q.2)) := by fun_prop
    have hv := continuous_v.comp hc
    have hd := continuous_dv.comp hc
    have hG := G_cont p hv (fun q => q.1.prop q.2)
    exact (((hv.pow 2).sub (hd.pow 2)).div_const _).sub
      ((continuous_const.mul hG).div (hg.comp (continuous_u.comp continuous_snd))
        (fun _ => (hg₀ _).ne'))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) he 0 (2*π)

theorem quadratic (x : Spherical.Space 1) :
    (∫ θ in (0:ℝ)..2*π, ((v x θ)^2 - deriv (v x) θ ^ 2)/2) =
      (∫ θ in (0:ℝ)..2*π, v x θ * (deriv (deriv (v x)) θ + v x θ)) / 2 := by
  have hd : ContDiff ℝ ∞ (deriv (v x)) := (contDiff_infty_iff_deriv.mp (smooth_v x)).2
  have hh := (smooth_v x).continuous
  have hc := hd.continuous
  have he := hd.continuous_deriv (by simp)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2*π)
    (fun θ _ => ((smooth_v x).differentiable (by simp) θ).hasDerivAt)
    (fun θ _ => (hd.differentiable (by simp) θ).hasDerivAt)
    (hc.intervalIntegrable _ _) (he.intervalIntegrable _ _)
  rw [show v x (2*π) = v x 0 by simpa using v_periodic x 0,
    show deriv (v x) (2*π) = deriv (v x) 0 by simpa using dv_periodic x 0] at hp
  simp_rw [sq,mul_add]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (f := fun θ => v x θ * v x θ)
      (g := fun θ => deriv (v x) θ * deriv (v x) θ)
      ((hh.mul hh).intervalIntegrable _ _) ((hc.mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun θ => v x θ * deriv (deriv (v x)) θ)
      (g := fun θ => v x θ * v x θ) ((hh.mul he).intervalIntegrable _ _)
      ((hh.mul hh).intervalIntegrable _ _),hp]
  ring


open RadiiFlow.Entropy

private def potential (p : ℝ) (g h : Profile 1) :=
  ∫ w, G p (h w) / g w ∂dω 1

variable (F : RadiiFlow.Orbit.Evolution one_pos p g z)
include F

private theorem conserved (ht : 0 ≤ t) :
    potential p g (supp z t) = potential p g (supp z 0) := by
  let _ : Nonempty (Sphere 1) := directions_nonempty _
  by_cases hp : p = 0
  · subst p
    have H := flow_of_normalized one_pos le_rfl F.contφ F.posφ F.path F.motion
    have h := logMoment_conserved (μ := dω 1) H ht (fun _ hx => hx.1)
    simp only [potential,G,ite_true]
    exact h
  have hi (s) : potential p g (supp z s) = moment (dω 1) g p (supp z s) / p := by
    rw [potential,moment,← integral_div]
    apply integral_congr_ae
    filter_upwards with w
    rw [G,ite_eq_right hp,div_right_comm]
  rw [hi,hi]
  exact congrArg (· / p) ((F.conserved ht).trans F.init.symm)

private theorem action_formula (c : ℝ) (ht : 0 ≤ t) :
    action p c (g ∘ u) (v (z t)) =
      Entropy.mass (dω 1) g / 2 * Image.eta 1 g z t - c * potential p g (supp z 0) := by
  let _ : Nonempty (Sphere 1) := directions_nonempty _
  have hh : Continuous (supp z t) := (Spherical.Space.S 1 (z t)).continuous
  have hp (w : Sphere 1) : 0 < supp z t w := ((F.motion t ht).2 w).1
  have hs : Continuous (dens 1 z t) :=
    RadiiFlow.Orbit.density_cont (RadiiFlow.Orbit.Model 1 one_pos) (z t)
  have hc : Continuous (fun w => G p (supp z t w) / g w) :=
    (G_cont p hh hp).div F.contφ (fun w => (F.posφ w).ne')
  have hm := mass_pos (dω 1) F.contφ F.posφ
  have he : (∫ θ in (0:ℝ)..2*π,
      v (z t) θ * (deriv (deriv (v (z t))) θ + v (z t) θ)) =
      mixed (dω 1) (supp z t) (dens 1 z t) := by
    simp_rw [flow_radius F ht]
    exact integral (hh.mul hs)
  have hg : (∫ θ in (0:ℝ)..2*π, G p (v (z t) θ) / (g ∘ u) θ) =
      potential p g (supp z t) := integral hc
  have h₁ : Continuous (fun θ => ((v (z t) θ)^2 - deriv (v (z t)) θ ^ 2)/2) :=
    (((smooth_v (z t)).continuous.pow 2).sub
      (((smooth_v (z t)).continuous_deriv (by simp)).pow 2)).div_const _
  have h₂ : Continuous (fun θ => c * G p (v (z t) θ) / (g ∘ u) θ) := by
    simp_rw [mul_div_assoc]
    exact continuous_const.mul (hc.comp continuous_u)
  rw [action,intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _),quadratic,he]
  simp_rw [mul_div_assoc c]
  rw [intervalIntegral.integral_const_mul,hg,conserved F ht,Image.eta]
  field_simp


theorem action_gap
    (hx : Soliton 1 p g (Spherical.Space.S 1 x) c)
    (hlim : Tendsto (Image.eta 1 g z) atTop (𝓝 c))
    (hs : ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (z ∘ s) atTop (𝓝 x))
    (ht : 0 ≤ t) :
    |action p c (g ∘ u) (v (z t)) - action p c (g ∘ u) (v x)| =
      Entropy.mass (dω 1) g / 2 * (c - Image.eta 1 g z t) := by
  let _ : Nonempty (Sphere 1) := directions_nonempty _
  obtain ⟨s,hτ,hx'⟩ := hs
  have ha : Tendsto (z ∘ s) atTop (𝓝[positive] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx',?_⟩
    filter_upwards [hτ.eventually (eventually_ge_atTop 0)] with i hi θ
    exact ((F.motion (s i) hi).2 (u θ)).1
  have hw := (continuous_action F.contφ F.posφ p c x (fun θ => hx.1 (u θ))).tendsto.comp ha
  have he : action p c (g ∘ u) (v x) =
      Entropy.mass (dω 1) g / 2 * c - c * potential p g (supp z 0) := by
    refine tendsto_nhds_unique hw
      ((((hlim.comp hτ).const_mul (Entropy.mass (dω 1) g / 2)).sub_const
        (c * potential p g (supp z 0))).congr' ?_)
    filter_upwards [hτ.eventually (eventually_ge_atTop 0)] with i hi
    exact (action_formula F c hi).symm
  have hl : Image.eta 1 g z t ≤ c := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with r hr
    exact Image.eta_mono F ht (ht.trans hr) hr
  have hm := mass_pos (dω 1) F.contφ F.posφ
  rw [abs_sub_comm,he,action_formula F c ht,sub_sub_sub_cancel_right,
    ← mul_sub,abs_of_nonneg (mul_nonneg (half_pos hm).le (sub_nonneg.mpr hl))]

end GaussFlow.Circle
