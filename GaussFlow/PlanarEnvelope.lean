module

public import GaussFlow.PlanarBody
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-! # The derivative at a moving entropy point for p = 3

For the unweighted cubic moment we use the tangent inequality twice.
It bounds the minimum at time s between the tangent at time t and the
value with its center fixed at the minimizing point for time t. The two
bounds have the same derivative at t by the moment condition.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Bounds

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

def translated (h : Profile 1) (x : Ambient 1) (u : Sphere 1) := h u - ⟪x,u.val⟫

def cubic (h : Profile 1) (x : Ambient 1) :=
  ∫ u, |translated h x u| ^ 3 ∂dω 1

private def linear (h f : Profile 1) (x : Ambient 1) :=
  ∫ u, translated h x u ^ 3 + 3 * translated h x u ^ 2 * (f u - h u) ∂dω 1

private theorem tangent {a b : ℝ} (ha : 0 < a) :
    a ^ 3 + 3 * a ^ 2 * (b-a) ≤ |b| ^ 3 := by
  have h := mul_nonneg (sq_nonneg (|b|-a)) (show 0 ≤ |b|+2*a by positivity)
  have he := mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg a)
  linarith only [h,he]

private theorem supporting {h f : Profile 1} {x : Ambient 1}
    (hh : Continuous h) (hf : Continuous f) (hp : ∀ u, 0 < translated h x u)
    (hc : Centered 3 weight (translated h x)) (y : Ambient 1) :
    linear h f x ≤ cubic f y := by
  have hz : (∫ u : Sphere 1, ⟪u.val,x-y⟫ * translated h x u ^ 2 ∂dω 1) = 0 := by
    simpa [weight,show (3:ℝ)-1 = ((2:ℕ):ℝ) by norm_num] using hc (x-y)
  let A (u : Sphere 1) := translated h x u ^ 3 + 3 * translated h x u ^ 2 * (f u - h u)
  let B (u : Sphere 1) := ⟪u.val,x-y⟫ * translated h x u ^ 2
  have h₁ : Continuous (translated h x) := hh.sub (continuous_const.inner continuous_subtypeVal)
  have h₂ : Continuous (translated f y) := hf.sub (continuous_const.inner continuous_subtypeVal)
  have hA : Continuous A := (h₁.pow 3).add ((continuous_const.mul (h₁.pow 2)).mul (hf.sub hh))
  have hB : Continuous B := (continuous_subtypeVal.inner continuous_const).mul (h₁.pow 2)
  have hz' : (∫ u, 3 * B u ∂dω 1) = 0 := by rw [integral_const_mul,show (∫ u, B u ∂dω 1) = 0 from hz,mul_zero]
  change (∫ u, A u ∂dω 1) ≤ _
  rw [← add_zero (∫ u, A u ∂dω 1),← hz',← integral_add (int_of_cont hA)
    (int_of_cont (show Continuous (fun u => 3 * B u) from continuous_const.fun_mul hB))]
  refine integral_mono (int_of_cont (hA.add (continuous_const.fun_mul hB)))
    (int_of_cont (h₂.abs.pow 3)) (fun u => ?_)
  refine le_trans (le_of_eq ?_) (tangent (b:=translated f y u) (hp u))
  dsimp only [A,B,translated]
  rw [real_inner_comm (x-y) u.val,inner_sub_left]
  ring

private theorem squeeze_derivative {t d : ℝ} {a b c : ℝ → ℝ}
    (ha : HasDerivAt a d t) (hc : HasDerivAt c d t)
    (hh : a t = b t) (hk : c t = b t) (hl : ∀ᶠ s in 𝓝 t, a s ≤ b s ∧ b s ≤ c s) :
    HasDerivAt b d t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at ha hc ⊢
  intro ε hε
  filter_upwards [ha hε,hc hε,hl] with s h₁ h₂ hs
  rw [Real.norm_eq_abs,abs_le,hh] at h₁
  rw [Real.norm_eq_abs,abs_le,hk] at h₂
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_trans h₁.1 (sub_le_sub_right (sub_le_sub_right hs.1 _) _),
    le_trans (sub_le_sub_right (sub_le_sub_right hs.2 _) _) h₂.2⟩

theorem cubic_regular {D : Set ℝ} {H S : ℝ → Profile 1} {P : ℝ → Ambient 1}
    (F : FlowOn D weight 3 H S (fun _ => 0))
    (hp : ∀ t ∈ D, ∀ u, 0 < translated (H t) (P t) u)
    (hc : ∀ t ∈ D, Centered 3 weight (translated (H t) (P t))) :
    ContinuousOn (fun s => cubic (H s) (P s)) D ∧
    DifferentiableOn ℝ (fun s => cubic (H s) (P s)) (interior D) := by
  suffices h : ∀ t ∈ D, ContinuousWithinAt (fun s => cubic (H s) (P s)) D t ∧
      (t ∈ interior D → DifferentiableAt ℝ (fun s => cubic (H s) (P s)) t) from
    ⟨fun t ht => (h t ht).1,fun t ht => ((h t (interior_subset ht)).2 ht).differentiableWithinAt⟩
  intro t ht
  let R (s : ℝ) (u : Sphere 1) := translated (H s) (P t) u
  let L (s : ℝ) (u : Sphere 1) := R t u ^ 3 + 3 * R t u ^ 2 * (H s u - H t u)
  let U (s : ℝ) (u : Sphere 1) := |R s u| ^ 3
  have hR : ContinuousOn R.uncurry (D ×ˢ univ) :=
    F.conth.sub ((continuous_const.inner (continuous_subtypeVal.comp continuous_snd)).continuousOn)
  have hr := slice_cont hR ht
  have hh := slice_cont F.conth ht
  have hL : ContinuousOn L.uncurry (D ×ˢ univ) :=
    ((hr.pow 3).comp continuous_snd).continuousOn.add
      ((continuousOn_const.mul ((hr.pow 2).comp continuous_snd).continuousOn).mul
        (F.conth.sub (hh.comp continuous_snd).continuousOn))
  have hU : ContinuousOn U.uncurry (D ×ˢ univ) := hR.abs.pow 3
  have h₀ : (∫ u, L t u ∂dω 1) = cubic (H t) (P t) := by
    simp [L,R,cubic,abs_of_pos (hp t ht _)]
  have he (s) (hs : s ∈ D) :
      (∫ u, L s u ∂dω 1) ≤ cubic (H s) (P s) ∧ cubic (H s) (P s) ≤ ∫ u, U s u ∂dω 1 := by
    have hh' := slice_cont F.conth hs
    refine ⟨supporting hh hh' (hp t ht) (hc t ht) (P s),?_⟩
    have h := supporting hh' hh' (hp s hs) (hc s hs) (P t)
    simpa [linear,cubic,U,R,abs_of_pos (hp s hs _)] using h
  constructor
  · have h₁ := cont_int (μ:=dω 1) (F:=L) hL t ht
    have h₂ := cont_int (μ:=dω 1) (F:=U) hU t ht
    rw [ContinuousWithinAt,h₀] at h₁
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      (eventually_mem_nhdsWithin.mono fun s hs => (he s hs).1)
      (eventually_mem_nhdsWithin.mono fun s hs => (he s hs).2)
  intro hi
  let V := RadiiFlow.Entropy.rate weight 3 H S (fun _ => 0)
  have hv : ContinuousOn V.uncurry (interior D ×ˢ univ) :=
    F.cont_rate.mono (prod_mono_left interior_subset)
  have hL' := diff_int (μ:=dω 1) (F:=L) (G:=fun s u => 3 * R t u ^ 2 * V s u)
    hL (((continuousOn_const (c:=(3:ℝ))).fun_mul (show ContinuousOn (fun z : ℝ × Sphere 1 => R t z.2 ^ 2) _ from ((hr.pow 2).comp continuous_snd).continuousOn)).fun_mul hv)
    (fun s hs u => (((F.equation s hs u).sub_const _).const_mul _).const_add _) hi
  have hR' := hR.mono (prod_mono_left (interior_subset (s:=D)))
  have hU' := diff_int (μ:=dω 1) (F:=U) (G:=fun s u => 3 * |R s u| * R s u * V s u)
    hU ((((continuousOn_const (c:=(3:ℝ))).fun_mul hR'.abs).fun_mul hR').fun_mul hv)
    (fun s hs u => by
      have h := (hasDerivAt_abs_rpow (R s u) (p:=3) (by norm_num)).comp s
        ((F.equation s hs u).sub_const ⟪P t,u.val⟫)
      norm_num [Function.comp_def] at h
      simpa [U,R,V,translated,RadiiFlow.Entropy.rate] using h) hi
  have eq : (fun u => 3 * |R t u| * R t u * V t u) =
      fun u => 3 * R t u ^ 2 * V t u := by
    funext u
    rw [abs_of_pos (show 0 < R t u from hp t ht u)]
    ring
  rw [eq] at hU'
  exact (squeeze_derivative hL' hU' h₀ rfl
    (Eventually.mono (mem_interior_iff_mem_nhds.mp hi) he)).differentiableAt

end GaussFlow.Planar.Disk
