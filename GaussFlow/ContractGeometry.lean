import GaussFlow.ContractExists
import RadiiFlow.Motion
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # The contraction and its polar, including the initial time

Use Seeley's extension at time zero as in RadiiFlow.MotionGeometry.
Away from zero we have the original support of the moving body.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Motion UnifiedFlow TauCeti.HalfSpaceExtension

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} {K : ℝ → Polar.Body n} {A : Polar.Body n}

theorem geometry_of_support (hD : Lifetime D)
    (hs : ∀ t ∈ D, ∀ u : Directions n,
      ContDiffWithinAt ℝ ∞ (fun q : ℝ × Ambient n => (K q.1).K.innerSupportFun q.2)
        (D ×ˢ univ) (t,u.val)) :
    ∃ s : ℝ → Ambient n → ℝ, Geometry D s ∧ ∀ t ∈ D, s t = (K t).K.innerSupportFun := by
  obtain ⟨T,hT,hT₀,hsub⟩ := hD.window.later _ hD.initial
  obtain ⟨χ,hχ,_,h₁,hc,hcut⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_Iio (singleton_subset_iff.mpr (show (0:ℝ) ∈ Iio T from hT₀))
  let f := fun z : ℝ × Ambient n => (K z.1).K.innerSupportFun z.2
  let Y := seeleyExtension (fun z => χ z.1 * f z)
  let s := fun t x => if t < 0 then Y (t,x) else (K t).K.innerSupportFun x
  have he (t : ℝ) (ht : 0 ≤ t) : s t = (K t).K.innerSupportFun := by simp [s,ht.not_gt]
  refine ⟨s,⟨?_,?_,?_⟩,fun t ht => he t (hD.window.nonneg _ ht)⟩
  · intro t ht u
    rcases (hD.window.nonneg _ ht).eq_or_lt with rfl|hp
    · have hY : ContDiffAt ℝ ∞ Y (0,u.val) := LabelFlow.smooth_reflection
        (fun r hr => (hs r (hsub (Ico_subset_Icc_self hr)) u).mono (prod_mono_left hsub))
          hχ hc hcut
      apply hY.congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto ((0:ℝ),u.val)).eventually
        (h₁ 0 (mem_singleton _))] with z hz
      change χ z.1 = 1 at hz
      change s z.1 z.2 = Y z
      rcases lt_or_ge z.1 0 with hn|hn
      · exact ite_eq_left hn
      unfold Y
      rw [he _ hn,seeleyExtension_of_nonneg _ hn,hz,one_mul]
    obtain ⟨b,_,hbt,hb⟩ := hD.window.later t ht
    have hu : D ×ˢ (univ : Set (Ambient n)) ∈ 𝓝 (t,u.val) :=
      prod_mem_nhds (mem_of_superset (Icc_mem_nhds hp hbt) hb) univ_mem
    apply ((hs t ht u).contDiffAt hu).congr_of_eventuallyEq
    filter_upwards [hu] with z hz using congrFun (he _ (hD.window.nonneg _ hz.1)) _
  · intro t ht u
    rw [he _ (hD.window.nonneg _ ht)]
    exact (K t).h_pos u
  intro t ht u
  rw [he _ (hD.window.nonneg _ ht)]
  obtain ⟨r,hr,_⟩ := (K t).density u
  exact ⟨r,hr⟩

namespace Solution

variable (H : Solution A D K)

include H

theorem lifetime : Lifetime D := Or.inr H.domain

theorem geometry :
    ∃ s : ℝ → Ambient n → ℝ, Geometry D s ∧ ∀ t ∈ D, s t = (K t).K.innerSupportFun :=
  geometry_of_support H.lifetime H.smooth

/-- Polarizing a solution of (1.5) gives a solution of (1.2) with
critical exponent, on precisely the same time interval. -/
theorem expands :
    ExpandsOn n (Critical.index n) (Critical.one n) D
      (fun t => (K t).dual.h) (fun t => (K t).dual.S) := by
  obtain ⟨s,hg,he⟩ := H.geometry
  let P : Polar.Family n D := ⟨K,s,he,hg.smooth⟩
  exact reverse P H.lifetime.window H.flow

end Solution

end GaussFlow.Contract
