import GaussFlow.NormalStability
import GaussFlow.CriticalPhysical
import GaussFlow.ContractNormal
import GaussFlow.Lifetime
import UnifiedFlow.FirstOrder

/-! # The two critical equations in §8.2 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow
namespace GaussFlow
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {hn : 0 < n} {Z : Surface n} {D : Set ℝ}
    {s : Ambient n → ℝ} {a r : ℝ → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}

namespace Critical

theorem expands_uniformly (F : Image.Family hn (index n) (one n) z C L)
    (G : Started hn (index n) (fun _ => 1) z)
    (U : Unscale n (index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t)
    (B : Polar.Body n) (h : Tendsto C atTop (𝓝 B.K)) :
    ∀ M : ℝ, ∀ᶠ t : D in atTop, ∀ u, M < Motion.support X t.val u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α:=Sphere n))
    (WeakRescale.sh B.K).continuous.continuousOn
  let m := B.h u / 2
  have hp : 0 < m := half_pos (B.h_pos u)
  have hl : ∀ᶠ w : ℝ in atTop, ∀ v, m ≤ supp z w v := by
    filter_upwards [Metric.tendsto_nhds.mp h m hp,eventually_ge_atTop (0:ℝ)] with w hw hw' v
    rw [← WeakRescale.metric] at hw
    have hh := (ContinuousMap.dist_apply_le_dist v).trans_lt hw
    rw [Real.dist_eq] at hh
    rw [← F.support w hw']
    have hv : B.h u ≤ B.h v := hm (mem_univ v)
    change |(C w).innerSupportFun v.val - B.h v| < m at hh
    unfold m at *
    linarith [(abs_lt.mp hh).1]
  obtain ⟨c,hc,hc'⟩ := Started.growth_lower U G
  intro M
  filter_upwards [(physical_end U).eventually hl,
    (physical_end U).eventually (eventually_gt_atTop (M/m/c))] with t ht ht' v
  have h₀ : 0 ≤ r t.val := U.maps t.prop
  have hv := (div_lt_iff₀ hp).mp ((div_lt_iff₀ hc).mp ht')
  rw [H _ t.prop,stretched]
  exact hv.trans_le (mul_le_mul (by linarith [hc' _ h₀,U.pos 0] : r t.val*c ≤ a (r t.val))
    (ht v) hp.le (U.pos _).le)

/-- Pass from convergence of the normalized trajectory to the initial value problem.
The two proofs of the smooth subsequence use the same return to physical time. -/
theorem solution_of_limit (hn : 0 < n)
    (lim : ∀ {D : Set ℝ} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
      {C L : ℝ → ConvexBody (Ambient n)} (P : Polar.Family n D),
      Image.Family hn (index n) (one n) z C L →
      Unscale n (index n) (fun _ => 1) s z D a r →
      (∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u) →
      ExpandsOn n (index n) (one n) D P.h P.S → Window.Escapes P →
      ∃ B : Polar.Body n, IsEllipsoid B.K ∧ Tendsto C atTop (𝓝 B.K) ∧
        SmoothLimit atTop (fun t : ℝ => normalized (Contract.support (C t)))
          (normalized (Contract.support B.K)))
    (hZ : InitialHypersurface Z)
    (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hc : Centered (index n) (one n) (Embedding.support Z)) :
    ∃ D X ν, ∃ B : Polar.Body n, Solution (index n) (one n) Z D X ν ∧
      Contract.Ellipsoid B.K ∧ FullLimit D X (Contract.support B.K) := by
  obtain ⟨D,X,ν,s,z,a,r,C,L,hX,hi,G,U,F,H⟩ := motion hn hZ h₀ hc
  obtain ⟨P,hP,hf⟩ := physical_family hn hX H
  have he : Window.Escapes P := by
    intro M
    obtain ⟨t,ht,u,hu⟩ := outer_unbounded F G U M
    exact ⟨t,ht,u,by rwa [hP _ ht]⟩
  obtain ⟨B,hB,hlim,hSmooth⟩ := lim P F U hP hf he
  obtain ⟨J,hJ,hj⟩ := full_limit F U hX H B hB hSmooth
  have hex := expands_uniformly F G U H B hlim
  have : Nonempty D := ⟨⟨0,hX.domain.initial⟩⟩
  have hmax := hX.flow.maximal hX.domain le_rfl (one_pos _) (one_cont _) hi
    (fun h => by unfold index at h;push_cast at h;linarith [Nat.cast_nonneg (α:=ℝ) n])
    (fun M => by
      obtain ⟨t,ht⟩ := (hex M).exists
      exact ⟨t.val,t.prop,ht⟩)
  exact ⟨D,X,ν,J,⟨hmax,fun _ => lemma_4_6 hX,lemma_4_7 hn hX,hex⟩,hJ,hj⟩

/-- The critical case of §8.2, using near equality in Blaschke–Santaló. -/
theorem solution (hn : 0 < n) (hZ : InitialHypersurface Z)
    (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hc : Centered (index n) (one n) (Embedding.support Z)) :
    ∃ D X ν, ∃ B : Polar.Body n, Solution (index n) (one n) Z D X ν ∧
      Contract.Ellipsoid B.K ∧ FullLimit D X (Contract.support B.K) :=
  solution_of_limit hn (fun P F U H hf he => Window.full P F U H hf he) hZ h₀ hc

end Critical

end GaussFlow
