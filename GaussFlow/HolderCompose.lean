module

public import GaussFlow.HolderInteriorSchauder
public import UnifiedFlow.WeakRegularityPatch

/-! Composition in the local Hölder spaces used in Fact 8.1. -/

public section
noncomputable section

open scoped NNReal ContDiff Topology
open Set Metric TauCeti CurvatureImageIterations

namespace GaussFlow.Holder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

/-- Composition preserves the Hölder exponent. For order zero we use that the
inner map is locally Lipschitz. -/
theorem comp_holder_scalar {d m k : ℕ} {α : ℝ≥0} (ha : α ≤ 1)
    {U : Set (E (d + 1))} {V : Set (E (m + 1))} (hU : IsOpen U) (hV : IsOpen V)
    {f : E (m + 1) → ℝ} {g : E (d + 1) → E (m + 1)}
    (hf : IsLocHolderContDiff α k f V) (hg : IsLocHolderContDiff α k g U)
    (hg1 : ContDiffOn ℝ 1 g U) (hm : MapsTo g U V) :
    IsLocHolderContDiff α k (fun x => f (g x)) U := by
  induction k generalizing f with
  | zero =>
    refine ⟨hf.1.comp hg.1 hm, fun x hx => ?_⟩
    obtain ⟨r, hr, _, K, hK⟩ := hf.2 (g x) (hm hx)
    have hpre : g ⁻¹' closedBall (g x) r ∈ 𝓝 x :=
      (hg1.continuousOn.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds
        (closedBall_mem_nhds _ hr)
    obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
      (Filter.inter_mem (hU.mem_nhds hx) hpre)
    have hsU : closedBall x s ⊆ U := hsub.trans inter_subset_left
    have hsV : MapsTo g (closedBall x s) (closedBall (g x) r) := hsub.trans inter_subset_right
    obtain ⟨L, hL⟩ := (hg1.mono hsU).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall x s) (isCompact_closedBall x s)
    refine ⟨s, hs, hsU, K * L ^ (α : ℝ), holderOnWith_iteratedFDeriv_zero_iff.mpr ?_⟩
    simpa only [mul_one, Function.comp_def] using
      (holderOnWith_iteratedFDeriv_zero_iff.mp hK).comp hL.holderOnWith hsV
  | succ k ih =>
    have hf1 : ContDiffOn ℝ 1 f V :=
      hf.1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    refine isLocHolderContDiff_succ_of_forall_single ha hU (hf1.comp hg1 hm) fun i => ?_
    let ei := EuclideanSpace.single i (1 : ℝ)
    let p (j : Fin (m + 1)) (x : E (d + 1)) :=
      (fderiv ℝ g x ei) j * fderiv ℝ f (g x) (EuclideanSpace.single j 1)
    have hp : ∀ j, IsLocHolderContDiff α k (p j) U := by
      intro j
      exact isLocHolderContDiff_mul ha hU
        (isLocHolderContDiff_comp_clm (EuclideanSpace.proj j) hU
          (isLocHolderContDiff_fderiv_apply hU hg ei))
        (ih (isLocHolderContDiff_fderiv_apply hV hf (EuclideanSpace.single j 1))
          (isLocHolderContDiff_of_le ha (Nat.le_succ k) hU hg))
    refine isLocHolderContDiff_congr hU ?_
      (isLocHolderContDiff_sum ha hU Finset.univ (f := p) fun j _ => hp j)
    intro x hx
    have hfd := fderiv_comp x
      ((hf1.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hm hx)))
      ((hg1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx))
    change (∑ j, p j x) = fderiv ℝ (f ∘ g) x ei
    rw [hfd, ContinuousLinearMap.comp_apply, eq_sum_smul_single (fderiv ℝ g x ei), map_sum]
    simp only [p, map_smul, smul_eq_mul]

end GaussFlow.Holder
