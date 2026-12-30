module

public import GaussFlow.CapTransport
public import GaussFlow.CapMollify
public import GaussFlow.EntropyPassage
public import UnifiedFlow.Vendor.PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality

/-! # The approximation argument for Theorems 10.1 and 10.2 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Image (vol vol_pos interior_translate)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p : ℝ} {K : ConvexBody (Ambient n)}

theorem B_tendsto (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    {D : ℕ → ConvexBody (Ambient n)}
    (hiD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty) (hD : Tendsto D atTop (𝓝 K)) :
    Tendsto (fun i => B p (fun _ => 1) (D i)) atTop (𝓝 (B p (fun _ => 1) K)) := by
  have ha := Admissible.of_one hp K
  have hA := theorem_7_3 hn continuous_const (fun _ => one_pos) hi ha hiD
    (fun i => Admissible.of_one hp (D i)) hD
  have hI := theorem_7_6 hn continuous_const (fun _ => one_pos) hi ha hiD
    (fun i => Admissible.of_one hp (D i)) hD
  have hv := UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hD
  have hj := UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hI
  exact hA.mul ((hv.div hj (vol_pos (one_image hn hp hi).full).ne').pow n)

/-- Approximate by smooth strictly convex bodies and translate each of
them by its own entropy point. Theorem 7.6 gives passage to the limit. -/
theorem B_approx (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ D : ℕ → ConvexBody (Ambient n),
      (∀ i, (D i).IsSmoothStrictlyConvex ∧ (interior (D i : Set (Ambient n))).Nonempty ∧
        point p (fun _ => 1) (D i) = 0) ∧
      Tendsto (fun i => B p (fun _ => 1) (D i)) atTop (𝓝 (B p (fun _ => 1) K)) := by
  have hcl : K ∈ closure {L : ConvexBody (Ambient n) | L.IsSmoothStrictlyConvex} := by
    refine Metric.mem_closure_iff.mpr (fun δ hδ => ?_)
    obtain ⟨L,hL,hd⟩ := ConvexBody.exists_smooth_strict_dist_lt K hδ
    exact ⟨L,ConvexBody.isSmoothStrictlyConvex_iff.mpr hL,(dist_comm K L).trans_lt hd⟩
  obtain ⟨M,hM,hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hm (i : ℕ) : (M i).IsSmoothStrictlyConvex := hM i
  have him (i : ℕ) : (interior (M i : Set (Ambient n))).Nonempty :=
    (hm i).isC2Plus.interior_nonempty (by simp [Ambient]; omega)
  let x (i : ℕ) := -point p (fun _ => 1) (M i)
  refine ⟨fun i => x i +ᵥ M i,fun i => ⟨(hm i).vadd _,interior_translate (him i) _,?_⟩,?_⟩
  · rw [point_vadd hn hp (him i)]
    exact neg_add_cancel _
  · simp only [B_vadd hn hp (him _)]
    exact B_tendsto hn hp hi him hlim

end GaussFlow.Entropy
