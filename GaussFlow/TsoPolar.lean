module

public import UnifiedFlow.Lemma7

/-!
# Lemma 4.1

The ambient dimension is n+1. We use Tso's quotient on the polar body,
the differential inequality at its maximum and the curvature identity
for the two bodies. The estimate up to the initial time also uses the
initial support function.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow

namespace GaussFlow

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

variable {n : ℕ} {a b p t T : ℝ} {H S : ℝ → Profile n}

/-- The constants A and B in the smoothing estimate are independent of
the initial body. The constant c in the estimate on [0,T] is independent of T. -/
theorem lemma_4_1 (hn : 0 < n) (p : ℝ) {φ : Ambient n → ℝ}
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ A > 0, ∃ B > 0, ∀ H₀ : Profile n, ∃ c > 0,
      ∀ {T : ℝ} {H S : ℝ → Profile n}, 0 < T →
      ExpandsOn n p (fun u => φ u.val) (Icc 0 T) H S → Local.SmoothOn T H →
      H 0 = H₀ → (∀ t ∈ Icc 0 T, ∀ u, H t u ∈ Icc a b) →
      (∀ t ∈ Ioc 0 T, ∀ u, 1 / (A + B*t^(-(n:ℝ)/(n+1))) ≤ (S t u)⁻¹) ∧
      (∀ t ∈ Icc 0 T, ∀ u, c ≤ (S t u)⁻¹) := by
  obtain ⟨A,hA,B,hB,h⟩ := Polar.lemma_7_closed hn p hφ hφ₀ ha hb
  refine ⟨A,hA,B,hB,fun H₀ => ?_⟩
  obtain ⟨c,hc,he⟩ := h H₀
  refine ⟨c,hc,?_⟩
  intro T H S hT hf hs h₀ hh
  have hk := he hT hf hs h₀ hh
  exact ⟨fun t ht u => by rw [one_div]; exact (hk t (Ioc_subset_Icc_self ht) u).2 ht.1,
    fun t ht u => (hk t ht u).1⟩

end GaussFlow
