import GaussFlow.HarnackDensity
import GaussFlow.HarnackShift

/-!
# Uniform bounds on the principal radii in §8.2

The constants are independent of the initial curvature. In dimension
two the curvature density is the principal radius. In higher dimensions
the lower bound follows from the estimate of the polar trace.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


variable {n : ℕ} {a A b r R : ℝ}

theorem smoothing (hn : 0 < n) (hr : 0 < r) (hR : 0 < R)
    (hb : 0 < b) (ha : 0 < a) (hlt : a < A) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ {D : Set ℝ} (P : Polar.Family n D),
      Lifetime D → ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S →
      Icc 0 b ⊆ D → (∀ t ∈ Icc 0 b, ∀ u, P.h t u ∈ Icc r R) →
      (∀ u, P.h (b/8) u ≤ a) → (∀ u, A ≤ P.h (b/4) u) →
      ∀ t ∈ Icc (b/2) b, ∀ u ρ, PrincipalRadii (P.h t) u ρ → ∀ i, ρ i ∈ Icc l L := by
  obtain ⟨d,M,hd,hM,h⟩ := density_bounds hn hr hR hb ha hlt
  rcases Nat.eq_or_lt_of_le hn with he|he
  · subst n
    refine ⟨d,M,hd,hM,?_⟩
    intro D P hD hf hI hh hu hl t ht u ρ hρ i
    obtain ⟨v,hv,heq⟩ := (P.B t).density u
    obtain ⟨σ,hσ⟩ := hρ.permutation hv
    have hv' : v 0 = P.S t u := by
      change v 0 = (P.B t).S u
      simpa [sigma,pk_top] using heq
    rw [hσ i,Subsingleton.elim (σ i) 0,hv']
    exact h P hD hf hI hh hu hl t ⟨by linarith [ht.1],ht.2⟩ u
  obtain ⟨Z,hZ,hz⟩ := late_trace he hr hR hd hM hb
  refine ⟨Z⁻¹,(M⁻¹/Z^(n-1))⁻¹,by positivity,by positivity,?_⟩
  intro D P hD hf hI hh hu hl t ht u ρ hρ i
  have hs := h P hD hf hI hh hu hl
  have hs' := hs t ⟨by linarith [ht.1],ht.2⟩ u
  have hκ := Radial.principal (P.B t) u hρ hZ (hz P hD hf hI hh hs t ht _) hs'.2 i
  have h₀ : 0 < M⁻¹ / Z^(n-1) := by positivity
  simpa only [mem_Icc,inv_inv] using And.intro (inv_anti₀ (inv_pos.mpr (hρ.1 i)) hκ.2)
    (inv_anti₀ h₀ hκ.1)

end GaussFlow.Harnack
