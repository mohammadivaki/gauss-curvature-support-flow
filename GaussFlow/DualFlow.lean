import GaussFlow.Covariance
import UnifiedFlow.Polar
import UnifiedFlow.PolarAppendix

/-! # Lemma 2.3 and the duality of (1.2) and (1.5) -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow

open UnifiedFlow.Polar
namespace GaussFlow

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} {p t : ℝ} {φ : Profile n} {H S : ℝ → Profile n}


/-- The radius calculation and the determinant of (2.1) give Lemma 2.3.
The argument of the weight is the normal to the original body. -/
theorem lemma_2_3 (hn : 0 < n) (hD : Motion.Window D)
    (hf : ExpandsOn n p φ D H S) (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    ∃ P : Polar.Family n D, (∀ t ∈ D, P.h t = H t ∧ P.S t = S t) ∧
      ∀ t ∈ D, ∀ u : Directions n, HasDerivWithinAt (fun s => P.star s u)
        (-(φ ((P.B t).dual.dir u) *
          ((P.star t u)^2 + ‖(P.B t).dual.grad u‖^2)^(((n:ℝ)+1+p)/2) /
          (P.star t u)^(n+1)) / P.density t u) D t :=
  Polar.lemma_11 hn hD hf hs

/-- Equation (1.5) in ambient dimension n+1. -/
def ContractsOn (D : Set ℝ) (H S : ℝ → Profile n) : Prop :=
  ∀ t ∈ D, HasDensity n (H t) (S t) ∧ ∀ u, 0 < H t u ∧
    HasDerivWithinAt (fun s => H s u) (-(S t u)⁻¹ / (H t u)^(n+1)) D t

theorem eq_1_5 (hn : 0 < n) (hD : Motion.Window D)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D H S)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    ∃ P : Polar.Family n D, (∀ t ∈ D, P.h t = H t ∧ P.S t = S t) ∧
      ContractsOn D P.star P.density := by
  obtain ⟨P,hP,h⟩ := lemma_2_3 hn hD hf hs
  refine ⟨P,hP,fun t ht => ⟨(P.B t).dual.density,fun u =>
    ⟨(P.B t).dual.h_pos u,?_⟩⟩⟩
  apply (h t ht u).congr_deriv
  rw [show ((n:ℝ)+1+Critical.index n)/2 = 0 by unfold Critical.index; push_cast; ring,
    Real.rpow_zero,show Critical.one n ((P.B t).dual.dir u) = 1 from rfl,one_mul]
  simp only [div_eq_mul_inv]
  ring

end GaussFlow
