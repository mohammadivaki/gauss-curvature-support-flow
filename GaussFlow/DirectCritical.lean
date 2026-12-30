import GaussFlow.CriticalSolution
import GaussFlow.RoundSmooth

/-!
# An alternative proof of the critical case

Here we use the first subsequence from John's lemma directly. The
ellipsoid obtained in §8.2 can be mapped to the unit ball by a fixed
special linear map. Comparison and the interior estimates then give a
smooth subsequence. The corresponding theorems in CriticalTheorems.lean
use the pinching argument on p. 2157.
-/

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

theorem solution_direct (hn : 0 < n) (hZ : InitialHypersurface Z)
    (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hc : Centered (index n) (one n) (Embedding.support Z)) :
    ∃ D X ν, ∃ B : Polar.Body n, Solution (index n) (one n) Z D X ν ∧
      Contract.Ellipsoid B.K ∧ FullLimit D X (Contract.support B.K) :=
  solution_of_limit hn (fun P F U H hf he =>
    Window.full_of_round P F U H hf he
      (Window.remove_round_dilation F (Window.round_smooth P F U H hf he))) hZ h₀ hc

end Critical

theorem theorem_1_1_direct (hn : 0 < n) (hZ : InitialHypersurface Z)
    (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hc : (∫ u : Sphere n, (1 / Embedding.support Z u ^ ((n:ℝ)+2)) • u.val ∂dω n) = 0) :
    ∃ D X ν, ∃ B : Polar.Body n, Solution (Critical.index n) (Critical.one n) Z D X ν ∧
      Contract.Ellipsoid B.K ∧ FullLimit D X (Contract.support B.K) := by
  apply Critical.solution_direct hn hZ h₀
  apply (centered_iff (Critical.one_cont n) (Critical.one_pos n)
    (Embedding.support Z).continuous h₀).mpr
  simpa only [Critical.one,one_mul,
    show 1 - Critical.index n = (n:ℝ)+2 by unfold Critical.index; push_cast;ring] using hc

theorem theorem_A1_endpoint_direct {Z : Surface 1} (hZ : InitialHypersurface Z)
    (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hc : (∫ u : Sphere 1, (1 / Embedding.support Z u ^ (3:ℝ)) • u.val ∂dω 1) = 0) :
    ∃ D X ν, ∃ B : Polar.Body 1, Solution (-2) (fun _ => 1) Z D X ν ∧
      Contract.Ellipsoid B.K ∧ FullLimit D X (Contract.support B.K) := by
  have hh := theorem_1_1_direct (n:=1) one_pos hZ h₀ (by norm_num; norm_num at hc; exact hc)
  rw [show Critical.index 1 = -2 by norm_num [Critical.index]] at hh
  exact hh

theorem theorem_1_3_direct (A : Polar.Body n) (hc : UnifiedFlow.Image.center A.K = 0) :
    ∃ (D : Set ℝ) (K : ℝ → Polar.Body n) (J : Polar.Body n), Contract.Solution A D K ∧
      Contract.Ellipsoid J.K ∧ V (Contract.support J.K) = UnifiedFlow.ball n ∧
      UnifiedFlow.SmoothLimit atTop (fun t : D => normalized (Contract.support (K t.val).K))
        (Contract.support J.K) := by
  apply theorem_1_3_of_critical _ hc
  intro Z hZ h₀ he
  obtain ⟨D,X,ν,B,F,hB,h⟩ := Critical.solution_direct A.dim hZ h₀ he
  exact ⟨D,X,ν,B,Nonextendible.of_maximalMotion F.maximal,F.maximal.initial,hB,h⟩

end GaussFlow
