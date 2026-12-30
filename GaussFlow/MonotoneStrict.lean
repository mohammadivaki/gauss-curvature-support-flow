module
public import GaussFlow.MonotoneRatio

/-! # The strictness assertion in Remark 3.10 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}


/-- Equation (1.3) in the sense of Alexandrov. -/
def Alexandrov (p : ℝ) (φ : Profile n) (J : ConvexBody (Ambient n)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ConvexBody.areaMeasure n J =
    (dω n).withDensity (fun u => ENNReal.ofReal (c * profile J u ^ (p-1) / φ u))

theorem fixed_iff {J : ConvexBody (Ambient n)} (hn : 0 < n)
    (hi : (interior (J : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ J)
    (hc : point p φ J = 0) : image p φ J = J ↔ Alexandrov p φ J := by
  have I := image_spec hn hi hφ hφ₀ ha
  have hz : shifted p φ J = profile J := by rw [shifted,hc,gap_zero]
  have hp := shifted_pos hn hi hφ hφ₀ ha
  have hm := shifted_moment_pos hn hi hφ hφ₀ ha
  rw [hz] at hp hm
  constructor
  · intro h
    have H := I.area
    rw [h] at H
    exact ⟨coefficient p φ J,coefficient_pos hn hi hφ hφ₀ ha,by
      simp only [density,hz] at H
      exact H⟩
  rintro ⟨c,hc',h⟩
  let f : C(Sphere n,ℝ) :=
    ⟨fun u => c * profile J u ^ (p-1) / φ u,
      (continuous_const.mul ((Convex.continuous_innerSupportFun_sphere J).rpow_const
        (fun u => Or.inl (hp u).ne'))).div hφ (fun u => (hφ₀ u).ne')⟩
  have hf (u) : 0 < f u := div_pos (mul_pos hc' (Real.rpow_pos_of_pos (hp u) _)) (hφ₀ u)
  have he := UnifiedFlow.Image.mix_integral J hf h
  have heq (u : Sphere n) : J.innerSupportFun u.val * f u =
      c * (profile J u ^ p / φ u) := by
    change profile J u * (c * profile J u ^ (p-1) / φ u) = _
    rw [Real.rpow_sub_one (hp u).ne']
    have hu : 0 < profile J u := hp u
    field_simp [hφ₀ u]
  simp_rw [heq] at he
  rw [UnifiedFlow.Image.mix_self,integral_const_mul,← moment] at he
  have hw : coefficient p φ J = c := by
    rw [coefficient,hz,he,mul_div_cancel₀ _ (by positivity),mul_div_cancel_right₀ _ hm.ne']
  refine I.unique ⟨hi,rfl,?_⟩ hn
  simp only [density,hw,hz]
  exact h

namespace Trajectory

variable (F : Trajectory p φ D K S)
include F

/-- Remark 3.10. Strict increase at every nonsoliton time. -/
theorem remark_3_10 (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≠ 1) (ht : t ∈ interior D) :
    0 < deriv (fun s => logB p φ (K s)) t ↔ ¬ Alexandrov p φ (K t) := by
  have hu := interior_subset ht
  unfold logB
  rw [(F.logB_deriv ha hc hp ht).deriv,lt_iff_le_and_ne,
    and_iff_right (F.rateB_nonneg ha hu),ne_comm,Ne,F.rateB_eq_zero ha hu,
    fixed_iff F.dim (F.full hu) F.weight F.pos (F.admissible ha hu) (F.lemma_5_1 ha hc hu)]

end Trajectory
end GaussFlow.Entropy
