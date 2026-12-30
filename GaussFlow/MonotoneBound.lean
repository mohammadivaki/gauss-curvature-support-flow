module
public import GaussFlow.MonotoneSantalo
public import GaussFlow.EntropyBasic
public import UnifiedFlow.BoundsPolar

/-! # The Blaschke–Santaló bound in the proof of Lemma 3.1 -/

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

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}

open CurvatureImageIterations (translate translate_translate translate_eq_vadd
    hasOriginInInterior_translate_neg mem_interior_of_hasOriginInInterior_translate_neg
    polarBody_eq_paperLib vol_translate blaschke_santalo)

theorem santalo (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ z ∈ interior (K : Set (Ambient n)),
      (∫ u, Center.gap K z u ^(-((n:ℝ)+1)) ∂dω n) ≤ ((n:ℝ)+1) * ((omega n)^2 / vol K) := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨s,hs,h⟩ := blaschke_santalo (by omega : 2 ≤ n+1)
    (translate K (-x)) (hasOriginInInterior_translate_neg hx)
  let z := x+s
  let J : ConvexBody (Ambient n) := (-z) +ᵥ K
  have he : translate (translate K (-x)) (-s) = J := by
    rw [translate_translate,show -x+-s = -z by unfold z; abel,translate_eq_vadd]
  have hj : (0 : Ambient n) ∈ interior (J : Set (Ambient n)) := by
    rw [←he]
    exact hasOriginInInterior_translate_neg hs
  have hz : z ∈ interior (K : Set (Ambient n)) :=
    mem_interior_of_hasOriginInInterior_translate_neg (by rw [translate_eq_vadd]; exact hj)
  have hpol : CurvatureImageIterations.polarBody (translate (translate K (-x)) (-s))
      (hasOriginInInterior_translate_neg hs) = J.polarBody hj := by
    rw [polarBody_eq_paperLib]
    congr 1
  rw [hpol,vol_translate] at h
  refine ⟨z,hz,?_⟩
  rw [Center.gap_eq]
  unfold profile
  rw [polar_volume hj]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (UnifiedFlow.Image.vol_pos ⟨z,hz⟩)).mpr h)
    (by positivity)

theorem weighted_competitor (hn : 0 < n) (hp : -((n:ℝ)+1) ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty)
    {R m : ℝ} (hR : 0 < R) (hu : ∀ y ∈ K, ∀ u, Center.gap K y u ≤ R)
    (hm : 0 < m) (hmφ : ∀ u, m ≤ φ u) :
    ∃ z ∈ interior (K : Set (Ambient n)), Center.energy K p φ z ≤
      R^(p+((n:ℝ)+1))/m * (((n:ℝ)+1)*(omega n^2/vol K)) := by
  obtain ⟨z,hz,hbound⟩ := santalo hn hi
  refine ⟨z,hz,le_trans ?_ (mul_le_mul_of_nonneg_left hbound (by positivity))⟩
  have hpos := gap_pos hz
  have hc := gap_cont K z
  have hi' := int_of_cont (μ := dω n) (RadiiFlow.Entropy.weight_cont hφ hφ₀ hc hpos p)
  have hi₂ : Integrable (fun u => Center.gap K z u ^ (-((n:ℝ)+1))) (dω n) :=
    int_of_cont (hc.rpow_const (fun u => Or.inl (hpos u).ne'))
  rw [← integral_const_mul]
  refine integral_mono hi' (hi₂.const_mul _) fun u => ?_
  dsimp only
  have hpow : Center.gap K z u ^ p =
      Center.gap K z u ^ (p+((n:ℝ)+1)) * Center.gap K z u ^ (-((n:ℝ)+1)) := by
    rw [← Real.rpow_add (hpos u)]; ring_nf
  rw [hpow,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (Real.rpow_nonneg hR.le _)
      (Real.rpow_le_rpow (hpos u).le (hu z (interior_subset hz) u) (by linarith : 0 ≤ p + ((n:ℝ)+1))) hm (hmφ u)) (Real.rpow_nonneg (hpos u).le _)

end GaussFlow.Entropy
