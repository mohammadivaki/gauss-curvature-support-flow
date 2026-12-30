import GaussFlow.CriticalFamily
import GaussFlow.Classification
import UnifiedFlow.Volume

/-! # The volume product in §8.2 -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow

open UnifiedFlow.Image
open CurvatureImageIterations (E translate linearImage translate_eq_vadd supportOnSphere
  HasOriginInInterior hasOriginInInterior_linearImage hasOriginInInterior_translate_neg)

namespace GaussFlow.Critical

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K J L : ConvexBody (Ambient n)}


open CurvatureImageIterations (unitBall)

theorem ball_mean (n : ℕ) :
    Affine.powerMean (index n) (unitBall (n+1)) = 1 := by
  apply (unit_iff _).mpr
  change (∫ u, supportOnSphere (unitBall (n+1)) u ^ (index n) / (1:ℝ)
    ∂CurvatureImageIterations.sphereMeasure (n+1)) = _
  rw [mass_one]
  simp only [CurvatureImageIterations.supportOnSphere_unitBall,Real.one_rpow,div_one,
    integral_const,smul_eq_mul,mul_one]
  rfl

theorem ellipsoid_det (hn : 0 < n) (I : IsImage (index n) (one n) K K) :
    ∃ T : Ambient n ≃ₗ[ℝ] Ambient n, K = linearImage T.toLinearMap (unitBall (n+1)) ∧
      |LinearMap.det T.toLinearMap| = 1 := by
  obtain ⟨T,hT⟩ := critical_fixed hn I
  refine ⟨T,hT,?_⟩
  have he := (unit_iff K).mpr I.unit
  rw [hT,Affine.mean_image T (show 2 ≤ n+1 by omega)
    (CurvatureImageIterations.hasOriginInInterior_unitBall _),ball_mean,Affine.det_inverse,
    abs_inv,mul_one,inv_eq_one] at he
  exact he

theorem ellipsoid_vol (hn : 0 < n) (I : IsImage (index n) (one n) K K) :
    vol K = UnifiedFlow.ball n := by
  obtain ⟨T,hT,he⟩ := ellipsoid_det hn I
  rw [hT]
  change CurvatureImageIterations.vol _ = _
  rw [CurvatureImageIterations.vol_linearImage,he,one_mul]
  rfl

theorem polar_volume (hn : 0 < n) (I : IsImage (index n) (one n) K J) :
    vol (CurvatureImageIterations.polarBody K I.inside) = UnifiedFlow.ball n := by
  have he := (unit_iff K).mpr I.unit
  rw [Affine.mean_polar (show 2 ≤ n+1 by omega) I.inside] at he
  exact (div_eq_one_iff_eq (CurvatureImageIterations.vol_unitBall_pos _).ne').mp he

variable {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
    (P : Family hn (index n) (one n) z C L)
include P

/-- Santaló volume product and the full limit in (8.1). -/
theorem product_limit :
    Tendsto (fun t => vol (C t)) atTop (𝓝 (UnifiedFlow.ball n)) ∧
    Tendsto (fun t => B n (index n) (mass (dω n) (one n)) (vol (C t)) (vol (L t)))
      atTop (𝓝 (A n (index n) (mass (dω n) (one n)) (UnifiedFlow.ball n))) ∧
    Tendsto (fun t => (vol (L t) / vol (C t)) ^ n) atTop (𝓝 1) := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨K,s,_,hs,ht,_,_,hK,hJ,I⟩ := first_fixed P
  rw [ellipsoid_vol hn I] at hK hJ
  have hm := mass_pos (dω n) P.flow.contφ P.flow.posφ
  obtain ⟨h₁,h₂,h₃⟩ := eq_8_1 n (index_ne n) hm (UnifiedFlow.ball_pos n)
    (v:=vol ∘ C) (w:=vol ∘ L)
    (fun t h => vol_pos ⟨0,(P.image t h.le).inside⟩) (fun t h => vol_pos (P.image t h.le).full)
    (P.lemma_5_3 (index_ne n)).1 (P.lemma_5_3 (index_ne n)).2 hs ht hK hJ
  have hu := Real.rpow_pos_of_pos hm (-((n:ℝ)+1)/index n)
  refine ⟨?_,h₂,h₃⟩
  simpa only [Function.comp_def, A, mul_div_cancel_right₀ _ hu.ne'] using
    h₁.div_const (mass (dω n) (one n) ^ (-((n:ℝ)+1)/index n))

theorem volume_product :
    Tendsto (fun t : ℝ => vol (C (max 0 t)) *
      vol (CurvatureImageIterations.polarBody (C (max 0 t)) (P.image _ (le_max_left 0 t)).inside))
      atTop (𝓝 (UnifiedFlow.ball n ^ 2)) := by
  rw [sq]
  apply ((product_limit P).1.mul_const (UnifiedFlow.ball n)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [polar_volume hn (P.image _ (le_max_left 0 t)),max_eq_right ht]

theorem near_equality {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ ht : 0 ≤ t,
      UnifiedFlow.ball n ^ 2 / (1 + ε) < vol (C t) *
        vol (CurvatureImageIterations.polarBody (C t) (P.image t ht).inside) := by
  have hb := UnifiedFlow.ball_pos n
  have h : UnifiedFlow.ball n ^ 2 / (1 + ε) < UnifiedFlow.ball n ^ 2 :=
    div_lt_self (by positivity) (by linarith)
  filter_upwards [(volume_product P).eventually (lt_mem_nhds h)] with t ht h₀
  simp only [max_eq_right h₀] at ht
  exact ht

end GaussFlow.Critical
