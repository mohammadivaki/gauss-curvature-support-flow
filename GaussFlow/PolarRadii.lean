import GaussFlow.Principal
import UnifiedFlow.PolarAppendix

/-!
# The two curvature bounds in Theorem 2.1

We use the metric and second fundamental form of the radial graph of
the polar. The metric is a rank-one perturbation of r² times the round
metric. Its reciprocal eigenvalues give (2.1). For the lower curvature
bound we use the product of the curvatures at corresponding points.
-/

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


open Matrix InnerProductSpace UnifiedFlow.Polar.Body
namespace Radial

variable {a b c d : ℝ} {B : Body n} {u : Directions n}
    {e : OrthonormalBasis (Fin n) ℝ (Tangent u)} {ρ : Fin n → ℝ}

theorem rank_one (B : Body n) (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    B.metricMatrix e = B.r u ^ 2 • (1 : Mat n) +
      vecMulVec (fun i => ⟪B.radialGrad u,(e i).val⟫) (fun i => ⟪B.radialGrad u,(e i).val⟫) := by
  ext i j
  rw [metricMatrix,Matrix.of_apply,B.metric_eq,OrthonormalBasis.inner_eq_ite,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.vecMulVec_apply]
  rfl

theorem radius_matrix (h : entries e B.dual.K.innerSupportFun = diagonal ρ) :
    (B.length u / (B.r u)^3) • B.secondMatrix e = diagonal ρ := by
  rw [← h]
  ext i j
  exact (B.dual_radii_eq u (e j) (e i)).symm

theorem curvature_frame (h : entries e B.dual.K.innerSupportFun = diagonal ρ)
    (hρ : ∀ i, 0 < ρ i) :
    ∃ k, Spectrum (B.metricMatrix e) (B.secondMatrix e) k ∧ ∀ i, 0 < k i := by
  have hc : 0 < B.length u / (B.r u)^3 := div_pos (B.length_pos u) (pow_pos (B.r_pos u) _)
  have he := radius_matrix h
  have hW := (PosDef.diagonal hρ).smul (inv_pos.mpr hc)
  rw [← he,inv_smul_smul₀ hc.ne'] at hW
  exact spectrum (by rw [rank_one]; exact metric_pos (B.r_pos _) _) hW

theorem radius_le_support (B : Body n) (u : Directions n) : B.r u ≤ B.h u := by
  have hm : B.r u • u.val ∈ B.K := Convex.radialFun_smul_mem B.K.isCompact
    (interior_subset B.inside) (norm_ne_zero_iff.mp (by simp))
  have hs := ConvexBody.inner_le_innerSupportFun u.val hm
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] at hs
  exact hs

theorem dual_lower (B : Body n) (h : ∀ u, B.dual.h u ≤ b) (u : Directions n) :
    b⁻¹ ≤ B.h u := by
  have hu := (radius_le_support B.dual u).trans (h u)
  have he := B.dual.h_dual u
  rw [dual_dual] at he
  rw [he]
  simpa only [one_div] using one_div_le_one_div_of_le (B.dual.r_pos u) hu

/-- The polar determinant identity bounds the product of the
principal curvatures below. -/
theorem product_bound (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hs : ∀ u, B.dual.h u ∈ Icc a b)
    (hm : entries e B.dual.K.innerSupportFun = diagonal ρ)
    (hρ : ∀ i, d⁻¹ ≤ ρ i)
    {k : Fin n → ℝ} (hk : Spectrum (B.metricMatrix e) (B.secondMatrix e) k) :
    (b⁻¹)^(n+2) * a^(n+2) * (d⁻¹)^n ≤ ∏ i, k i := by
  have hd' : (d⁻¹)^n ≤ B.dual.S u := by
    rw [← B.dual.entries_det e,hm,Matrix.det_diagonal]
    simpa only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _ => (inv_pos.mpr hd).le)
        (fun i _ => hρ i)
  have he : B.K.gaussCurvature (B.dual.dir u) = B.h (B.dual.dir u)^(n+2) *
      B.dual.h u ^ (n+2) * B.dual.S u := by
    have h : (B.S (B.dual.dir u))⁻¹ =
        B.h (B.dual.dir u)^(n+2) * B.dual.h u^(n+2) * B.dual.S u := by
      symm
      apply eq_inv_of_mul_eq_one_left
      linear_combination B.polar_curvature u
    rwa [Body.S,inv_inv] at h
  rw [hk.product,← B.curvature_ratio e,he]
  have hl := dual_lower B (fun v => (hs v).2) (B.dual.dir u)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hl _)
    (pow_le_pow_left₀ ha.le (hs u).1 _) (by positivity)
    (pow_nonneg (B.h_pos _).le _)) hd' (by positivity)
    (mul_nonneg (pow_nonneg (B.h_pos _).le _) (pow_nonneg (B.dual.h_pos _).le _))

def pinched (B : Body n) (c d : ℝ) :=
  ∀ (u : Directions n) (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (ρ : Fin n → ℝ),
    (∀ i, 0 < ρ i) → entries e B.K.innerSupportFun = diagonal ρ →
      ∀ i, (ρ i)⁻¹ ∈ Icc c d

end Radial
open Radial

/-- The polar curvatures are the generalized eigenvalues of its second
fundamental form with respect to the induced metric. Both constants
are uniform in the body. -/
theorem theorem_2_1 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (n : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ A : Body n, (∀ u, A.h u ∈ Icc a b) →
      pinched A c d → ∀ u : Directions n,
        ∃ (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (k : Fin n → ℝ),
          Spectrum (A.dual.metricMatrix e) (A.dual.secondMatrix e) k ∧
          ∀ i, k i ∈ Icc c₁ c₂ := by
  refine ⟨(b⁻¹)^(n+2) * a^(n+2) * (d⁻¹)^n / (c⁻¹)^(n-1),
    c⁻¹,by positivity,by positivity,fun A hs h u => ?_⟩
  let B := A.dual
  have he : B.dual = A := A.dual_dual
  obtain ⟨e,ρ,hρ,hm,_⟩ := B.dual.principal u
  have hp : pinched B.dual c d := he.symm ▸ h
  have hv := hp u e ρ hρ hm
  obtain ⟨k,hk,hk₀⟩ := curvature_frame (B:=B) hm hρ
  have hl : B.r u ≤ B.length u := by
    rw [Body.length]
    exact (Real.le_sqrt (B.r_pos u).le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hu (i) : k i ≤ c⁻¹ := by
    have hg := hk
    rw [rank_one] at hg
    exact hg.upper (B.r_pos u) hl hc (radius_matrix (B:=B) hm)
      (fun j => (le_inv_comm₀ (hρ j) hc).mpr (hv j).1) i
  have hL := product_bound (B:=B) ha hb hd (by rw [he]; exact hs) hm
    (fun j => (inv_le_comm₀ hd (hρ j)).mpr (hv j).2) hk
  exact ⟨e,k,hk,fun i => ⟨lower (inv_pos.mpr hc) hk₀ hu hL i,hu i⟩⟩

end GaussFlow
