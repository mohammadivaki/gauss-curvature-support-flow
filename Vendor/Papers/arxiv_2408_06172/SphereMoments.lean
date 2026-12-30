/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors

Adapted from PaperLib.Geometry.Riemannian.SphereMoments
at 7f25530861ff70bbdf0eaaf1e2710275dd63c378. We use TauCeti for the
Laplacian of a height function, the restrictions of harmonic polynomials
and the second moment of uniform spherical measure.
-/
module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import GaussPaper.Geometry.Riemannian.IsometryLaplacian
public import GaussTau.Geometry.Manifold.Riemannian.Sphere.Harmonic
public import GaussTau.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import GaussTau.Geometry.Manifold.Riemannian.Laplacian
public import GaussTau.Geometry.Manifold.Riemannian.Sphere.Basic
public import GaussTau.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GaussTau.Geometry.Euclidean.Volume.OrthogonalGroup
import GaussTau.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import GaussTau.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Topology.Instances.Matrix

/-!
# Integration on the round sphere and the spherical harmonic estimate

We compare Riemannian volume with uniform spherical measure, compute the
second moments and prove the spectral estimate for functions orthogonal
to the spherical harmonics of degree less than $k$. The proof of
Corollary 1.2 requires the case $k=2$.
-/

open Bundle CovariantDerivative Manifold MeasureTheory Metric Module MvPolynomial Set
open TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace PaperLib.Geometry.Riemannian

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Height functions -/

section HeightFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
  [Fact (Module.finrank ℝ E = d + 1)]

/-- Inner product of the round gradients of two height functions `q ↦ ⟪a, q⟫` and `q ↦ ⟪b, q⟫`
on `S^d ⊆ E`: `⟪∇h_a, ∇h_b⟫_p = ⟪a, b⟫ - ⟪a, p⟫ ⟪b, p⟫`. -/
public theorem inner_mgradient_inner_coe_sphere (a b : E) (p : sphere (0 : E) 1) :
    inner ℝ (mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p)
        (mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪b, (q : E)⟫_ℝ) p) =
      ⟪a, b⟫_ℝ - ⟪a, (p : E)⟫_ℝ * ⟪b, (p : E)⟫_ℝ := by
  have hp : ⟪(p : E), (p : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  rw [inner_tangentSpace_sphere, mvfderiv_coe_mgradient_inner_coe_sphere,
    mvfderiv_coe_mgradient_inner_coe_sphere, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hp, real_inner_comm (p : E) b]; ring

/-- **Eigenvalue equation for height functions on the round sphere:** `Δ_{S^d} h_a = -d · h_a`. -/
public theorem laplaceBeltrami_inner_coe_sphere (a : E) (p : sphere (0 : E) 1) :
    laplaceBeltrami (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p =
      -(d : ℝ) * ⟪a, (p : E)⟫_ℝ :=
  TauCeti.laplaceBeltrami_inner_coe_sphere (n := d) a p

end HeightFunctions

section VolumeAndReflections

/-- The round unit sphere of a `(d + 1)`-dimensional real inner product space has positive total
Riemannian volume. -/
public theorem riemannianTotalVolume_sphere_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    [Fact (Module.finrank ℝ E = d + 1)] [MeasurableSpace E] [BorelSpace E] :
    0 < riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [Fact.out (p := Module.finrank ℝ E = d + 1)]; exact Nat.succ_pos d)
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (by norm_num : (0 : ℝ) ≤ 1)
  have : Nonempty (sphere (0 : E) 1) := ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩⟩
  exact riemannianTotalVolume_pos

private lemma isMulRightInvariant_orthogonalGroupMeasure (n : ℕ) :
    (TauCeti.orthogonalGroupMeasure n).IsMulRightInvariant := by
  refine ⟨fun h ↦ ?_⟩
  let η := TauCeti.orthogonalGroupMeasure n
  let η' := η.map (· * h)
  have hmeas : Measurable (· * h : Matrix.orthogonalGroup (Fin n) ℝ →
      Matrix.orthogonalGroup (Fin n) ℝ) := (continuous_mul_const h).measurable
  have hleft : η'.IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (continuous_const_mul g).measurable hmeas,
      show ((g * ·) ∘ (· * h)) = ((· * h) ∘ (g * ·)) from funext fun x ↦ (mul_assoc g x h).symm,
      ← Measure.map_map hmeas (continuous_const_mul g).measurable, map_mul_left_eq_self]⟩
  have _ : IsFiniteMeasure η' := Measure.isFiniteMeasure_map η (· * h)
  have _ : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have heq : η' = Measure.haarScalarFactor η' η • η := Measure.isMulLeftInvariant_eq_smul η' η
  have hpos : η Set.univ ≠ 0 := fun h0 ↦ (TauCeti.orthogonalGroupVolume_pos n).ne' (by
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero])
  have hc : Measure.haarScalarFactor η' η = 1 := by
    have h1 := congrArg (fun ν : Measure _ ↦ ν Set.univ) heq
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, _root_.smul_apply,
      ENNReal.smul_def, smul_eq_mul] at h1
    exact ENNReal.coe_injective ((ENNReal.mul_left_inj hpos (measure_ne_top η Set.univ)).mp
      (by simpa using h1 : (1 : ℝ≥0∞) * η Set.univ = _)).symm
  change η' = η; rw [heq, hc, one_smul]

/-- **Uniqueness of `O(d + 1)`-invariant finite Borel measures on `S^d`.** Every finite Borel
measure `μ` on `S^d ⊆ ℝ^{d+1}` invariant under all ambient linear isometries equals
`μ(S^d) • uniformSphereMeasure`. -/
public theorem measure_eq_smul_uniformSphereMeasure_of_isInvariant {d : ℕ}
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) [IsFiniteMeasure μ]
    (hinv : ∀ e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      μ.map (e.unitSphereEquiv) = μ) :
    μ = μ Set.univ • uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  let G := Matrix.orthogonalGroup (Fin (d + 1)) ℝ
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let η : Measure G := TauCeti.orthogonalGroupMeasure (d + 1)
  have _ : η.IsMulRightInvariant := isMulRightInvariant_orthogonalGroupMeasure (d + 1)
  let act : G → S → S := fun g x ↦ (Matrix.UnitaryGroup.toLinearIsometryEquiv g).unitSphereEquiv x
  have hact_cont : Continuous (fun p : G × S ↦ act p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun p : G × S ↦
        WithLp.toLp 2 ((p.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec
          (p.2 : EuclideanSpace ℝ (Fin (d + 1))).ofLp) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd)))
    exact hc.congr fun p ↦ by
      simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have hη_pos : η Set.univ ≠ 0 := fun h0 ↦ (TauCeti.orthogonalGroupVolume_pos (d + 1)).ne' (by
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero])
  ext A hA
  let f : S → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hway1 : ∫⁻ g : G, ∫⁻ x : S, f (act g x) ∂μ ∂η = η Set.univ * μ A := by
    have hin (g : G) : ∫⁻ x : S, f (act g x) ∂μ = μ A := by
      have hm := (Matrix.UnitaryGroup.toLinearIsometryEquiv g).isometry_unitSphereEquiv.continuous
      rw [← lintegral_map hf hm.measurable, hinv _, lintegral_indicator hA, setLIntegral_const,
        one_mul]
    simp_rw [hin]; rw [lintegral_const, mul_comm]
  have hway2 : ∫⁻ x : S, ∫⁻ g : G, f (act g x) ∂η ∂μ =
      η Set.univ * (μ Set.univ * uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) A) := by
    have hin (x : S) : ∫⁻ g : G, f (act g x) ∂η =
        η Set.univ * uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) A := by
      obtain ⟨h, hh⟩ := TauCeti.orthogonalGroupLastColumn_surjective d x
      have hact_eq (g : G) : act g x = TauCeti.orthogonalGroupLastColumn d (g * h) := by
        apply Subtype.ext; rw [← hh]
        simp [act, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          TauCeti.coe_orthogonalGroupLastColumn]
      have hcomp : ∫⁻ g : G, f (TauCeti.orthogonalGroupLastColumn d (g * h)) ∂η =
          ∫⁻ g : G, f (TauCeti.orthogonalGroupLastColumn d g) ∂η := by
        have hm := hf.comp (TauCeti.continuous_orthogonalGroupLastColumn d).measurable
        change ∫⁻ g : G, (f ∘ TauCeti.orthogonalGroupLastColumn d) (g * h) ∂η = _
        rw [← lintegral_map (μ := η) hm (continuous_mul_const h).measurable, map_mul_right_eq_self]
        rfl
      have hσ₀ : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ ≠ 0 :=
        Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
      simp_rw [hact_eq]
      rw [hcomp, ← lintegral_map hf (TauCeti.continuous_orthogonalGroupLastColumn d).measurable,
        TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure d, lintegral_indicator hA,
        setLIntegral_const, one_mul, _root_.smul_apply, smul_eq_mul, uniformSphereMeasure_def,
        _root_.smul_apply, smul_eq_mul, TauCeti.orthogonalGroupMeasure_univ_succ d,
        show (volume.toSphere Set.univ * TauCeti.orthogonalGroupMeasure d Set.univ) *
          ((volume.toSphere Set.univ)⁻¹ * volume.toSphere A) =
          (TauCeti.orthogonalGroupMeasure d Set.univ * volume.toSphere A) *
            (volume.toSphere Set.univ * (volume.toSphere Set.univ)⁻¹) by ring,
        ENNReal.mul_inv_cancel hσ₀ (measure_ne_top _ _), mul_one]
    simp_rw [hin]; rw [lintegral_const]; ring
  have hfg : Measurable (Function.uncurry fun (g : G) (x : S) ↦ f (act g x)) :=
    hf.comp hact_cont.measurable
  have hswap := lintegral_lintegral_swap (μ := η) (ν := μ) hfg.aemeasurable
  rw [hway1, hway2] at hswap; rw [_root_.smul_apply, smul_eq_mul]
  exact (ENNReal.mul_right_inj hη_pos (measure_ne_top η Set.univ)).mp hswap

/-- **Proportionality of Riemannian volume and uniform sphere measure** on the round unit
`d`-sphere: `riemannianVolume = ENNReal.ofReal (riemannianTotalVolume) • uniformSphereMeasure`. -/
public theorem riemannianVolume_sphere_eq_smul_uniformSphereMeasure {d : ℕ} :
    riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      ENNReal.ofReal
          (riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) •
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [ofReal_riemannianTotalVolume]
  refine measure_eq_smul_uniformSphereMeasure_of_isInvariant _ fun e ↦ ?_
  rw [← LinearIsometryEquiv.coe_unitSphereRiemannianIsometry (n := d) (k := d) e]
  exact (e.unitSphereRiemannianIsometry (n := d) (k := d)).measurePreserving_riemannianVolume.map_eq

/-- Integration against `riemannianVolume` on `S^d` equals `riemannianTotalVolume` times
integration against `uniformSphereMeasure`. -/
public theorem integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    ∫ x, f x ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) •
        ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [riemannianVolume_sphere_eq_smul_uniformSphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal riemannianTotalVolume_nonneg]

/-- Coordinate reflection `x ↦ update x i (-x i)` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
public def coordReflectionLinearIsometryEquiv {d : ℕ} (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  invFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  map_add' x y := by ext j; by_cases hj : j = i <;> simp [hj]; ring
  map_smul' c x := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]

@[simp]
public theorem coordReflectionLinearIsometryEquiv_apply {d : ℕ} (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    coordReflectionLinearIsometryEquiv i x j = if j = i then -x i else x j := by
  change Function.update x.ofLp i (-x i) j = _; by_cases hj : j = i <;> simp [hj]

/-- Second coordinate moment on the unit `d`-sphere: `E[x_j²] = 1 / (d + 1)`. -/
public theorem integral_coord_sq_uniformSphereMeasure {d : ℕ} (j : Fin (d + 1)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 1 / ((d : ℝ) + 1) := by
  simpa only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
    PiLp.single_apply, ite_true, eq_self, finrank_euclideanSpace_fin, Nat.cast_add,
    Nat.cast_one, sq] using integral_inner_mul_inner_uniformSphereMeasure
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

end VolumeAndReflections

/-! ### The spectral estimate -/

section SpectralEnergy

private lemma sphere_eigenvalue_mono (d : ℕ) {k ℓ : ℕ} (hkl : k ≤ ℓ) :
    (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [Nat.eq_zero_of_le_zero hkl]
  · have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have : (k : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hkl
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d]

private lemma inner_toLp_uniformSphere_eq_integral {d : ℕ}
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ f,
        ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g⟫_ℝ =
      ∫ u, f u * g u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (uniformSphereMeasure _),
    g.coeFn_toAEEqFun (uniformSphereMeasure _)] with u h₁ h₂
  simp [h₁, h₂, mul_comm]

private lemma integral_sphereEval_mul_neg_laplaceBeltrami_uniformSphere {d ℓ : ℕ}
    {u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hu2 : ContMDiff (𝓡 d) 𝓘(ℝ) 2 u)
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    ∫ x, MvPolynomial.sphereEval P x * (-laplaceBeltrami (𝓡 d) u x)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      ((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) *
        ∫ x, MvPolynomial.sphereEval P x * u x
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hVpos : 0 < riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    riemannianTotalVolume_sphere_pos (d := d)
  refine mul_left_cancel₀ hVpos.ne' ?_
  have hsymm := integral_mul_laplaceBeltrami_right_eq_left
    (contMDiff_sphereEval (k := 2) P) (HasCompactSupport.of_compactSpace _) hu2
  have heig (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      laplaceBeltrami (𝓡 d) (MvPolynomial.sphereEval P) x =
        -((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * MvPolynomial.sphereEval P x := by
    rw [← neg_mul]
    simpa only [MvPolynomial.harmonicSphereRestriction_coe] using
      laplaceBeltrami_harmonicSphereRestriction (m := d) ℓ ⟨P, hP⟩ x
  simp_rw [heig] at hsymm
  rw [← smul_eq_mul, ← integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    mul_left_comm, ← smul_eq_mul (riemannianTotalVolume (𝓡 d) _),
    ← integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    show (fun x ↦ MvPolynomial.sphereEval P x * (-laplaceBeltrami (𝓡 d) u x)) =
      fun x ↦ -(MvPolynomial.sphereEval P x * laplaceBeltrami (𝓡 d) u x) from
      funext fun _ ↦ by ring, integral_neg, hsymm,
    show (fun x ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * MvPolynomial.sphereEval P x * u x) =
      fun x ↦ -(((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * (MvPolynomial.sphereEval P x * u x)) from
      funext fun _ ↦ by ring, integral_neg, neg_neg, integral_const_mul]

private lemma hasSum_eigenvalue_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (deg : ι → ℕ) (d k : ℕ) (x y : H)
    (heig : ∀ idx, ⟪b idx, y⟫_ℝ = ((deg idx : ℝ) * ((deg idx : ℝ) + (d : ℝ) - 1)) * ⟪b idx, x⟫_ℝ)
    (hortho : ∀ idx, deg idx < k → ⟪x, b idx⟫_ℝ = 0) :
    ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) * ⟪x, x⟫_ℝ ≤ ⟪x, y⟫_ℝ := by
  refine hasSum_le (fun idx ↦ ?_) ((b.hasSum_inner_mul_inner x x).mul_left _)
    (b.hasSum_inner_mul_inner x y)
  rw [heig idx, real_inner_comm (b idx) x]
  by_cases hlt : deg idx < k
  · simp [(real_inner_comm x (b idx)).trans (hortho idx hlt)]
  · rw [mul_left_comm (⟪b idx, x⟫_ℝ)]
    exact mul_le_mul_of_nonneg_right (sphere_eigenvalue_mono d (Nat.le_of_not_lt hlt))
      (mul_self_nonneg _)

/-- **Spectral Dirichlet energy lower bound on the round sphere.** If a smooth function
`u : S^d → ℝ` is `L²`-orthogonal to all spherical harmonics of degree `< k`, then
`k (k + d - 1) ∫_{S^d} u² dV ≤ ∫_{S^d} ‖∇ u‖² dV`. -/
public theorem le_integral_norm_sq_mgradient_sphere_of_ortho {d : ℕ}
    {u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (k : ℕ)
    (hortho : ∀ ℓ < k, ∀ P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ,
      ∫ x, u x * MvPolynomial.sphereEval P x
        ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0) :
    ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) *
        ∫ x, u x ^ 2
          ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤
      ∫ x, ‖mgradient (𝓡 d) u x‖ ^ 2
        ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let μ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  have hVpos : 0 < riemannianTotalVolume (𝓡 d) S := riemannianTotalVolume_sphere_pos (d := d)
  have hu2 : ContMDiff (𝓡 d) 𝓘(ℝ) 2 u := hu.of_le (by simp)
  have hgreen : ∫ x, ‖mgradient (𝓡 d) u x‖ ^ 2 ∂riemannianVolume (𝓡 d) S =
      ∫ x, u x * (-laplaceBeltrami (𝓡 d) u x) ∂riemannianVolume (𝓡 d) S := by
    have h1 := integral_mul_laplaceBeltrami (hu.of_le (by simp)) (.of_compactSpace u) hu2
    simp only [real_inner_self_eq_norm_sq] at h1
    rw [show (fun x : S ↦ u x * (-laplaceBeltrami (𝓡 d) u x)) =
      fun x ↦ -(u x * laplaceBeltrami (𝓡 d) u x) from funext fun _ ↦ by ring,
      integral_neg, h1, neg_neg]
  rw [hgreen, integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure (fun x ↦ u x ^ 2),
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure
      (fun x ↦ u x * (-laplaceBeltrami (𝓡 d) u x)),
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm ((k : ℝ) * _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hVpos.le
  let uC : C(S, ℝ) := ⟨u, hu.continuous⟩
  let LuC : C(S, ℝ) := ⟨fun x ↦ -laplaceBeltrami (𝓡 d) u x, (continuous_laplaceBeltrami hu2).neg⟩
  let uL2 : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ uC
  let LuL2 : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ LuC
  have hLu_inner : ∫ x, u x * (-laplaceBeltrami (𝓡 d) u x) ∂μ = ⟪uL2, LuL2⟫_ℝ :=
    (inner_toLp_uniformSphere_eq_integral uC LuC).symm
  rw [show ∫ x, u x ^ 2 ∂μ = ⟪uL2, uL2⟫_ℝ by
      rw [inner_toLp_uniformSphere_eq_integral]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [uC, sq]), hLu_inner]
  have hbasis (idx : Σ ℓ : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ))) :
      ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ idx.1,
        ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval P) =
          MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) idx := by
    rcases MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mp
      (MvPolynomial.sphericalHarmonicHilbertBasis_mem (σ := Fin (d + 1)) idx) with ⟨Y, hY, hYb⟩
    rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨P, hP, hPY⟩
    exact ⟨P, hP, hPY.symm ▸ hYb⟩
  refine hasSum_eigenvalue_le (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)))
    Sigma.fst d k uL2 LuL2 (fun idx ↦ ?_) (fun idx hlt ↦ ?_)
  · rcases hbasis idx with ⟨P, hP, hPb⟩
    rw [← hPb, inner_toLp_uniformSphere_eq_integral, inner_toLp_uniformSphere_eq_integral]
    exact integral_sphereEval_mul_neg_laplaceBeltrami_uniformSphere hu2 hP
  · rcases hbasis idx with ⟨P, hP, hPb⟩
    rw [← hPb, inner_toLp_uniformSphere_eq_integral]
    have hV0 := hortho idx.1 hlt P hP
    rw [integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure, smul_eq_mul] at hV0
    exact (mul_eq_zero.mp hV0).resolve_left hVpos.ne'

end SpectralEnergy

end PaperLib.Geometry.Riemannian
