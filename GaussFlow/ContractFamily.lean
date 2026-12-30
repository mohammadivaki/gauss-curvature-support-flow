import GaussFlow.ContractComparison
import UnifiedFlow.Lemma7Continuity

/-! # The two directions of the correspondence in §8.2

In the reverse direction differentiate the support function of the
polar at a fixed radial direction. In both directions time is unchanged.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Estimates
open UnifiedFlow.Polar UnifiedFlow

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} {T : ℝ} {H S G R : ℝ → Profile n}

variable (P : Polar.Family n D)

private theorem critical_psi (A : Polar.Body n) (u : Directions n) :
    A.psi (Critical.index n) (Critical.one n) u = (A.h u^(n+1))⁻¹ := by
  rw [Polar.Body.psi_eq,show (n:ℝ)+1+Critical.index n = 0 by
    unfold Critical.index; push_cast; ring,Real.rpow_zero,show Critical.one n (A.dir u) = 1 from rfl,
    one_mul,one_div]

theorem forward (hD : Motion.Window D)
    (F : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S) :
    ContractsOn D P.star P.density := by
  refine fun t ht => ⟨(P.B t).dual.density,fun u => ⟨(P.B t).dual.h_pos u,?_⟩⟩
  apply (P.lemma_11 F ht (hD.unique ht) u).congr_deriv
  rw [critical_psi,Polar.Family.star]
  simp only [div_eq_mul_inv]
  ring

theorem reverse (hD : Motion.Window D) (F : ContractsOn D P.h P.S) :
    ExpandsOn n (Critical.index n) (Critical.one n) D P.star P.density := by
  refine fun t ht => ⟨(P.B t).dual.density,fun u => ⟨(P.B t).dual.h_pos u,?_⟩⟩
  apply (P.star_derivative ht (hD.unique ht) u ((F t ht).2 _).2).congr_deriv
  let A := P.B t
  let v := A.dual.dir u
  have he : (A.S v)⁻¹ = A.h v^(n+2) * A.dual.h u^(n+2) * A.dual.S u := by
    symm
    apply eq_inv_of_mul_eq_one_left
    unfold v
    linear_combination A.polar_curvature u
  change -(-(A.S v)⁻¹ / A.h v^(n+1)) * A.dual.h u / A.h v =
    RadiiFlow.speed (Critical.index n) 1 (A.dual.h u) (A.dual.S u)
  rw [he,RadiiFlow.speed,show 2 - Critical.index n = ((n+3:ℕ):ℝ) by
    unfold Critical.index; push_cast; ring,Real.rpow_natCast,
    show A.h v^(n+2) = A.h v^(n+1)*A.h v from pow_succ _ _,
    show A.dual.h u^(n+3) = A.dual.h u^(n+2)*A.dual.h u from pow_succ _ _]
  have hp := A.h_pos v
  field_simp

theorem star_cont :
    ContinuousOn P.star.uncurry (D ×ˢ univ) := by
  let ι := fun z : ℝ × Directions n => (z.1,z.2.val)
  have hi : Continuous ι := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  rintro ⟨t,u⟩ ⟨ht,_⟩
  exact (P.dual_smooth ht u).continuousWithinAt.comp (f:=ι)
    hi.continuousWithinAt (fun z hz => ⟨hz.1,mem_univ _⟩)

theorem star_rate (hD : Motion.Window D)
    (F : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S) (hT : T ∈ D) :
    ContinuousOn (fun w : ℝ × Sphere n => reciprocal n (P.star w.1 w.2) (P.density w.1 w.2))
      (slab (Sphere n) T) := by
  apply (P.theta_continuous hD F hT (c:=0) (fun _ _ => (P.B _).dual.h_pos)).congr
  rintro ⟨t,u⟩ _
  change reciprocal n _ _ = P.Θ _ _ _ _ _
  rw [Polar.Family.Θ,critical_psi,reciprocal_eq,Polar.Family.star,sub_zero,
    div_div,pow_succ _ (n+1)]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem star_density_cont (hD : Motion.Window D)
    (F : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S) (hT : T ∈ D) :
    ContinuousOn P.density.uncurry (slab (Sphere n) T) := by
  have hs : ContinuousOn P.star.uncurry (slab (Sphere n) T) :=
    (star_cont P).mono (prod_mono_left (hD.slab hT))
  have he := (star_rate P hD F hT).mul (hs.pow (n+2))
  have hg (w) (hw : w ∈ slab (Sphere n) T) :
      0 < reciprocal n (P.star w.1 w.2) (P.density w.1 w.2) * P.star.uncurry w ^ (n+2) :=
    mul_pos (reciprocal_pos (forward P hD F) (hD.slab hT hw.1) _)
      (pow_pos ((P.B _).dual.h_pos _) _)
  apply (he.inv₀ (fun w hw => (hg w hw).ne')).congr
  rintro ⟨t,u⟩ _
  change P.density t u = (reciprocal n (P.star t u) (P.density t u) * P.star t u^(n+2))⁻¹
  rw [reciprocal_eq,div_mul_cancel₀ _ (pow_pos
    (show 0 < P.star t u from (P.B t).dual.h_pos u) _).ne',inv_inv]

end GaussFlow.Contract
