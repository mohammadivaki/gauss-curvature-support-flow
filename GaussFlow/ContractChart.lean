module

public import GaussFlow.ContractInverse
public import UnifiedFlow.BoundsReflection

/-! # The inverse radial directions for a smooth convex body and its polar

The gradient of the support function gives the point with normal u.
Normalizing it gives the radial direction. In the punctured space we
retain the length of the argument, so that the two maps are inverses.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology ConvexBody InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} (A : Body n) {x : Ambient n}

def support (K : ConvexBody (Ambient n)) : C(Sphere n,ℝ) :=
  ⟨UnifiedFlow.Bounds.profile K,UnifiedFlow.Bounds.profile_cont K⟩

theorem extend_support (K : ConvexBody (Ambient n)) :
    Spherical.extend (support K) = K.innerSupportFun := by
  funext x
  by_cases hx : x = 0
  · simp [hx,Spherical.extend,innerSupportFun_zero]
  let u : Directions n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hx]⟩
  have he : ‖x‖ • u.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  rw [Spherical.extend,dite_eq_right hx]
  exact (K.innerSupportFun_smul_of_nonneg u.val (norm_nonneg x)).symm.trans (congrArg _ he)

def grad (x : Ambient n) := gradient A.K.innerSupportFun x

def chart (x : Ambient n) := ‖x‖ • (‖grad A x‖⁻¹ • grad A x)

theorem dir_ne (u : Directions n) : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem on_ray {a : ℝ} (ha : 0 < a) (u : Directions n) : grad A (a • u.val) = A.X u :=
  gradient_smul_of_pos (isC2Plus_iff.mp A.smooth.isC2Plus).1
    (fun z _ hz => A.K.innerSupportFun_smul_of_nonneg z hz) (dir_ne u) ha

theorem chart_ray {a : ℝ} (ha : 0 < a) (u : Directions n) :
    chart A (a • u.val) = a • (A.dir u).val := by
  rw [chart,on_ray A ha u,norm_smul,Real.norm_of_nonneg ha.le,norm_eq_of_mem_sphere u,mul_one,
    A.dir_eq]

theorem chart_dir (u : Directions n) : chart A u.val = (A.dir u).val := by
  simpa only [one_smul] using chart_ray A one_pos u

theorem ray {x : Ambient n} (hx : x ≠ 0) :
    ∃ (a : ℝ) (u : Directions n), 0 < a ∧ x = a • u.val :=
  ⟨‖x‖,⟨‖x‖⁻¹ • x,by simp [norm_smul,hx]⟩,norm_pos_iff.mpr hx,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _).symm⟩

theorem smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ A.K.innerSupportFun x :=
  ((isSmoothStrictlyConvex_def _).mp A.smooth).1.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hx)

theorem grad_ne (hx : x ≠ 0) : grad A x ≠ 0 := by
  obtain ⟨a,u,ha,rfl⟩ := ray hx
  rw [on_ray A ha u]
  exact A.X_ne_zero u

theorem chart_ne (hx : x ≠ 0) : chart A x ≠ 0 := by
  obtain ⟨a,u,ha,rfl⟩ := ray hx
  rw [chart_ray A ha u]
  exact smul_ne_zero ha.ne' (dir_ne _)

theorem smooth_grad (hx : x ≠ 0) : ContDiffAt ℝ ∞ (grad A) x := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  exact L.contDiff.contDiffAt.comp _ ((smooth A hx).fderiv_right (by simp))

theorem smooth_chart (hx : x ≠ 0) : ContDiffAt ℝ ∞ (chart A) x :=
  (contDiffAt_id.norm ℝ hx).smul
    ((((smooth_grad A hx).norm ℝ (grad_ne A hx)).inv (norm_ne_zero_iff.mpr (grad_ne A hx))).smul
      (smooth_grad A hx))

theorem inverse_pair : Pair (chart A) (chart A.dual) := by
  refine ⟨fun _ => smooth_chart A,fun _ => smooth_chart A.dual,fun _ => chart_ne A.dual,?_,?_⟩
  · intro x hx
    obtain ⟨a,u,ha,rfl⟩ := ray hx
    rw [chart_ray _ ha,chart_ray _ ha,A.dir_dual']
  · intro x hx
    obtain ⟨a,u,ha,rfl⟩ := ray hx
    rw [chart_ray _ ha,chart_ray _ ha,A.dir_dual]

/-- At the corresponding directions, the polar support is the reciprocal
of the length of the inverse Gauss map, extended by homogeneity. -/
theorem dual_value (hx : x ≠ 0) :
    A.dual.K.innerSupportFun x = ‖x‖ * ‖grad A (chart A.dual x)‖⁻¹ := by
  obtain ⟨a,u,ha,rfl⟩ := ray hx
  rw [chart_ray _ ha,on_ray _ ha,innerSupportFun_smul_of_nonneg _ _ ha.le,norm_smul,
    Real.norm_of_nonneg ha.le,norm_eq_of_mem_sphere u,mul_one]
  rw [← A.h_dir (A.dual.dir u),A.dir_dual']
  rfl

end GaussFlow.Contract
