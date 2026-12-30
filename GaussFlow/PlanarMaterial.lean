module

public import GaussFlow.PlanarPower
public import UnifiedFlow.CurvatureMaterial

/-! # The two material evolution equations of Lemma 9.1

We use a principal orthonormal frame. K is the determinant of the
Weingarten map, cof its diagonal cofactor and Θ = φ h^(2-p).
The derivatives in time keep the initial label fixed.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic RadiiFlow.EvolutionTensor
open Spherical.Newton Homotopy LabelFlow Spherical.Space Continuation
open UnifiedFlow UnifiedFlow.Material UnifiedFlow.GRW
open Pinching Estimates Estimates.Least RadiiFlow.Gauss GuanMa GuanMa.Parallel

namespace GaussFlow

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {B : Body n} {u : Directions n} {p : ℝ} {f : Spherical.Space n}
    {D : Set ℝ} {t : ℝ} {Y : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {s : ℝ → Ambient n → ℝ}

namespace Evolution

/-- Curvature evaluated in the local orthonormal frame of the normal sphere. -/
def curvature (B : Body n) (u : Directions n) (s : ℝ → Ambient n → ℝ)
    (r : ℝ) (v : Sphere n) := matrixPk n (operator B u s r v.val)

/-- At the point in question the trace contracts the diagonal of the
Hessian of the speed against the cofactor matrix. -/
def traceSpeed (B : Body n) (u : Directions n) (p : ℝ) (f : Spherical.Space n) :=
  ∑ i, cof B u i * hessM B u i i (chartSpeed B u p f)

def traceSquare (B : Body n) (u : Directions n) :=
  ∑ i, cof B u i * κ B u i ^ 2

private theorem det_derivative (hs : B.Strict) (A : Newton.Mat n) :
    fderiv ℝ (matrixPk n) (diag (κ B u)) A =
      ∑ i, cof B u i * A i i := by
  have he : fderiv ℝ (matrixPk n) (diag (κ B u)) A / K B u =
      ∑ i, A i i / κ B u i := by
    rw [density_differential]
    exact top_first (fun a => k_pos B u a hs) (Newton.diagonal A)
  rw [div_eq_iff (K_pos B u hs).ne'] at he
  rw [he,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [cof_eq B u i hs]; ring

variable [Nonempty (Fin n)]

/-- This determinant is the product of the principal curvatures on the
part of the moving patch on which the frame is regular. -/
theorem curvature_principal (H : Data D p f Y ν s t B) (u : Directions n)
    (r : ℝ) (hr : r ∈ D) (v : Sphere n) (hv : 0 < regular u v.val) :
    ∃ R, PrincipalRadii (Motion.support Y r) v R ∧
      curvature B u s r v = ∏ i, (R i)⁻¹ := by
  obtain ⟨R,hR,hA⟩ := H.operator_principal u r hr v hv
  refine ⟨R,hR,?_⟩
  rw [curvature,hA.matrixPk_eq,pk_top]
  rfl

private theorem curvature_time (H : Data D p f Y ν s t B) (y : Sphere n) :
    let u := ν t y
    HasDerivWithinAt (fun r => curvature B u s r (ν r y))
      (-traceSpeed B u p f - Θ B p f u.val / K B u * traceSquare B u) D t := by
  let u := ν t y
  let A : Newton.Mat n := fun i j =>
    -hessM B u i j (chartSpeed B u p f) - Θ B p f u.val / K B u * contraction B u i j
  have hd : HasDerivWithinAt (fun r => operator B u s r (ν r y).val) A D t := by
    refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => ?_
    have h := H.expanded_time i j y
    rw [compact_eq B _ p f i j H.hom H.strict] at h
    exact h
  have hd' := ((matrixPk_smooth n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t hd
  apply hd'.congr_deriv
  rw [H.shape_at u,det_derivative H.strict,traceSpeed,traceSquare,Finset.mul_sum,
    ← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold A
  rw [contraction_eq B u i i H.strict]
  simp only [δ,ite_true,κ]
  ring

private theorem h_time (H : Data D p f Y ν s t B) (y : Sphere n) :
    let u := ν t y
    HasDerivWithinAt (fun r => Motion.support Y r (ν r y))
      (Θ B p f u.val / K B u - ⟪Y t y,gradM B u (chartSpeed B u p f)⟫) D t := by
  dsimp only
  apply (H.support_time y).congr_deriv
  rw [supportDot,Material.speed_eq B _ p f H.hom,chart_gradient B _ p f H.hom H.strict,
    H.inner_gradient y rfl]
  rfl

private theorem phi_time (H : Data D p f Y ν s t B) (y : Sphere n) :
    let u := ν t y
    HasDerivWithinAt (fun r => Spherical.Space.S n f (ν r y))
      (-d (Estimates.Spatial.extSupport f) u.val (gradM B u (chartSpeed B u p f))) D t := by
  dsimp only
  have hs : ContDiffAt ℝ ∞ (Estimates.Spatial.extSupport f) (ν t y).val :=
    Spherical.Space.smooth f (ν t y)
  have he := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t (H.normal y)
  rw [map_neg,← chart_gradient B _ p f H.hom H.strict] at he
  exact he.congr (fun _ _ => (extend_dir _ _).symm) (extend_dir _ _).symm

/-- The material equation of the speed on p. 2158. -/
theorem speed_time (H : Data D p f Y ν s t B) (y : Sphere n) :
    let u := ν t y
    let h := Motion.support Y t u
    let φ := Spherical.Space.S n f u
    let V := chartSpeed B u p f
    HasDerivWithinAt (fun r => Spherical.Space.S n f (ν r y) *
      Motion.support Y r (ν r y) ^ (2-p) / curvature B u s r (ν r y))
      (Material.diffusion B u p f V + (φ * h ^ (2-p))^2 / K B u ^ 3 * traceSquare B u +
        φ^2 * (2-p) * h ^ (3-2*p) / K B u ^ 2 -
        φ * (2-p) * h ^ (1-p) / K B u * ⟪Y t y,gradM B u V⟫ -
        h ^ (2-p) / K B u * d (Estimates.Spatial.extSupport f) u.val (gradM B u V)) D t := by
  let u := ν t y
  have hk : curvature B u s t u = K B u := by rw [curvature,H.shape_at,matrixPk_diag]; rfl
  have ht := H.sol.positive t H.atTime u
  have hh := h_time H y
  have hK := curvature_time H y
  dsimp only at hh hK ⊢
  rw [H.theta,← hk] at hh hK
  have he := DistancePower.speed (φ:=fun r => Spherical.Space.S n f (ν r y))
    (h:=fun r => Motion.support Y r (ν r y)) (K:=fun r => curvature B u s r (ν r y))
    ht (hk.symm ▸ K_pos B u H.strict) (phi_time H y) hh hK
  rw [hk] at he
  rw [Material.diffusion,H.theta]
  exact he

omit [Nonempty (Fin n)] in
private theorem position_time (H : Data D p f Y ν s t B) (y : Sphere n) :
    let u := ν t y
    HasDerivWithinAt (fun r => Y r y) ((Θ B p f u.val / K B u) • u.val) D t := by
  obtain ⟨k,hk,hR,hx⟩ := H.sol.equation t H.atTime y
  have hr : PrincipalRadii (fun u : Sphere n => s t u.val) (ν t y) (fun i => (k i)⁻¹) := by
    simp_rw [H.values _ H.atTime]
    exact hR
  have he := (H.sol.components H.window le_rfl H.geom H.values H.atTime y).1
  rw [H.speed_eq,Material.speed_eq B _ p f H.hom] at he
  rw [← H.motion_h y,curvature_ratio le_rfl hk,sigma,
    ← Newton.density_eq n (H.geom.spatial H.atTime) hr] at hx
  dsimp only
  rw [he]
  exact hx

/-- The diagonal entry of the intrinsic Hessian of the power of |F|,
computed on the second order jet of a principal geodesic. -/
def positionHessian (B : Body n) (u : Directions n) (x : Ambient n) (a : ℝ) (i : Fin n) :=
  deriv (deriv (fun s => ‖DistancePower.jet x (direction B u i) u.val (κ B u i) s‖ ^ a)) 0

omit [Nonempty (Fin n)] in
/-- The distance equation on p. 2157. The ambient dimension is n+1. -/
theorem distance_time (H : Data D p f Y ν s t B) (y : Sphere n) (a : ℝ) :
    let u := ν t y
    let x := Y t y
    let h := Motion.support Y t u
    let θ := Θ B p f u.val
    HasDerivWithinAt (fun r => ‖Y r y‖ ^ a)
      (θ / K B u ^ 2 * (∑ i, cof B u i * positionHessian B u x a i) +
        ((n:ℝ)+1) * a * ‖x‖ ^ (a-2) * h * θ / K B u -
        a * ‖x‖ ^ (a-2) * θ / K B u ^ 2 * (∑ i, cof B u i) -
        a * (a-2) * ‖x‖ ^ (a-4) * θ / K B u ^ 2 *
          (∑ i, cof B u i * ⟪x,direction B u i⟫^2)) D t := by
  let u := ν t y
  have hx : 0 < ‖Y t y‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hh := H.sol.positive _ H.atTime u
    rw [show u = ν t y from rfl,H.motion_h,he,inner_zero_left] at hh
    exact lt_irrefl _ hh
  have hd := DistancePower.derivative a (position_time H y) hx
  dsimp only
  apply hd.congr_deriv
  rw [real_inner_smul_right,← H.motion_h y]
  refine DistancePower.contracted (K_pos B u H.strict) (fun i => k_pos B u i H.strict)
    (fun i => cof_eq B u i H.strict) ?_
  intro i
  rw [H.motion_h y]
  exact DistancePower.jet_hessian a hx
    (show ‖direction B u i‖ = 1 from (basis B u).norm_eq_one i) _ _

end Evolution

/-- Lemma 9.1 for a smooth solution of (1.1), at each material label. -/
theorem lemma_9_1 [Nonempty (Fin n)]
    (hy : Solves n p (Spherical.Space.S n f) D Y ν)
    (hD : Window D) (ht : t ∈ D) :
    ∃ s B, Data D p f Y ν s t B ∧ ∀ y : Sphere n,
      let u := ν t y
      let x := Y t y
      let h := Motion.support Y t u
      let φ := Spherical.Space.S n f u
      let θ := Θ B p f u.val
      let V := chartSpeed B u p f
      let a := 2+(n:ℝ)-p
      PrincipalRadii (Motion.support Y t) u (B.radii u) ∧
      θ = φ * h ^ (2-p) ∧ h = ⟪x,u.val⟫ ∧
      HasDerivWithinAt (fun r => ‖Y r y‖ ^ a)
        (θ / K B u ^ 2 * (∑ i, cof B u i * Evolution.positionHessian B u x a i) +
          ((n:ℝ)+1) * a * ‖x‖ ^ (a-2) * h * θ / K B u -
          a * ‖x‖ ^ (a-2) * θ / K B u ^ 2 * (∑ i, cof B u i) -
          a * (a-2) * ‖x‖ ^ (a-4) * θ / K B u ^ 2 *
            (∑ i, cof B u i * ⟪x,direction B u i⟫^2)) D t ∧
      HasDerivWithinAt (fun r => Spherical.Space.S n f (ν r y) *
        Motion.support Y r (ν r y) ^ (2-p) / Evolution.curvature B u s r (ν r y))
        (Material.diffusion B u p f V + (φ * h ^ (2-p))^2 / K B u ^ 3 * Evolution.traceSquare B u +
          φ^2 * (2-p) * h ^ (3-2*p) / K B u ^ 2 -
          φ * (2-p) * h ^ (1-p) / K B u * ⟪Y t y,gradM B u V⟫ -
          h ^ (2-p) / K B u * d (Estimates.Spatial.extSupport f) u.val (gradM B u V)) D t := by
  obtain ⟨s,B,H⟩ := data_exists hy hD ht
  exact ⟨s,B,H,fun y => ⟨H.radii _,H.theta _,H.motion_h y,
    Evolution.distance_time H y _,Evolution.speed_time H y⟩⟩

end GaussFlow
