module

public import GaussFlow.HolderCompose

/-! # Hölder regularity of the inverse Gauss map in local coordinates -/

public section
noncomputable section

open scoped NNReal ContDiff Topology
open Set TauCeti CurvatureImageIterations

namespace GaussFlow.Holder

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Coordinatewise Hölder regularity gives the same regularity for the vector. -/
theorem holder_vector {d m k : ℕ} {α : ℝ≥0} (ha : α ≤ 1) {U : Set (E (d + 1))}
    (hU : IsOpen U) {F : E (d + 1) → E (m + 1)}
    (hF : ∀ i, IsLocHolderContDiff α k (fun x => F x i) U) :
    IsLocHolderContDiff α k F U := by
  have heq : F = fun x => ∑ i : Fin (m + 1), F x i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun x => eq_sum_smul_single (F x)
  rw [heq]
  exact isLocHolderContDiff_sum ha hU Finset.univ fun i _ =>
    isLocHolderContDiff_comp_clm
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) hU (hF i)

variable {d k : ℕ} {α : ℝ≥0}

local notation "Ed" => E (d + 1)

private def jac (f : Ed → Ed) (x : Ed) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i

private theorem jac_inv {U V : Set Ed} (hU : IsOpen U) (hV : IsOpen V)
    {f g : Ed → Ed} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g V)
    (hm : MapsTo g V U) (hi : ∀ x ∈ V, f (g x) = x)
    {x : Ed} (hx : x ∈ V) : jac f (g x) * jac g x = 1 := by
  have hfg := ((hf.contDiffAt (hU.mem_nhds (hm hx))).differentiableAt one_ne_zero).hasFDerivAt.comp
    x ((hg.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have heq : f ∘ g =ᶠ[𝓝 x] id := Filter.eventually_of_mem (hV.mem_nhds hx) hi
  have hder := hfg.unique ((hasFDerivAt_id x).congr_of_eventuallyEq heq)
  ext i j
  have happ := congrArg (fun L : Ed →L[ℝ] Ed => (L (EuclideanSpace.single j 1)) i) hder
  change (fderiv ℝ f (g x) (fderiv ℝ g x (EuclideanSpace.single j 1))) i =
    EuclideanSpace.single j (1 : ℝ) i at happ
  rw [eq_sum_smul_single (fderiv ℝ g x (EuclideanSpace.single j 1)), map_sum] at happ
  simp only [Matrix.mul_apply, jac, Matrix.of_apply, Matrix.one_apply]
  simpa [Finset.sum_apply, Pi.single_apply, mul_comm, eq_comm] using happ

private theorem holder_of_jac (ha : α ≤ 1) {V : Set Ed} (hV : IsOpen V)
    {g : Ed → Ed} (hg : ContDiffOn ℝ 1 g V)
    (hj : ∀ i j, IsLocHolderContDiff α k (fun x => jac g x i j) V) :
    IsLocHolderContDiff α (k + 1) g V := by
  apply holder_vector ha hV
  intro i
  let P : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
  refine isLocHolderContDiff_succ_of_forall_single ha hV
    (P.contDiff.comp_contDiffOn hg) fun j => ?_
  refine isLocHolderContDiff_congr hV (fun x hx => ?_) (hj i j)
  have hc := P.hasFDerivAt.comp x
    ((hg.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  change jac g x i j = fderiv ℝ (P ∘ g) x (EuclideanSpace.single j 1)
  rw [hc.fderiv]
  rfl

/-- A local C¹ right inverse of a map of class C^{k+1,α} has the same regularity.
Differentiate the identity and apply the inverse matrix formula at each order. -/
theorem inverse_holder (ha : α ≤ 1) {U V : Set Ed} (hU : IsOpen U) (hV : IsOpen V)
    {f g : Ed → Ed} (hf : IsLocHolderContDiff α (k + 1) f U)
    (hg : ContDiffOn ℝ 1 g V) (hm : MapsTo g V U) (hi : ∀ x ∈ V, f (g x) = x) :
    IsLocHolderContDiff α (k + 1) g V := by
  have hfg : ∀ {x}, x ∈ V → jac f (g x) * jac g x = 1 := fun hx =>
    jac_inv hU hV (hf.1.of_le (by exact_mod_cast Nat.succ_pos k)) hg hm hi hx
  have hrec : ∀ l ≤ k + 1, IsLocHolderContDiff α l g V := by
    intro l
    induction l with
    | zero => exact fun _ => isLocHolderContDiff_of_contDiffOn_succ ha hV hg
    | succ l ih =>
      intro hl
      have hgl := ih ((Nat.le_succ l).trans hl)
      have hfl := isLocHolderContDiff_of_le ha hl hU hf
      let A : Ed → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun x => jac f (g x)
      have hA : ∀ i j, IsLocHolderContDiff α l (fun x => A x i j) V := fun i j =>
        comp_holder_scalar ha hV hU (f := fun y => jac f y i j)
          (isLocHolderContDiff_comp_clm (EuclideanSpace.proj i) hU
            (isLocHolderContDiff_fderiv_apply hU hfl (EuclideanSpace.single j 1))) hgl hg hm
      have hdet : ∀ x ∈ V, (A x).det ≠ 0 :=
        fun _ hx => Matrix.det_ne_zero_of_right_inverse (hfg hx)
      refine holder_of_jac ha hV hg fun i j =>
        isLocHolderContDiff_congr hV (fun x hx => ?_)
          (isLocHolderContDiff_matrix_inv ha hV hA hdet i j)
      change (jac f (g x))⁻¹ i j = jac g x i j
      rw [Matrix.inv_eq_right_inv (hfg hx)]
  exact hrec _ le_rfl

end GaussFlow.Holder
