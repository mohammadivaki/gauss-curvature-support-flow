module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The eigenvalue estimate for the product in (2.1) -/

@[expose] public section
noncomputable section

open Matrix
open scoped MatrixOrder
namespace GaussFlow.Radial

set_option maxHeartbeats 850000

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ} {G W : Mat n} {k : Fin n → ℝ}

/-- The principal curvatures in a frame orthonormal for the induced metric. -/
def Spectrum (G W : Mat n) (k : Fin n → ℝ) :=
  ∃ P : Mat n, Pᴴ * G * P = 1 ∧ Pᴴ * W * P = diagonal k

theorem spectrum (hG : G.PosDef) (hW : W.PosDef) :
    ∃ k, Spectrum G W k ∧ ∀ i, 0 < k i := by
  let Q := CFC.sqrt G⁻¹
  have he : Q * Q = G⁻¹ := CFC.sqrt_mul_sqrt_self _ hG.inv.posSemidef.nonneg
  have hs : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G⁻¹)).1
  have hu : IsUnit Q := by
    have hu : IsUnit (Q * Q) := he.symm ▸ hG.inv.isUnit
    exact isUnit_of_mul_isUnit_left hu
  have hq : Qᴴ * G * Q = 1 := by
    rw [hs]
    apply hu.mul_left_cancel
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),one_mul,mul_one]
  have h := hW.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  let U := h.1.eigenvectorUnitary
  have hU : (U.val)ᴴ * U.val = 1 := U.property.1
  have hD : U.valᴴ * (Qᴴ * W * Q) * U.val = diagonal h.1.eigenvalues := by
    have hd := h.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hd
    simpa [U,Matrix.star_eq_conjTranspose,Function.comp_def] using hd
  refine ⟨_,⟨Q * U.val,?_,?_⟩,h.eigenvalues_pos⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc (U.valᴴ) Qᴴ G,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Qᴴ * G),hq,one_mul,hU]
  · rw [conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using hD

theorem Spectrum.product (h : Spectrum G W k) : ∏ i, k i = W.det / G.det := by
  obtain ⟨P,hP,hQ⟩ := h
  have hp := congrArg Matrix.det hP
  have hq := congrArg Matrix.det hQ
  simp only [det_mul,det_conjTranspose,star_trivial,det_one,det_diagonal] at hp hq
  have hg : G.det ≠ 0 := by intro hz; simp [hz] at hp
  rw [eq_div_iff hg,← hq]
  linear_combination W.det * hp

theorem Spectrum.entry (h : Spectrum G W k) (i : Fin n) :
    ∃ v : Fin n → ℝ, v ⬝ᵥ (G *ᵥ v) = 1 ∧ v ⬝ᵥ (W *ᵥ v) = k i := by
  obtain ⟨P,hP,hQ⟩ := h
  have he (A : Mat n) :
      (Pᴴ * A * P) i i = P.col i ⬝ᵥ (A *ᵥ P.col i) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,conjTranspose_apply,star_trivial,Matrix.col,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  exact ⟨P.col i,by rw [← he,hP,Matrix.one_apply_eq],by rw [← he,hQ,diagonal_apply_eq]⟩


theorem metric_pos {r : ℝ} (hr : 0 < r) (V : Fin n → ℝ) :
    (r^2 • (1 : Mat n) + vecMulVec V V).PosDef :=
  (PosDef.one.smul (pow_pos hr 2)).add_posSemidef (by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star V)

theorem rayleigh {r : ℝ} (V v : Fin n → ℝ) :
    r^2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((r^2 • (1 : Mat n) + vecMulVec V V) *ᵥ v) := by
  have he : vecMulVec V V *ᵥ v = (V ⬝ᵥ v) • V := by
    funext i
    simp only [Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Matrix.add_mulVec,he,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm v V]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- The upper eigenvalue estimate for (2.1). The radial direction
has the larger metric eigenvalue, and each orthogonal direction has
metric eigenvalue r². -/
theorem Spectrum.upper {r l c : ℝ} {a V : Fin n → ℝ}
    (h : Spectrum (r^2 • (1 : Mat n) + vecMulVec V V) W k)
    (hr : 0 < r) (hl : r ≤ l) (hc : 0 < c)
    (hW : (l / r^3) • W = diagonal a) (ha : ∀ i, a i ≤ c⁻¹) (i : Fin n) :
    k i ≤ c⁻¹ := by
  obtain ⟨v,hv,he⟩ := h.entry i
  have hb := (rayleigh (r:=r) V v).trans_eq hv
  have hg : v ⬝ᵥ v ≤ l / r^3 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = r^2 * (v ⬝ᵥ v) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hb hr.le
      _ ≤ _ := by rwa [one_mul]
  have hx : (l / r^3) * k i ≤ c⁻¹ * (v ⬝ᵥ v) := by
    rw [← he,← smul_eq_mul,← dotProduct_smul,← Matrix.smul_mulVec,hW]
    simp only [dotProduct,Matrix.mulVec_diagonal,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_le_mul_of_nonneg_right (ha j) (sq_nonneg (v j))]
  exact le_of_mul_le_mul_left ((hx.trans (mul_le_mul_of_nonneg_left hg
    (inv_nonneg.mpr hc.le))).trans_eq (mul_comm ..)) (div_pos (hr.trans_le hl) (by positivity))

theorem lower {C D : ℝ} (hC : 0 < C) (hk : ∀ j, 0 < k j) (hu : ∀ j, k j ≤ C)
    (hl : D ≤ ∏ j, k j) (i : Fin n) : D / C ^ (n-1) ≤ k i := by
  rw [div_le_iff₀ (by positivity)]
  have he := Finset.prod_le_prod₀ (s:=Finset.univ.erase i)
    (fun j _ => (hk j).le) (fun j _ => hu j)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at he
  rw [← Finset.mul_prod_erase _ k (Finset.mem_univ i)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left he (hk _).le)

end GaussFlow.Radial
