module

public import GaussFlow.TraceBody
public import GaussFlow.TraceNewton

/-! # Constants in the differential inequality of Lemma 4.5 -/
@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open UnifiedFlow
variable {n : ℕ} {a b d D H S : ℝ} {r : Fin n → ℝ}

def low (n : ℕ) (b D : ℝ) := (b^(n+1)*D)⁻¹
def growth (n : ℕ) (a d : ℝ) := low n a d * (((n:ℝ)+1) / a)
def decayRate (n : ℕ) (b D : ℝ) := low n b D / ((n:ℝ)*D)^(expn n)

theorem growth_pos (n : ℕ) (ha : 0 < a) (hd : 0 < d) : 0 < growth n a d := by
  unfold growth low
  positivity

theorem rate_pos (hn : 1 < n) (hb : 0 < b) (hD : 0 < D) : 0 < decayRate n b D := by
  unfold decayRate low
  positivity

theorem numerical (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hD : 0 < D)
    (hh : H ∈ Icc a b) (hs : S ∈ Icc d D) (hr : ∀ i, 0 < r i) (hp : (∏ i, r i) = S) :
    (H^(n+1)*S)⁻¹ * (total r * (((n:ℝ)+1) / H - invSum r)) ≤
      total r * (growth n a d - decayRate n b D * (total r)^(expn n)) := by
  have ht : 0 ≤ total r := Finset.sum_nonneg fun i _ => (hr i).le
  have hH := ha.trans_le hh.1
  have hS := hd.trans_le hs.1
  have hm : low n b D ≤ (H^(n+1)*S)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (mul_le_mul (pow_le_pow_left₀ hH.le hh.2 _)
      hs.2 hS.le (by positivity))
  have hM : (H^(n+1)*S)⁻¹ ≤ low n a d := by
    unfold low
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul (pow_le_pow_left₀ ha.le hh.1 _) hs.1 hd.le (by positivity))
  rw [mul_left_comm,mul_sub]
  apply mul_le_mul_of_nonneg_left _ ht
  apply sub_le_sub
  · exact mul_le_mul hM (div_le_div_of_nonneg_left (by positivity) ha hh.1)
      (by positivity) (by unfold low; positivity)
  · rw [decayRate,div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul hm (eq_4_2 hn hr hD (hp.trans_le hs.2)) (by positivity) (by positivity)

def floorS (n : ℕ) (a b d : ℝ) := a^(n+2) * (b⁻¹)^(n+2) * d

theorem floor_pos (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    0 < floorS n a b d := by unfold floorS; positivity

theorem polar (A : Polar.Body n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hD : 0 < D)
    (hh : ∀ u, A.h u ∈ Icc a b) (hs : ∀ u, A.S u ∈ Icc d D)
    (u : Directions n) :
    A.dual.h u ∈ Icc b⁻¹ a⁻¹ ∧ A.dual.S u ∈ Icc (floorS n b a D)⁻¹ (floorS n a b d)⁻¹ := by
  obtain ⟨hl,hu,hx⟩ := A.polar_bounds ha hh u
  refine ⟨⟨hl,hu.trans hx⟩,?_,?_⟩
  · have hh' := A.transfer_back ha hh (fun v => (hs v).2) u
    simpa [floorS] using (inv_le_inv₀ (floor_pos n hb ha hD)
      (inv_pos.mpr (A.dual.S_pos u))).mpr hh'
  · have hh' : floorS n a b d ≤ (A.dual.S u)⁻¹ := by
      rw [A.inverse_density]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ ha.le (hh _).1 _)
        (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
        (pow_nonneg (A.h_pos _).le _)) (hs _).1 hd.le
          (mul_nonneg (pow_nonneg (A.h_pos _).le _) (pow_nonneg (A.dual.h_pos _).le _))
    simpa using (inv_le_inv₀ (inv_pos.mpr (A.dual.S_pos u)) (floor_pos n ha hb hd)).mpr hh'

end GaussFlow.Trace
