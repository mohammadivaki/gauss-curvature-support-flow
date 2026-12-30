import GaussFlow.WindowInitial
import GaussFlow.DissipationFrame

/-! # The two time variables on a comparison interval -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

open CurvatureImageIterations (linearImage unitBall supportOnSphere_unitBall
  supportOnSphere_eq_innerSupportFun)
open RadiiFlow.Parabolic

variable {hn : 0 < n} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    (F : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (U : Unscale n (Critical.index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u)


open Dissipation

variable (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (he : Escapes P) {x y : ℝ} (hb : separated (exponent n) b x y)


include F U in
theorem growth (t : ℝ) (ht : 0 ≤ t) : HasDerivAt a (a t * E C t) t := by
  rw [eq_eta F ht]
  exact U.growth t ht

include F U in
theorem growth_mono : MonotoneOn a (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun v hv => (growth F U v hv).continuousAt.continuousWithinAt
  · exact fun v hv => (growth F U v (interior_subset hv)).differentiableAt.differentiableWithinAt
  intro v hv
  rw [(growth F U v (interior_subset hv)).deriv]
  exact (mul_pos (U.pos _) (positive F (interior_subset hv))).le

include F U in
theorem longer {α β : ℝ} (hα : 0 ≤ α) (hab : α < β) :
    1 + E C 0 * (β-α) ≤ (a α)⁻¹ * a β := by
  obtain ⟨q,hq,h⟩ := exists_hasDerivAt_eq_slope a (fun v => a v * E C v) hab
    (fun s hs => (growth F U s (hα.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => growth F U s (hα.trans hs.1.le))
  have hq' := hα.trans hq.1.le
  have hf : a α * E C 0 ≤ a q * E C q := mul_le_mul
    (growth_mono F U hα hq' hq.1.le) (monotone F (show (0:ℝ) ∈ Ici 0 by simp) hq' hq') (positive F le_rfl).le
    (U.pos _).le
  have hs := (le_div_iff₀ (sub_pos.mpr hab)).mp (hf.trans_eq h)
  rw [le_inv_mul_iff₀ (U.pos α)]
  linarith

include U in
theorem nonneg_time (ht : t ∈ D) : 0 ≤ r t := by
  have h : r t ∈ r '' D := ⟨t,ht,rfl⟩
  rw [U.range] at h
  exact h

def shifted (a r : ℝ → ℝ) (n : ℕ) (b t : ℝ) :=
  t + (a (r t))⁻¹ ^ (-exponent n) * b

include F U in
theorem shifted_cont :
    ContinuousOn (shifted a r n b) D := by
  intro v hv
  have h := (growth F U _ (nonneg_time U hv)).continuousAt.comp (U.clock v hv).continuousAt
  exact (continuousAt_id.add (((h.inv₀ (U.pos _).ne').rpow_const
    (Or.inl (inv_pos.mpr (U.pos _)).ne')).mul continuousAt_const)).continuousWithinAt

def rescaled (n : ℕ) {D : Set ℝ} (P : Polar.Family n D)
    (T : Ambient n ≃ₗ[ℝ] Ambient n) (t : ℝ) (a r : ℝ → ℝ) (ha : ∀ s, 0 < a s) :=
  dilate (Transform.family T P) t ((a (r t))⁻¹ ^ (-exponent n)) (inv_pos.mpr (ha (r t)))

include F U H in
theorem value {v : ℝ} (h : shifted a r n v t ∈ D) (u : Directions n) :
    (rescaled n P T t a r U.pos).h v u =
      ((a (r t))⁻¹ * a (r (shifted a r n v t))) * height T C (r (shifted a r n v t)) u := by
  unfold shifted at h ⊢
  rw [rescaled,dilate_h,frame_value P F U H T h,mul_assoc]
  rfl

include F U H in
theorem at_zero (ht : t ∈ D) (u : Directions n) :
    (rescaled n P T t a r U.pos).h 0 u = height T C (r t) u := by
  rw [rescaled,dilate_h,mul_zero,add_zero,frame_value P F U H T ht,
    inv_mul_cancel_left₀ (U.pos _).ne']
  rfl

end GaussFlow.Window
