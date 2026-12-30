module
public import GaussFlow.MonotoneImage
public import GaussFlow.MonotoneA

/-!
# Equation (5.1) and Lemma 5.3 for B

The last factor in (5.1) is nonnegative by (3.3). The derivative
of B has the sign of 1-p. Thus for p > 1 the monotone increasing
quantity is log B divided by 1-p.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}

namespace Trajectory

/-- The cancellation in (5.1), with q = V₁(K,ΛK) and w = V(ΛK). -/
private theorem cancellation {v w m : ℝ} (hn : 0 < n) (hv : 0 < v) (hw : 0 < w)
    (hm : 0 < m) (a u p q : ℝ) :
    a * (u/v - ((n:ℝ)+1)^2 * v/m) * (v/w)^n + a *
      (n * (v/w)^(n-1) * ((u*w - v *
        ((((n:ℝ)+1)/n) * (w/v) * u - (1-p)*((n:ℝ)+1)^2/n * (v*q/m)
          - ((n:ℝ)+1)^2*p/n * (v*w/m))) / w^2)) =
      (1-p) * (a * (v/w)^n) * (((n:ℝ)+1)^2 * v/m * (q/w-1)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : (v/w)^(n-1) = (v/w)^n / (v/w) := by
    rw [eq_div_iff (div_pos hv hw).ne',← pow_succ,Nat.sub_add_cancel hn]
  rw [he]
  field_simp
  ring

def rateB (p : ℝ) (φ : Profile n) (K : ℝ → ConvexBody (Ambient n)) (t : ℝ) :=
  ((n:ℝ)+1)^2 * vol (K t) / M p φ K t *
    (mix (K t) (image p φ (K t)) / vol (image p φ (K t)) - 1)

variable (F : Trajectory p φ D K S)
include F

theorem invariantB_pos (ha : Admissible p φ (K 0)) (ht : t ∈ D) :
    0 < invariantB p φ (K t) :=
  mul_pos (F.invariantA_pos ht ha) (pow_pos (div_pos (F.volume_pos ht) (F.image_pos ha ht)) _)

theorem invariantB_cont (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    ContinuousOn (fun s => invariantB p φ (K s)) D := by
  have hv := UnifiedFlow.Image.continuous_vol (n := n)
  exact (F.invariantA_cont ha hc).mul (((hv.comp_continuousOn F.continuous).div
    (hv.comp_continuousOn (F.image_cont ha)) (fun _ hs => (F.image_pos ha hs).ne')).pow n)

theorem eq_5_1 (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ interior D) : HasDerivAt (fun s => invariantB p φ (K s))
      ((1-p) * invariantB p φ (K t) * rateB p φ K t) t := by
  have hu := interior_subset ht
  have hd := (F.volume_deriv ht).fun_div (F.lemma_5_2 ha hc ht) (F.image_pos ha hu).ne'
  apply ((F.invariantA_deriv ha hc ht).fun_mul (hd.fun_pow n)).congr_deriv
  exact cancellation F.dim (F.volume_pos hu) (F.image_pos ha hu) (F.M_pos hu) _ _ _ _

theorem logB_deriv (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≠ 1) (ht : t ∈ interior D) :
    HasDerivAt (fun s => Real.log (invariantB p φ (K s)) / (1-p)) (rateB p φ K t) t := by
  have hp' : 1-p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hb := F.invariantB_pos ha (interior_subset ht)
  apply (((F.eq_5_1 ha hc ht).log hb.ne').div_const (1-p)).congr_deriv
  field_simp

theorem rateB_nonneg (ha : Admissible p φ (K 0)) (ht : t ∈ D) : 0 ≤ rateB p φ K t := by
  have hi := F.full ht
  have ha' := F.admissible ha ht
  have I := image_spec F.dim hi F.weight F.pos ha'
  have h := (remark_3_6 F.dim hi F.weight F.pos ha' I).2.2.1
  exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (F.volume_pos ht).le) (F.M_pos ht).le)
    (sub_nonneg.mpr ((one_le_div (F.image_pos ha ht)).mpr h))

theorem rateB_eq_zero (ha : Admissible p φ (K 0)) (ht : t ∈ D) :
    rateB p φ K t = 0 ↔ image p φ (K t) = K t := by
  have hi := F.full ht
  have ha' := F.admissible ha ht
  have I := image_spec F.dim hi F.weight F.pos ha'
  have h := (remark_3_6 F.dim hi F.weight F.pos ha' I).2.2.2.2
  have hr := div_pos (mul_pos (by positivity : 0 < ((n:ℝ)+1)^2)
    (F.volume_pos ht)) (F.M_pos ht)
  rw [rateB,mul_eq_zero,or_iff_right hr.ne',sub_eq_zero,div_eq_one_iff_eq (F.image_pos ha ht).ne',h]

theorem logB_nonneg (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≠ 1) (ht : t ∈ interior D) :
    0 ≤ deriv (fun s => Real.log (invariantB p φ (K s)) / (1-p)) t := by
  rw [(F.logB_deriv ha hc hp ht).deriv]
  exact F.rateB_nonneg ha (interior_subset ht)

theorem logB_monotone (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≠ 1) :
    MonotoneOn (fun s => Real.log (invariantB p φ (K s)) / (1-p)) D :=
  monotoneOn_of_deriv_nonneg F.interval
    (((F.invariantB_cont ha hc).log (fun _ hs => (F.invariantB_pos ha hs).ne')).div_const _)
    (fun _ hs => (F.logB_deriv ha hc hp hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => F.logB_nonneg ha hc hp hs)

theorem invariantB_nonneg (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≤ 1) (ht : t ∈ interior D) :
    0 ≤ deriv (fun s => invariantB p φ (K s)) t := by
  have hu := interior_subset ht
  rw [(F.eq_5_1 ha hc ht).deriv]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (F.invariantB_pos ha hu).le) (F.rateB_nonneg ha hu)

theorem invariantB_monotone (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : p ≤ 1) : MonotoneOn (fun s => invariantB p φ (K s)) D :=
  monotoneOn_of_deriv_nonneg F.interval (F.invariantB_cont ha hc)
    (fun _ hs => (F.eq_5_1 ha hc hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => F.invariantB_nonneg ha hc hp hs)

theorem invariantB_antitone (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (hp : 1 ≤ p) : AntitoneOn (fun s => invariantB p φ (K s)) D := by
  apply antitoneOn_of_deriv_nonpos F.interval (F.invariantB_cont ha hc)
    (fun _ hs => (F.eq_5_1 ha hc hs).differentiableAt.differentiableWithinAt)
  intro s hs
  have hu := interior_subset hs
  rw [(F.eq_5_1 ha hc hs).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (F.invariantB_pos ha hu).le)
    (F.rateB_nonneg ha hu)

/-- Lemma 5.3 for log B divided by 1-p. -/
theorem lemma_5_3_logB (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (h : LogNormalization p φ) (hp : p ≠ 1) :
    MonotoneOn (fun s => Real.log (B p φ (K s)) / (1-p)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => Real.log (B p φ (K s)) / (1-p)) t := by
  rw [← invariantB_eq h]
  exact ⟨F.logB_monotone ha hc hp,fun _ ht => F.logB_nonneg ha hc hp ht⟩

/-- Lemma 5.3 for B, including the weighted range −(n+1) ≤ p ≤ −n. -/
theorem lemma_5_3_B (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (h : LogNormalization p φ) (hp : p ≤ 1) :
    MonotoneOn (fun s => B p φ (K s)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => B p φ (K s)) t := by
  rw [← invariantB_eq h]
  exact ⟨F.invariantB_monotone ha hc hp,fun _ ht => F.invariantB_nonneg ha hc hp ht⟩

end Trajectory
end GaussFlow.Entropy
