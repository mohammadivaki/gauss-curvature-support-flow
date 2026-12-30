import GaussFlow.DualFlow
import RadiiFlow.Comparison

/-! # Uniqueness for the contracting support equation (1.5)

As in RadiiFlow.Comparison, one compares logarithms of support
functions. For the contraction the logarithmic speed is the negative
reciprocal of the critical expansion rate.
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

def reciprocal (n : ℕ) (h s : ℝ) := (RadiiFlow.rate (Critical.index n) 1 h s)⁻¹

theorem reciprocal_eq (n : ℕ) (h s : ℝ) :
    reciprocal n h s = s⁻¹ / h^(n+2) := by
  rw [reciprocal,RadiiFlow.rate,show 1 - Critical.index n = ((n+2:ℕ):ℝ) by
    unfold Critical.index; push_cast; ring,Real.rpow_natCast,one_mul,mul_inv,div_eq_mul_inv,mul_comm]

theorem reciprocal_pos (F : ContractsOn D H S) {t : ℝ} (ht : t ∈ D) (u : Directions n) :
    0 < reciprocal n (H t u) (S t u) := by
  rw [reciprocal_eq]
  exact div_pos (inv_pos.mpr ((F _ ht).1.pos le_rfl _)) (pow_pos ((F _ ht).2 _).1 _)

theorem log_derivative (F : ContractsOn D H S) (hT : Icc 0 T ⊆ D)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (u : Directions n) :
    HasDerivWithinAt (fun r => Real.log (H r u))
      (-(reciprocal n (H t u) (S t u))) (Iio t) t := by
  obtain ⟨hp,hd⟩ := (F t (hT ⟨ht.1.le,ht.2⟩)).2 u
  have he := hd.log hp.ne'
  rw [div_div,← pow_succ] at he
  rw [reciprocal_eq,← neg_div]
  exact he.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsLT ht.1)
    fun _ hx => hT ⟨hx.1,hx.2.le.trans ht.2⟩)

theorem compare {J : Set ℝ} (hT : Icc 0 T ⊆ D) (hT' : Icc 0 T ⊆ J)
    (F : ContractsOn D H S) (E : ContractsOn J G R)
    (ch : ContinuousOn H.uncurry (slab (Sphere n) T))
    (cg : ContinuousOn G.uncurry (slab (Sphere n) T))
    (cr : ContinuousOn (fun w : ℝ × Sphere n => reciprocal n (G w.1 w.2) (R w.1 w.2))
      (slab (Sphere n) T))
    (hi : ∀ u, H 0 u ≤ G 0 u) :
    ∀ t ∈ Icc 0 T, ∀ u, H t u ≤ G t u := by
  let B := fun w : ℝ × Sphere n => reciprocal n (G w.1 w.2) (R w.1 w.2)
  let q := 1 + (n:ℝ) - Critical.index n
  obtain ⟨C,hC⟩ := (slab_compact (Sphere n) T).bddAbove_image
    (continuousOn_const.mul cr : ContinuousOn (fun w => q * B w) (slab (Sphere n) T))
  have hh (w) (hw : w ∈ slab (Sphere n) T) : 0 < H.uncurry w := ((F _ (hT hw.1)).2 w.2).1
  have hg (w) (hw : w ∈ slab (Sphere n) T) : 0 < G.uncurry w := ((E _ (hT' hw.1)).2 w.2).1
  have htest : ContinuousOn (logTest C H G) (slab (Sphere n) T) :=
    ((continuous_const.mul continuous_fst).rexp.continuousOn).mul
      ((ch.log (fun w hw => (hh w hw).ne')).sub (cg.log (fun w hw => (hg w hw).ne')))
  intro s hs u
  have h₀ : ∀ v, logTest C H G (0,v) ≤ 0 := by
    intro v
    have hu := ((F 0 (hT ⟨le_rfl,hs.1.trans hs.2⟩)).2 v).1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (Real.log_le_log hu (hi v)))
  suffices hh' : logTest C H G (s,u) ≤ 0 by
    have he := nonpos_of_mul_nonpos_right hh' (Real.exp_pos _)
    exact (Real.log_le_log_iff ((F s (hT hs)).2 u).1 ((E s (hT' hs)).2 u).1).mp
      (sub_nonpos.mp he)
  refine upper_barrier htest h₀ ?_ (s,u) ⟨hs,mem_univ _⟩
  intro t ht v hm hv
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  let a := RadiiFlow.rate (Critical.index n) 1 (H t v) (S t v)
  let b := RadiiFlow.rate (Critical.index n) 1 (G t v) (R t v)
  let l := Real.log (H t v) - Real.log (G t v)
  have hl : 0 < l := pos_of_mul_pos_right hv (Real.exp_pos _).le
  have ha : 0 < a := inv_pos.mp (reciprocal_pos F (hT ht') v)
  have hb : 0 < b := inv_pos.mp (reciprocal_pos E (hT' ht') v)
  have hc : a ≤ Real.exp (q*l) * b := rate_at_max (F t (hT ht')).1 (E t (hT' ht')).1
    (fun x => ((F t (hT ht')).2 x).1) (fun x => ((E t (hT' ht')).2 x).1)
    (φ:=fun _ => 1) (fun _ => one_pos) (u:=v)
    (fun x => le_of_mul_le_mul_left (hm x) (Real.exp_pos _)) _
  have hdiff : b⁻¹-a⁻¹ ≤ q*l*b⁻¹ := by
    apply rate_difference (inv_pos.mpr hb)
    rw [← div_eq_mul_inv,le_div_iff₀ ha,inv_mul_le_iff₀ hb,mul_comm b]
    exact hc
  have hbound : q * b⁻¹ ≤ C := hC ⟨(t,v),⟨ht',mem_univ _⟩,rfl⟩
  have hd : HasDerivWithinAt (fun r => Real.exp (-C * r))
      (Real.exp (-C*t) * -C) (Iio t) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt (s:=Iio t))
  refine ⟨_,hd.mul ((log_derivative F hT ht v).sub (log_derivative E hT' ht v)),?_⟩
  change Real.exp (-C*t) * -C * l + Real.exp (-C*t) * (-a⁻¹ - -b⁻¹) ≤ 0
  rw [mul_assoc, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
    linarith only [hdiff,mul_le_mul_of_nonneg_right hbound hl.le])

theorem reciprocal_cont (F : ContractsOn D H S)
    (ch : ContinuousOn H.uncurry (D ×ˢ univ)) (cs : ContinuousOn S.uncurry (D ×ˢ univ)) :
    ContinuousOn (fun w : ℝ × Sphere n => reciprocal n (H w.1 w.2) (S w.1 w.2))
      (D ×ˢ univ) := by
  simp only [reciprocal_eq]
  exact (cs.inv₀ (fun w hw => ((F _ hw.1).1.pos le_rfl w.2).ne')).div
    (ch.pow _) (fun w hw => (pow_pos ((F _ hw.1).2 w.2).1 _).ne')

end GaussFlow.Contract
