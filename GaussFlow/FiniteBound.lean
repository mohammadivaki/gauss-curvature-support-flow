import GaussFlow.CriticalPosition
import GaussFlow.Cone
import UnifiedFlow.WeakStart

/-!
# Support bounds on finite intervals at the critical exponent

The auxiliary clock fixes the volume of the polar. The estimate on
p. 2154 bounds the dilation rate. The initial ball then supplies the
base of the cone in Proposition 4.8.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow

open UnifiedFlow.Image
open CurvatureImageIterations (E translate linearImage translate_eq_vadd supportOnSphere
  HasOriginInInterior hasOriginInInterior_linearImage hasOriginInInterior_translate_neg)

namespace GaussFlow.Critical

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K J L : ConvexBody (Ambient n)}


open RadiiFlow.Parabolic UnifiedFlow.Bounds

def ceiling (n : ℕ) :=
  volume.real (closedBall (0 : Ambient n) (2 * ((n+1:ℕ):ℝ)))

theorem slice_ceiling (hn : 0 < n) {a : ℝ} {h : Profile n}
    (H : Slice (index n) a (one n) K h) :
    supportFn K = h ∧ V h = vol K ∧ vol K ≤ ceiling n := by
  have he : supportFn K = h := by
    funext u
    refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr (fun x hx => H.supp.inner_le hx u)) ?_
    obtain ⟨x,hx,hxu⟩ := (H.supp u).1
    rw [← hxu]
    exact ConvexBody.inner_le_innerSupportFun u.val hx
  have hv : V h = vol K := by
    rw [← he]
    change volume.real (Convex.wulffShape (fun u : Sphere n => K.innerSupportFun u.val)) = _
    rw [Convex.wulffShape_innerSupportFun_eq]
    rfl
  refine ⟨he,hv,Affine.volume_bound (show 2 ≤ n+1 by omega)
    (santalo_of_centered H.interior ?_) ((unit_iff K).mpr ?_)⟩
  · rw [he]; exact H.center
  · rw [he]; exact H.norm

variable {T : ℝ} {z : ℝ → Spherical.Space n}

theorem finite_lower {h σ : ℝ → Profile n} {q : ℝ}
    (hT : 0 < T) (E : NormalizedOn n (index n) (one n) (Ico 0 T) h σ)
    (hq : 0 ≤ q) (hb : ∀ t ∈ Ico 0 T, RadiiFlow.eta (one n) (h t) (σ t) ≤ q)
    (hc : Continuous (h 0)) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Ico 0 T, ∀ u, a ≤ h t u := by
  let : Nonempty (Sphere n) := directions_nonempty n
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hp := ((E 0 h₀).2 u).1
  refine ⟨h 0 u / Real.exp (q*T),div_pos hp (Real.exp_pos _),?_⟩
  intro t ht v
  let f (s : ℝ) := h s v * Real.exp (q*s)
  let d (s : ℝ) := (RadiiFlow.speed (index n) (one n v) (h s v) (σ s v) -
    h s v * RadiiFlow.eta (one n) (h s) (σ s)) * Real.exp (q*s) +
    h s v * (Real.exp (q*s) * q)
  have hd (s) (hs : s ∈ Ico (0:ℝ) T) : HasDerivWithinAt f (d s) (Ico 0 T) s := by
    have hg : HasDerivAt (fun t => q*t) q s := by
      simpa only [mul_one] using! (hasDerivAt_id' s).const_mul q
    exact ((E _ hs).2 v).2.mul hg.exp.hasDerivWithinAt
  have hm : MonotoneOn f (Ico 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) (fun s hs =>
      (hd s hs).continuousWithinAt) (fun s hs =>
        ((hd s (interior_subset hs)).hasDerivAt
          (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    rw [((hd s hs').hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
    have hv := ((E s hs').2 v).1
    have hg : 0 ≤ RadiiFlow.speed (index n) (one n v) (h s v) (σ s v) :=
      (mul_pos (mul_pos (one_pos _ _) (Real.rpow_pos_of_pos hv _))
        ((E s hs').1.pos le_rfl v)).le
    have he := mul_nonneg (add_nonneg hg (mul_nonneg hv.le (sub_nonneg.mpr (hb _ hs'))))
      (Real.exp_pos (q*s)).le
    unfold d
    linear_combination he
  have he := hm h₀ ht ht.1
  simp only [f,mul_zero,Real.exp_zero,mul_one] at he
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  exact (hu (mem_univ v)).trans (he.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hq)) (((E _ ht).2 v).1.le)))

theorem finite_support (hn : 0 < n) (hT : 0 < T)
    (F : Trajectory n (index n) (fun _ => 1) (Ico 0 T) z)
    (hm : UnitMoment (index n) (fun _ => 1) (z 0))
    (hinit : Centered (index n) (one n) (supp z 0)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Ico 0 T, ∀ u, supp z t u ∈ Icc a b := by
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hs : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hy : SmoothPath (Ico 0 T) (supp z) := ⟨z,F.cont,F.diff hs,fun _ _ => rfl⟩
  obtain ⟨_,hB⟩ := normalized_slices hn (one_cont n) (one_pos n) (convex_Ico _ _) h₀ F.times
    hy F.eqn hm.1 hm.2 hinit
  let q := ((n:ℝ)+1) * ceiling n / mass (dω n) (one n)
  have hc : 0 ≤ ceiling n := ENNReal.toReal_nonneg
  have hM : 0 < mass (dω n) (one n) := (mass_one n).symm ▸ mass_pos_one n
  have hq : 0 ≤ q := by unfold q; positivity
  have hb (t) (ht : t ∈ Ico (0:ℝ) T) : RadiiFlow.eta (one n) (supp z t) (dens n z t) ≤ q := by
    obtain ⟨K,hK⟩ := hB t ht
    obtain ⟨_,he,hv⟩ := slice_ceiling hn hK
    have hu := integral_volume ⟨z t,rfl⟩ hK.pos (F.eqn t ht).1
    change mixed (dω n) (supp z t) (dens n z t) / mass (dω n) (one n) ≤ _
    rw [← hu,he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hM.le
  obtain ⟨a,ha,hl⟩ := finite_lower hT F.eqn hq hb (Spherical.Space.S n (z 0)).continuous
  obtain ⟨b,_,h⟩ := Cone.upper n ha (ceiling n)
  refine ⟨a,b,ha,fun t ht u => ⟨hl t ht u,?_⟩⟩
  obtain ⟨K,hK⟩ := hB t ht
  obtain ⟨he,_,hv⟩ := slice_ceiling hn hK
  rw [← he]
  exact h K (fun v => (hl _ ht v).trans_eq (congrFun he v).symm) hv _

end GaussFlow.Critical
