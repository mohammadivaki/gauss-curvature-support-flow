import GaussFlow.WindowBounds

/-! # Bounds for the normalized trajectory in a fixed frame -/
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



include F U H in
theorem recover (ht : t ∈ D) (ht' : shifted a r n b t ∈ D) (hb : 0 < b)
    (j : ℕ) (u : Directions n) :
    ‖iteratedFDeriv ℝ j (linearImage T.toLinearMap (C (r (shifted a r n b t)))).innerSupportFun u.val‖ ≤
      ‖iteratedFDeriv ℝ j ((rescaled n P T t a r U.pos).B b).K.innerSupportFun u.val‖ := by
  let v := shifted a r n b t
  let Q := rescaled n P T t a r U.pos
  let B := linearImage T.toLinearMap (C (r v))
  let c := (a (r t))⁻¹ * a (r v)
  have hc : 1 ≤ c := by
    have htv : t ≤ v := le_add_of_nonneg_right
      (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr (U.pos _)) _) hb).le
    unfold c
    rw [le_inv_mul_iff₀ (U.pos (r t)),mul_one]
    exact growth_mono F U (nonneg_time U ht) (nonneg_time U ht')
      (U.mono.monotoneOn ht ht' htv)
  have he : (Q.B b).K.innerSupportFun = c • B.innerSupportFun := by
    have e : (Q.B b).K = c • B := by
      apply dist_eq_zero.mp
      rw [← WeakRescale.metric]
      apply dist_eq_zero.mpr
      ext w
      change Q.h b w = (c • B).innerSupportFun w.val
      rw [innerSupportFun_eq_supportFun_toDual,supportFun_smul_eq_mul_of_nonneg
        (zero_le_one.trans hc),← innerSupportFun_eq_supportFun_toDual]
      exact value P F U H T ht' w
    rw [e]
    funext w
    rw [innerSupportFun_eq_supportFun_toDual,supportFun_smul_eq_mul_of_nonneg
      (zero_le_one.trans hc),← innerSupportFun_eq_supportFun_toDual]
    rfl
  have hs : B.IsSmoothStrictlyConvex := by
    obtain ⟨A,hA,_⟩ := slice F (nonneg_time U ht')
    unfold B v
    rw [← hA]
    exact Transform.convex T A
  have hd : ContDiffAt ℝ ∞ B.innerSupportFun u.val :=
    hs.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (EvolutionTensor.unit_ne u))
  change ‖iteratedFDeriv ℝ j B.innerSupportFun u.val‖ ≤
    ‖iteratedFDeriv ℝ j (Q.B b).K.innerSupportFun u.val‖
  rw [he,iteratedFDeriv_const_smul_apply (hd.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le hc)]
  exact le_mul_of_one_le_left (norm_nonneg _) hc

def delay (C : ℝ → ConvexBody (Ambient n)) (b y : ℝ) :=
  2 * radius (exponent n) y 1 b / E C 0

include F hb in
theorem delay_pos : 0 < delay C b y :=
  div_pos (mul_pos (by norm_num)
    (radius_pos (zero_lt_one.trans hb.2.2.2.1) hb.2.2.2.2.1)) (positive F le_rfl)

include F U H hf he hb in
theorem higher (j : ℕ) :
    ∃ M ≥ 0, ∀ T : Ambient n ≃ₗ[ℝ] Ambient n, LinearMap.det T.toLinearMap = 1 →
      ∀ α β : ℝ, 0 < α → α + delay C b y ≤ β →
      (∀ w ∈ Icc α β, ∀ u, height T C w u ∈ Icc x y) →
      (∀ u, 1/2 ≤ height T C β u) →
      ∀ u : Sphere n, ‖iteratedFDeriv ℝ j (linearImage T.toLinearMap (C β)).innerSupportFun u.val‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := interior_estimates P F U H hf he hb j
  refine ⟨M,hM,?_⟩
  intro T hT α β ha hab hh hl u
  have he' : α < β := lt_of_lt_of_le (lt_add_of_pos_right _ (delay_pos F hb)) hab
  have ha' : α ∈ r '' D := by rw [U.range]; exact ha.le
  have hb' : β ∈ r '' D := by rw [U.range]; exact (ha.trans he').le
  obtain ⟨t,ht,rfl⟩ := ha'
  obtain ⟨v,hv,rfl⟩ := hb'
  have htv : t < v := (U.mono.lt_iff_lt ht hv).mp he'
  have hd := duration P F U H T hT hf he hb ht hv htv
    (hh _ ⟨le_rfl,he'.le⟩) hl (by unfold delay at hab;linarith only [hab])
  have he'' : v ≤ shifted a r n b v := le_add_of_nonneg_right
    (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr (U.pos _)) _) hb.1).le
  have hs : Icc t v ⊆ D := fun w hw =>
    (U.domain.slab hv).2 ⟨(U.domain.slab ht).1.trans hw.1,hw.2⟩
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc htv.le
    ((shifted_cont (b:=b) F U).mono hs) (show v ∈ Icc _ _ from ⟨hd,he''⟩)
  have hi := hh (r w) ⟨U.mono.monotoneOn ht (hs hw) hw.1,U.mono.monotoneOn (hs hw) hv hw.2⟩
  obtain ⟨het,hM'⟩ := h T hT w (hs hw) hi
  have hh' := (recover P F U H T (hs hw) het hb.1 j u).trans (hM' u)
  rwa [hw'] at hh'

end GaussFlow.Window
