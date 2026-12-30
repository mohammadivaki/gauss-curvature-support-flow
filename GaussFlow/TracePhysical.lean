import GaussFlow.TraceProjection
import GaussFlow.TraceTransfer
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar

namespace GaussFlow.Radial
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} (A : Body n) (u : Directions n) 

theorem principal {R : Fin n → ℝ} (hR : PrincipalRadii A.h u R) {Z M : ℝ} (hz : 0 < Z)
    (ht : Trace.sumR A.dual (A.dir u) ≤ Z) (hS : A.S u ≤ M) :
    ∀ i, (R i)⁻¹ ∈ Icc (M⁻¹ / Z^(n-1)) Z := by
  obtain ⟨_,_,e,r,_,_,he,hr,_⟩ := Paper.principal_radii_curvatures A.smooth.isC2Plus
    ⟨0,A.inside⟩ u
  obtain ⟨σ,hσ⟩ := hR.permutation hr
  have hb (i) : (R i)⁻¹ ≤ Z := by
    let j := σ i
    have hw := (e.norm_eq_one j)
    have h := differential A u (e j) hw (he j)
    have hu := (ambient A.dual (A.dir u) (e j).val hw).trans ht
    rw [hσ i,inv_le_iff_one_le_mul₀ (hr.1 _),mul_comm]
    exact le_trans ((one_le_div (A.h_pos _)).mpr (A.h_le_X u))
      (h.symm.trans_le (mul_le_mul_of_nonneg_left hu (hr.1 j).le))
  have hd : (∏ i, R i) = A.S u := by
    obtain ⟨δ,hδ⟩ := hR.permutation
      (show PrincipalRadii A.h u ((Trace.model A).radii u) from
        ⟨Trace.strict A u,by
          have hp := (Trace.model A).principal u
          rw [Trace.support] at hp
          exact hp⟩)
    simp_rw [hδ]
    exact (Equiv.prod_comp δ _).trans (Trace.prod A u)
  have hl : M⁻¹ ≤ ∏ i, (R i)⁻¹ := by
    rw [Finset.prod_inv_distrib,hd]
    exact (inv_le_inv₀ ((A.S_pos u).trans_le hS) (A.S_pos u)).mpr hS
  exact fun i => ⟨lower hz (fun j => inv_pos.mpr (hR.1 j)) hb hl i,hb i⟩

end GaussFlow.Radial

namespace GaussFlow.Trace
variable {n : ℕ} {a b d M : ℝ} {D : Set ℝ} {H S : ℝ → Profile n}

theorem physical (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 0 < M)
    (hD : Motion.Window D)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D H S)
    (smooth : ∀ t ∈ D, 0 < t → Local.SmoothOn t H)
    (hh : ∀ t ∈ D, ∀ v, H t v ∈ Icc a b) (hs : ∀ t ∈ D, ∀ v, S t v ∈ Icc d M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ D, ∀ u R, PrincipalRadii (H t) u R →
      ∀ i, (R i)⁻¹ ∈ Icc c C := by
  let _ := directions_nonempty n
  obtain ⟨P,hP,hE⟩ := Polar.of_expander (by omega) hD hf smooth
  have hc : Continuous (F P 0) := by
    have h := continuous P hD hD.start
    exact h.comp_continuous (f:=fun v => ((0:ℝ),v)) (continuous_const.prodMk continuous_id)
      (fun v => ⟨by simp,mem_univ _⟩)
  obtain ⟨Z,hz⟩ := isCompact_range hc |>.bddAbove
  let B := max Z (cutoff (C n a b M) (K n a b d) (expn n))
  have hB : 0 < B := cutoff_pos.trans_le (le_max_right ..)
  refine ⟨M⁻¹/B^(n-1),B,by positivity,hB,?_⟩
  intro t ht u R hR i
  have hh' (s) (h : s ∈ Icc 0 t) : ∀ v, P.h s v ∈ Icc a b := by
    rw [(hP _ (hD.slab ht h)).1]
    exact hh _ (hD.slab ht h)
  have hs' (s) (h : s ∈ Icc 0 t) : ∀ v, P.S s v ∈ Icc d M := by
    rw [(hP _ (hD.slab ht h)).2]
    exact hs _ (hD.slab ht h)
  have ht' (v) : F P t v ≤ B :=
    uniform_bound P v hn ha hb hd hM hD hE ht hh' hs' (fun y => hz ⟨y,rfl⟩)
  rw [← (hP _ ht).1] at hR
  exact Radial.principal (P.B t) u hR hB (ht' _) (hs' t (right_mem_Icc.mpr
    (hD.nonneg _ ht)) u).2 i

end GaussFlow.Trace
