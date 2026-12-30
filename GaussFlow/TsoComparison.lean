module

public import GaussFlow.TsoRate

/-! # Integration of the minimum inequality on p. 2143 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

variable {n : ℕ} {a b p t T : ℝ} {H S : ℝ → Profile n}

namespace Tso

open RadiiFlow.Estimates

variable {φ : Profile n}

/-- We integrate at the spatial minimum and then pass to the last time
using the continuity of the density on the closed interval. -/
theorem comparison (hn : 0 < n) (hT : 0 < T)
    (hf : ExpandsOn n p φ (Icc 0 T) H S) (hs : Local.SmoothOn T H)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : 0 < a)
    (hh : ∀ t ∈ Icc 0 T, ∀ u, H t u ∈ Icc a b) :
    ∃ v, (∀ u, quotient p b φ H S 0 v ≤ quotient p b φ H S 0 u) ∧
      ∀ t ∈ Icc 0 T, ∀ u, 1 / (Lower.loss n p a b * t + 1 / quotient p b φ H S 0 v) ≤
        quotient p b φ H S t u := by
  let : Nonempty (Sphere n) := directions_nonempty n
  let Q := quotient p b φ H S
  let L := Lower.loss n p a b
  let F (z : ℝ × Sphere n) := (Q z.1 z.2)⁻¹ - L*z.1
  have ht₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have ho : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hp (s) (hz : s ∈ Icc 0 T) (v) : 0 < Q s v := pos hf hφ₀ hz (hh _ hz _).2
  have hb (s) (hz : s ∈ Icc 0 T) (u) : 0 < 2*b - H s u := by
    linarith [(hh _ hz u).2,((hf _ hz).2 u).1]
  have hL : 0 < L := loss_pos hn p ha (ha.trans_le ((hh _ ht₀ (Classical.arbitrary _)).1.trans
    (hh _ ht₀ (Classical.arbitrary _)).2))
  let D := Ico 0 T ×ˢ (univ : Set (Sphere n))
  obtain ⟨ch,cs⟩ := (Local.SmoothOn.path hT hs).joint hn le_rfl
    (σ := S) (fun _ hz => (hf _ (Ico_subset_Icc_self hz)).1)
  have cq : ContinuousOn Q.uncurry D := by
    refine (((hφ.comp continuous_snd).continuousOn.mul (ch.rpow_const (p := 2-p)
      (fun z hz => Or.inl ((hf _ (Ico_subset_Icc_self hz.1)).2 z.2).1.ne'))).mul cs).div
      (continuousOn_const.sub ch) ?_
    exact fun z hz => (hb _ (Ico_subset_Icc_self hz.1) z.2).ne'
  have cf : ContinuousOn F D :=
    (cq.inv₀ (fun z hz => (hp _ (Ico_subset_Icc_self hz.1) z.2).ne')).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  have cq₀ : Continuous (Q 0) := cq.comp_continuous
    (continuous_const.prodMk continuous_id) (fun u => ⟨ho,mem_univ _⟩)
  obtain ⟨v,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty cq₀.continuousOn
  let B := (Q 0 v)⁻¹
  have hB : 0 < B := inv_pos.mpr (hp _ ht₀ v)
  have he (t) (ht : t ∈ Ico 0 T) (u) : F (t,u) ≤ B := by
    have hc := cf.mono (prod_mono_left (Icc_subset_Ico_right ht.2))
    refine upper_barrier (F := F) (T := t) hc ?_ ?_ (t,u) ⟨⟨ht.1,le_rfl⟩,mem_univ _⟩
    · intro w
      simp only [F,mul_zero,sub_zero]
      exact inv_anti₀ (hp _ ht₀ v) (hm (mem_univ w))
    intro s hz w hmax _
    have hi : s ∈ Ioo 0 T := ⟨hz.1,hz.2.trans_lt ht.2⟩
    have hpos := hp _ (Ioo_subset_Icc_self hi)
    have hmin (x : Sphere n) : Q s w ≤ Q s x :=
      (inv_le_inv₀ (hpos x) (hpos w)).mp ((sub_le_sub_iff_right (L*s)).mp (hmax x))
    obtain ⟨d,hd,hd'⟩ := differential hn hT hf hs hφ₀ ha hh hi w hmin
    refine ⟨_,((hd.inv (hpos w).ne').sub ((hasDerivAt_id' s).const_mul L)).hasDerivWithinAt,?_⟩
    rw [mul_one,sub_nonpos,div_le_iff₀ (pow_pos (hpos w) 2)]
    exact neg_le.mpr (by rw [← neg_mul]; exact hd')
  refine ⟨v,fun u => hm (mem_univ u),?_⟩
  intro t ht u
  have hbound : F (t,u) ≤ B := by
    rcases ht.2.eq_or_lt with h|h
    · subst t
      have hH : ContinuousOn (fun s => H s u) (Icc 0 T) :=
        fun s hz => ((hf s hz).2 u).2.continuousWithinAt
      have hS := Polar.density_continuous hT hφ₀ hf hs u
      have hQ : ContinuousOn (fun s => Q s u) (Icc 0 T) :=
        ((continuousOn_const.mul (hH.rpow_const
          (fun _ hz => Or.inl ((hf _ hz).2 u).1.ne'))).mul hS).div
          (continuousOn_const.sub hH) (fun _ hz => (hb _ hz u).ne')
      have hc : ContinuousOn (fun s => F (s,u)) (Icc 0 T) :=
        (hQ.inv₀ (fun _ hz => (hp _ hz u).ne')).sub (continuousOn_const.mul continuousOn_id)
      apply le_of_tendsto (((hc _ ht).tendsto).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ico_mem_nhdsLT hT) Ico_subset_Icc_self)))
      filter_upwards [Ico_mem_nhdsLT hT] with s hz using he s hz u
    exact he _ ⟨ht.1,h⟩ u
  rw [one_div,one_div]
  exact (inv_le_comm₀ (add_pos_of_nonneg_of_pos (mul_nonneg hL.le ht.1) hB)
    (hp _ ht u)).mpr (sub_le_iff_le_add'.mp hbound)

end Tso
end GaussFlow
