import GaussFlow.MonotoneRatio
import GaussFlow.FiniteBound
import UnifiedFlow.ImageEntropyLimit

/-!
# Lemmas 7.7 and 7.8 at the critical exponent

The polar volume is fixed by a dilation before applying John.
The Santaló property and the transformation law for the polar volume
give the required uniform bound. Proposition 4.8 then forces
the negative moment to tend to zero.
-/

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

open GaussFlow.Critical (index one index_neg index_ne)

variable (F : Trajectory (index n) (one n) D K S)
include F

theorem critical_normalize (hc : point (index n) (one n) (K 0) = 0) (ht : t ∈ D) :
    ∃ J L : ConvexBody (Ambient n), UnifiedFlow.Image.IsImage (index n) (one n) J L ∧
      vol (K t) * M (index n) (one n) K t = vol J * mass (dω n) (one n) ∧
      logB (index n) (one n) (K t) =
        UnifiedFlow.Image.logB n (index n) (mass (dω n) (one n)) (vol J) (vol L) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  let h := profile (K t)
  let r := RadiiFlow.Entropy.scale (dω n) (one n) (index n) h
  have hh : Continuous h := slice_cont F.flow.conth ht
  have hp : ∀ u, 0 < h u := F.flow.posh _ ht
  have hr : 0 < r := RadiiFlow.Entropy.scale_pos _ F.weight F.pos hh hp _
  let J := r • K t
  have he : profile J = fun u => r * h u := profile_scale _ hr
  have hi : (0 : Ambient n) ∈ interior (J : Set (Ambient n)) :=
    interior_of_gap (by rw [gap_zero,he]; exact fun u => mul_pos hr (hp u))
  have ha : Admissible (index n) (one n) (K 0) := Admissible.of_one (index_ne n) _
  have hct := F.lemma_5_1 ha hc ht
  have hct' := (point_spec F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)).2
  rw [hct,gap_zero] at hct'
  have hm : moment (dω n) (one n) (index n) (profile J) = mass (dω n) (one n) := by
    rw [he]
    exact RadiiFlow.Entropy.normalized_moment F.weight F.pos hh hp (index_neg n).ne
  have hJ : Centered (index n) (one n) (profile J) := by
    rw [he]
    exact centered_scale hct' hp hr
  obtain ⟨L,hL⟩ := UnifiedFlow.Image.exists_image F.dim F.weight F.pos hi hm hJ
  have h0 := point_zero F.dim F.weight F.pos hi hJ
  have hz : shifted (index n) (one n) J = profile J := by rw [shifted,h0,gap_zero]
  have hw : -((n:ℝ)+1) / index n = (1:ℝ) := by
    apply (div_eq_one_iff_eq (index_neg n).ne).mpr
    rw [index,Nat.cast_succ]
  refine ⟨J,L,hL,?_,?_⟩
  · have hA : invariantA (index n) (one n) (K t) = invariantA (index n) (one n) J :=
      (invariantA_scale F.dim (F.full ht) F.weight F.pos (F.admissible ha ht) hct hr).symm
    rw [invariantA,ite_eq_right (index_neg n).ne,invariantA,ite_eq_right (index_neg n).ne,
      hw,Real.rpow_one,Real.rpow_one,F.shifted_eq ha hc ht,hz,hm] at hA
    exact hA
  · have hB : invariantB (index n) (one n) (K t) = invariantB (index n) (one n) J :=
      (invariantB_scale F.dim (F.full ht) F.weight F.pos (F.admissible ha ht) hct hr).symm
    rw [logB,hB,invariantB,invariantA,ite_eq_right (index_neg n).ne,hz,hm,
      normalized_image_eq F.dim F.weight F.pos (Admissible.of_one (index_ne n) _) hL]
    rfl

theorem critical_product_bound (hc : point (index n) (one n) (K 0) = 0) (ht : t ∈ D) :
    vol (K t) * M (index n) (one n) K t ≤ Critical.ceiling n * mass (dω n) (one n) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨J,L,I,he,_⟩ := F.critical_normalize hc ht
  rw [he]
  have h := GaussFlow.Affine.volume_bound (show 2 ≤ n+1 by have := F.dim; omega)
    (Critical.santalo_of_centered I.inside I.balanced) ((Critical.unit_iff J).mpr I.unit)
  exact mul_le_mul_of_nonneg_right h (mass_pos (dω n) F.weight F.pos).le

/-- Proposition 4.8. The base of the cone is a fixed ball in the initial body. -/
theorem critical_volume (ho : Outer K D) :
    Tendsto (fun s : D => vol (K s.val)) atTop atTop := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hh := slice_cont F.flow.conth F.start
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn univ_nonempty hh.continuousOn
  have hp := F.flow.posh 0 F.start v
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨R,_,h⟩ := Cone.upper n hp b
  obtain ⟨s,hs,u,hu⟩ := ho R
  filter_upwards [eventually_ge_atTop (⟨s,hs⟩ : D)] with t ht
  by_contra! hlt
  have hr := h (K t.val) (fun w => (hv (mem_univ w)).trans
    (F.increasing w F.start t.prop (F.time _ t.prop))) hlt.le u
  exact hu.not_ge ((F.increasing u hs t.prop ht).trans hr)

theorem critical_moment_zero (hc : point (index n) (one n) (K 0) = 0) (ho : Outer K D) :
    Tendsto (fun s : D => M (index n) (one n) K s.val) atTop (𝓝 0) := by
  let C := Critical.ceiling n * mass (dω n) (one n)
  have h : Tendsto (fun s : D => C / vol (K s.val)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (F.critical_volume ho)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun s => (F.M_pos s.prop).le)
    (fun s => (le_div_iff₀' (F.volume_pos s.prop)).mpr (F.critical_product_bound hc s.prop))

theorem lemma_7_7_critical (hc : point (index n) (one n) (K 0) = 0) (ho : Outer K D) :
    Tendsto (fun s : D => Real.log (M (index n) (one n) K s.val) / index n) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(F.critical_moment_zero hc ho).eventually
    (gt_mem_nhds (Real.exp_pos (b * index n)))] with s hs
  rw [le_div_iff_of_neg (index_neg n),Real.log_le_iff_le_exp (F.M_pos s.prop)]
  exact hs.le

theorem critical_upper_logB (hc : point (index n) (one n) (K 0) = 0) :
    ∃ b : ℝ, ∀ t ∈ D, logB (index n) (one n) (K t) ≤ b := by
  let : Nonempty (Sphere n) := directions_nonempty _
  by_contra! h
  choose v hv hb using fun i : ℕ => h (i:ℝ)
  choose C L I _ he using fun i => F.critical_normalize hc (hv i)
  obtain ⟨T,E,J,Q,l,ml,hT,hE,_,hJ,hQ,H⟩ := Critical.select F.dim I
  have h₁ : Tendsto (fun i => vol (C (l i))) atTop (𝓝 (vol J)) :=
    (UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hJ).congr'
      (Eventually.of_forall fun i => Critical.volume_map _ (hT (l i)) _)
  have h₂ : Tendsto (fun i => vol (L (l i))) atTop (𝓝 (vol Q)) :=
    (UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hQ).congr'
      (Eventually.of_forall fun i => hE (l i))
  have hl := UnifiedFlow.Image.limit_logB n (index n) (mass_pos (dω n) F.weight F.pos)
    (UnifiedFlow.Image.vol_pos ⟨0,H.inside⟩) (UnifiedFlow.Image.vol_pos H.full) h₁ h₂
  apply (not_tendsto_atTop_of_tendsto_nhds hl)
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp ml.tendsto_atTop)
  exact (hb (l i)).le.trans_eq (he (l i))

theorem lemma_7_8_critical (hc : point (index n) (one n) (K 0) = 0) (ho : Outer K D) :
    ∃ w : ℕ → D, Tendsto w atTop atTop ∧
      Tendsto (fun i => ratio (index n) (one n) (K (w i).val)) atTop (𝓝 1) := by
  obtain ⟨_,h⟩ := F.critical_upper_logB hc
  apply F.ratio_sequence (Admissible.of_one (index_ne n) _) hc (index_ne n) _ h
  simpa only [logRoot,ite_eq_right (index_neg n).ne,M] using F.lemma_7_7_critical hc ho

end Trajectory
end GaussFlow.Entropy
