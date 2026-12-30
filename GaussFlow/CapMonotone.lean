module

public import GaussFlow.CapInvariant
public import UnifiedFlow.ImageSection

/-! # The value of B at a fixed point in §10

In the time variable of the auxiliary normalization, the p-th moment
is fixed. In the logarithmic case the logarithmic moment is zero.
Lemma 5.3 compares the initial value with the one furnished by §8.1.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open RadiiFlow.Entropy (moment logMoment mass)
open UnifiedFlow
open UnifiedFlow.Image (vol vol_pos)

namespace GaussFlow.Entropy

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p a b : ℝ} {K J : ConvexBody (Ambient n)}
    {C L : ℝ → ConvexBody (Ambient n)} {z : ℝ → Spherical.Space n}

theorem one_B_pos (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    0 < B p (fun _ => 1) K := by
  have ha := A_pos hn hi continuous_const (fun _ => one_pos) (Admissible.of_one hp K)
  exact mul_pos ha (pow_pos (div_pos (vol_pos hi) (vol_pos (one_image hn hp hi).full)) _)

theorem one_shifted (hp : p ≠ 1) (I : Image.IsImage p (fun _ => 1) K J) :
    shifted p (fun _ => 1) K = Image.supportFn K := by
  have he : IsPoint p (fun _ => 1) K 0 := ⟨I.inside,by rw [gap_zero]; exact I.balanced⟩
  rw [shifted,point_eq hp continuous_const (fun _ => one_pos) he,gap_zero]
  rfl

theorem one_image_eq (hn : 0 < n) (hp : p ≠ 1) (I : Image.IsImage p (fun _ => 1) K J) :
    image p (fun _ => 1) K = J := by
  have hj : IsImage p (fun _ => 1) K J := by
    refine ⟨I.full,I.cent,?_⟩
    rw [I.area]
    simp only [density,coefficient,one_shifted hp I,I.unit]
    rfl
  exact (one_image hn hp ⟨0,I.inside⟩).unique hj hn

theorem B_unit_moment (hn : 0 < n) (hp : p ≠ 1) (I : Image.IsImage p (fun _ => 1) K J)
    (hl : p = 0 → logMoment (dω n) (fun _ => 1) (Image.supportFn K) = 0) :
    B p (fun _ => 1) K = Image.B n p (mass (dω n) (fun _ => 1)) (vol K) (vol J) := by
  rw [B,A,one_shifted hp I,one_image_eq hn hp I,I.unit,Image.B,Image.A]
  split_ifs with h
  · simp [hl h,h]
  rfl

theorem logB_tendsto (hn : 0 < n) (hp : p ≠ 1)
    (hi : (interior (K : Set (Ambient n))).Nonempty)
    {D : ℕ → ConvexBody (Ambient n)} (hD : ∀ i, (interior (D i : Set (Ambient n))).Nonempty)
    (hd : Tendsto D atTop (𝓝 K)) :
    Tendsto (fun i => Real.log (B p (fun _ => 1) (D i)) / (1 - p))
      atTop (𝓝 (Real.log (B p (fun _ => 1) K) / (1 - p))) :=
  ((B_tendsto hn hp hi hD hd).log (one_B_pos hn hp hi).ne').div_const _

section Along

variable {hn : 0 < n} (P : Image.Family hn p (fun _ => 1) z C L)
    (hp : p ≠ 1) (hlog : p = 0 → logMoment (dω n) (fun _ => 1) (supp z 0) = 0)

include P hp hlog in
theorem B_family {t : ℝ} (ht : 0 ≤ t) :
    Real.log (B p (fun _ => 1) (C t)) / (1 - p) =
      Image.logB n p (mass (dω n) (fun _ => 1)) (vol (C t)) (vol (L t)) := by
  have hl : p = 0 → logMoment (dω n) (fun _ => 1) (Image.supportFn (C t)) = 0 := by
    intro he
    let _ : Nonempty (Sphere n) := directions_nonempty _
    subst p
    have H := RadiiFlow.Entropy.flow_of_normalized hn P.flow.dim P.flow.contφ P.flow.posφ
      P.flow.path P.flow.motion
    have hl := RadiiFlow.Entropy.logMoment_conserved (μ := dω n) H ht (fun _ hx => hx.1)
    rw [show Image.supportFn (C t) = supp z t from funext (P.support _ ht)]
    exact hl.trans (hlog rfl)
  rw [B_unit_moment hn hp (P.image t ht) hl]
  rfl

include P in
private theorem start_limit {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (C ∘ s) atTop (𝓝 (C 0)) := by
  have hz : Tendsto (z ∘ s) atTop (𝓝 (z 0)) :=
    (P.flow.cont 0 le_rfl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
        (Eventually.of_forall fun i => (hs i).le))
  have hs' := (Spherical.Space.S n).continuous.continuousAt.tendsto.comp hz
  have hr : Tendsto (fun i => WeakRescale.sh (C (s i))) atTop (𝓝 (WeakRescale.sh (C 0))) := by
    rw [show WeakRescale.sh (C 0) = Spherical.Space.S n (z 0) from
      ContinuousMap.ext (P.support 0 le_rfl)]
    exact hs'.congr' (Eventually.of_forall fun i =>
      (ContinuousMap.ext (P.support _ (hs i).le)).symm)
  rw [tendsto_iff_dist_tendsto_zero] at hr ⊢
  simpa only [Function.comp_apply,WeakRescale.metric] using hr

include P hp hlog in
private theorem comparison_at_zero
    (h0 : ∀ u : Sphere n, K.innerSupportFun u.val = supp z 0 u)
    {c : ℝ} (hc : ∀ t, 0 < t →
      Image.logB n p (mass (dω n) (fun _ => 1)) (vol (C t)) (vol (L t)) ≤ c) :
    Real.log (B p (fun _ => 1) K) / (1 - p) ≤ c := by
  have he : K = C 0 := ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr
    (fun u => (h0 u).trans (P.support _ le_rfl u).symm)
  rw [he]
  let s (i : ℕ) := 1 / ((i:ℝ)+1)
  have hs (i : ℕ) : 0 < s i := by unfold s; positivity
  have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := logB_tendsto hn hp ⟨0,(P.image _ le_rfl).inside⟩
    (fun i => ⟨0,(P.image _ (hs i).le).inside⟩) (start_limit P hs ht)
  exact le_of_tendsto h (Eventually.of_forall fun i =>
    (B_family P hp hlog (hs i).le).trans_le (hc _ (hs i)))

end Along

/-- Only volume limits are needed at nonzero p. This includes the
critical exponent, where the normalizing linear maps may vary with time. -/
theorem B_fixed_of_first_fixed (hn : 0 < n) (hp : p ≠ 1) (hp₀ : p ≠ 0)
    (P : Image.Family hn p (fun _ => 1) z C L)
    (hlog : p = 0 → logMoment (dω n) (fun _ => 1) (supp z 0) = 0)
    (h0 : ∀ u : Sphere n, K.innerSupportFun u.val = supp z 0 u)
    (hf : ∃ (J : ConvexBody (Ambient n)) (s : ℕ → ℝ), (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      Tendsto ((vol ∘ C) ∘ s) atTop (𝓝 (vol J)) ∧ Tendsto ((vol ∘ L) ∘ s) atTop (𝓝 (vol J)) ∧
      Image.IsImage p (fun _ => 1) J J) :
    ∃ J : ConvexBody (Ambient n), Image.IsImage p (fun _ => 1) J J ∧ Real.log (B p (fun _ => 1) K) / (1-p) ≤
      Real.log (B p (fun _ => 1) J) / (1-p) := by
  obtain ⟨J,s,hs,ht,hC,hL,I⟩ := hf
  have hm : 0 < mass (dω n) (fun _ => 1) := by
    rw [one_mass]
    exact mul_pos (by positivity) (omega_pos n)
  have hl := Image.limit_logB n p hm (vol_pos I.full) (vol_pos I.full) hC hL
  have hb := (Image.cofinal (P.lemma_5_3 hp).2 hs ht hl).1
  refine ⟨J,I,?_⟩
  rw [B_unit_moment hn hp I (fun h => (hp₀ h).elim)]
  exact comparison_at_zero P hp hlog h0 hb

/-- For the logarithmic moment we pass to the actual bodies, as well
as their volumes, in the first fixed-point sequence of §8.1. -/
theorem B_fixed (hn : 0 < n) (hp : p ≠ 1)
    (F : RadiiFlow.Orbit.Evolution hn p (fun _ => 1) z)
    (hc : Centered p (fun _ => 1) (supp z 0)) (ha : 0 < a)
    (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hlog : p = 0 → logMoment (dω n) (fun _ => 1) (supp z 0) = 0)
    (h0 : ∀ u : Sphere n, K.innerSupportFun u.val = supp z 0 u) :
    ∃ J : ConvexBody (Ambient n), Image.IsImage p (fun _ => 1) J J ∧ Real.log (B p (fun _ => 1) K) / (1-p) ≤
      Real.log (B p (fun _ => 1) J) / (1-p) := by
  obtain ⟨C,L,P⟩ := Image.family F hc
  obtain ⟨J,s,hs,ht,hC,hL,I⟩ := P.first_fixed ha hh hp
  by_cases hp₀ : p ≠ 0
  · exact B_fixed_of_first_fixed hn hp hp₀ P hlog h0 ⟨J,s,hs,ht,
      Image.continuous_vol.continuousAt.tendsto.comp hC,
      Image.continuous_vol.continuousAt.tendsto.comp hL,I⟩
  have hl := logB_tendsto hn hp I.full (fun i => ⟨0,(P.image _ (hs i).le).inside⟩) hC
  refine ⟨J,I,comparison_at_zero P hp hlog h0 ?_⟩
  exact (Image.cofinal (P.lemma_5_3 hp).2 hs ht
    (hl.congr' (Eventually.of_forall fun i => B_family P hp hlog (hs i).le))).1

end GaussFlow.Entropy
