module

public import GaussFlow.AndrewsCorrespondenceRadius
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Time integration commutes with the angular radius operator. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped ContDiff

namespace GaussFlow.AndrewsCorrespondence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000


def Smooth (T : ℝ) (H : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => H z.2 z.1) (univ ×ˢ Ico 0 T)

def accumulated (H : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, H s θ

variable {T t : ℝ} {H : ℝ → ℝ → ℝ}

theorem Smooth.space (h : Smooth T H) (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (H t) := by
  apply contDiffOn_univ.mp
  exact ContDiffOn.comp (f := fun x : ℝ => (x, t)) h
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ => ⟨mem_univ _, ht⟩)

theorem Smooth.time (h : Smooth T H) (θ : ℝ) :
    ContinuousOn (fun s => H s θ) (Ico 0 T) := by
  unfold Smooth at h
  exact h.continuousOn.comp (f := fun s : ℝ => (θ, s))
    (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨mem_univ _, hs⟩)

theorem Smooth.angular (h : Smooth T H) : Smooth T (fun s => deriv (H s)) := by
  unfold Smooth at *
  have hu : UniqueDiffOn ℝ (univ ×ˢ Ico 0 T : Set (ℝ × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ico _ _)
  have hd := (h.fderivWithin (m := ∞) hu (by simp)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))
  refine hd.congr ?_
  rintro ⟨x, s⟩ hxs
  have hh := ((h.differentiableOn (by simp)) (x, s) hxs).hasFDerivWithinAt
  have hi : HasDerivAt (fun y : ℝ => (y, s)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  exact (hh.comp_hasDerivAt x hi (show ∀ᶠ y in 𝓝 x, (y, s) ∈ (univ ×ˢ Ico 0 T : Set (ℝ × ℝ)) from
    Eventually.of_forall fun _ => ⟨mem_univ _, hxs.2⟩)).deriv

theorem Smooth.radii (h : Smooth T H) : Smooth T (fun s => radius (H s)) := by
  have h₂ := h.angular.angular
  unfold Smooth at *
  exact h₂.add h

private theorem sub_time (ht : t ∈ Ico 0 T) : uIcc 0 t ⊆ Ico 0 T := by
  rw [uIcc_of_le ht.1]
  exact fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩

theorem Smooth.integrable (h : Smooth T H) (ht : t ∈ Ico 0 T) (θ : ℝ) :
    IntervalIntegrable (fun s => H s θ) volume 0 t :=
  ((h.time θ).mono (sub_time ht)).intervalIntegrable

theorem Smooth.accumulated_space (h : Smooth T H) (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (accumulated H t) := by
  unfold Smooth at h
  apply contDiffOn_univ.mp
  exact ContDiffOn.parametric_intervalIntegral (f := fun θ s => H s θ) (n := ⊤)
    isOpen_univ (h.mono (prod_mono (Subset.refl _) (sub_time ht)))

theorem Smooth.accumulated_angular (h : Smooth T H) (ht : t ∈ Ico 0 T) :
    deriv (accumulated H t) = accumulated (fun s => deriv (H s)) t := by
  funext θ
  obtain ⟨M, hM⟩ := ((isCompact_closedBall θ 1).prod (isCompact_uIcc (a := 0) (b := t)))
    |>.exists_bound_of_continuousOn ((show ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ => deriv (H z.2) z.1) (univ ×ˢ Ico 0 T) from h.angular).continuousOn.mono
        (prod_mono (subset_univ _) (sub_time ht)))
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => H s x) (F' := fun x s => deriv (H s) x)
    (bound := fun _ => M) (closedBall_mem_nhds θ one_pos)
    (Eventually.of_forall fun x => (h.integrable ht x).def'.aestronglyMeasurable)
    (h.integrable ht θ) (h.angular.integrable ht θ).def'.aestronglyMeasurable
    (Eventually.of_forall fun s hs x hx => hM (x, s) ⟨hx, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s hs x _ =>
      ((h.space (sub_time ht (uIoc_subset_uIcc hs))).differentiable (by simp) x).hasDerivAt)
  exact hh.2.deriv

theorem Smooth.accumulated_radius (h : Smooth T H) (ht : t ∈ Ico 0 T) (θ : ℝ) :
    radius (accumulated H t) θ = accumulated (fun s => radius (H s)) t θ := by
  rw [radius, h.accumulated_angular ht, h.angular.accumulated_angular ht]
  exact (intervalIntegral.integral_add (h.angular.angular.integrable ht θ)
    (h.integrable ht θ)).symm

theorem Smooth.accumulated_time (h : Smooth T H) (ht : t ∈ Ico 0 T) (θ : ℝ) :
    HasDerivWithinAt (fun s => accumulated H s θ) (H t θ) (Ico 0 T) t := by
  rcases ht.1.eq_or_lt with he|hlt
  · subst t
    have Hs : Ico 0 T ∈ 𝓝[>] (0:ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT ht.2) Ioo_subset_Ico_self
    have hm : StronglyMeasurableAtFilter (fun s => H s θ) (𝓝[>] (0:ℝ)) volume :=
      ⟨_, Hs, (h.time θ).aestronglyMeasurable measurableSet_Ico⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0)
      (h.integrable ht θ) hm ((h.time θ 0 ht).mono_of_mem_nhdsWithin Hs)).mono
        Ico_subset_Ici_self
  · have Hs : Ico 0 T ∈ 𝓝 t := Ico_mem_nhds hlt ht.2
    have hm : StronglyMeasurableAtFilter (fun s => H s θ) (𝓝 t) volume :=
      ⟨_, Hs, (h.time θ).aestronglyMeasurable measurableSet_Ico⟩
    exact (intervalIntegral.integral_hasDerivAt_right (h.integrable ht θ)
      hm ((h.time θ).continuousAt Hs)).hasDerivWithinAt

theorem accumulated_difference {v : ℝ → ℝ} {a : ℝ}
    (h : Smooth T H) (θ : ℝ)
    (hv : ∀ s ∈ Ico 0 T, HasDerivWithinAt v (a * H s θ) (Ico 0 T) s)
    (ht : t ∈ Ico 0 T) : v t = v 0 + a * accumulated H t θ := by
  have hs : Icc 0 t ⊆ Ico 0 T := by simpa [ht.1] using sub_time ht
  have hc : ContinuousOn v (Icc 0 t) :=
    fun s hst => (hv s (hs hst)).continuousWithinAt.mono hs
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc
    (f' := fun s => a * H s θ)
    (fun s hst => (hv s (hs (Ioo_subset_Icc_self hst))).hasDerivAt
      (Ico_mem_nhds hst.1 (hst.2.trans ht.2))) ((h.integrable ht θ).const_mul a)
  rw [intervalIntegral.integral_const_mul] at hi
  rw [accumulated, hi]
  ring

end GaussFlow.AndrewsCorrespondence
