import GaussFlow.HarnackSmoothing
import GaussFlow.HarnackRegularity
import RadiiFlow.StretchSmooth

/-!
# Higher derivative estimates for the physical support function

The bounds for the principal radii in §8.2 hold on [b/2,b]. We apply
the interior estimates in homogeneous coordinates and pass to the
right endpoint by continuity of the spatial derivatives.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


open ChristoffelMinkowski.Continuation RadiiFlow.Regularity

variable {n : ℕ} {D I : Set ℝ} {a A b r R t l L : ℝ} (P : Polar.Family n D)

theorem cone_eq (A : Polar.Body n) :
    Spherical.Cone.support (Trace.model A) = A.K.innerSupportFun := by
  funext x
  rw [Spherical.Cone.support,Trace.support,Continuation.unit,ConvexBody.innerSupportFun_smul_of_nonneg
    _ _ (inv_nonneg.mpr (norm_nonneg _))]
  by_cases hx : x = 0
  · simp [hx]
  exact mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hx) _

theorem smooth_support (ht : t ∈ interior D) {x : Ambient n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : Ambient n × ℝ => (P.B q.2).K.innerSupportFun q.1) (x,t) := by
  let g (q : Ambient n × ℝ) := ‖q.1‖ * P.F q.2 (unit q.1)
  have hg : ContDiffAt ℝ ∞ g (x,t) :=
    (contDiffAt_fst.norm ℝ hx).mul
      ((P.smooth _ (interior_subset ht) ⟨_,unit_mem hx⟩).comp
        (f := fun q : Ambient n × ℝ => (q.2,unit q.1)) (x,t)
        (contDiffAt_snd.prodMk ((unit_smooth hx).comp (f := Prod.fst) (x,t) contDiffAt_fst)))
  refine hg.congr_of_eventuallyEq ?_
  have hi : ∀ᶠ q : Ambient n × ℝ in 𝓝 (x,t), q.2 ∈ D :=
    continuousAt_snd.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp ht)
  filter_upwards [hi] with q hq
  unfold g
  rw [P.agrees _ hq]
  conv_lhs => rw [← cone_eq, Spherical.Cone.support,Trace.support]

theorem family (hI : IsOpen I) (hi : I ⊆ D)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (hh : ∀ t ∈ I, ∀ u, P.h t u ∈ Icc r R)
    (hρ : ∀ t ∈ I, ∀ u ρ, PrincipalRadii (P.h t) u ρ → ∀ i, ρ i ∈ Icc l L) :
    Expanding.Family I n (Critical.index n) (fun _ => 1) (min r l) (max R L)
      (fun t => Trace.model (P.B t)) := by
  refine ⟨hI,?_,?_,?_⟩
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    have H := smooth_support P (t:=t) (interior_maximal hi hI ht) (tube_ne hx)
    change ContDiffAt ℝ ∞
      (fun q : Ambient n × ℝ => Spherical.Cone.support (Trace.model (P.B q.2)) q.1) (x,t)
    simp_rw [cone_eq]
    exact H
  · intro t ht
    constructor
    · intro u
      rw [RadiiFlow.Entropy.bodyH,Trace.support]
      exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hh t ht u)
    · intro u i
      have hR : PrincipalRadii (P.h t) u ((Trace.model (P.B t)).radii u) := by
        refine ⟨Trace.strict _ u,?_⟩
        have h := (Trace.model (P.B t)).principal u
        rw [Trace.support] at h
        exact h
      exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (hρ _ ht u _ hR i)
  · have hh' : (fun t => RadiiFlow.Entropy.bodyH (Trace.model (P.B t))) = P.h := by
      funext t u
      rw [RadiiFlow.Entropy.bodyH,Trace.support]
      rfl
    have hs' : (fun t => RadiiFlow.Entropy.bodyS n (Trace.model (P.B t))) = P.S :=
      funext fun t => funext (Trace.density (P.B t))
    unfold Expanding.Equation
    rw [hh',hs']
    exact hf.restrict hi

theorem continuous_norm {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} (j : ℕ) {f : ℝ → E → V}
    (h : ContDiffAt ℝ ∞ f.uncurry (t,x)) :
    ContinuousAt (fun s => ‖iteratedFDeriv ℝ j (f s) x‖) t := by
  induction j generalizing V with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact (Spherical.Space.has_dt (g := f) (h.differentiableAt (by simp))).continuousAt.norm
  | succ j ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    exact ih (Spherical.Space.smooth_dx h)

theorem higher (hn : 0 < n) (hr : 0 < r) (hR : 0 < R)
    (hb : 0 < b) (ha : 0 < a) (hlt : a < A) (j : ℕ) :
    ∃ C ≥ 0, ∀ {D : Set ℝ} (P : Polar.Family n D),
      Lifetime D → ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S →
      Icc 0 b ⊆ D → (∀ t ∈ Icc 0 b, ∀ u, P.h t u ∈ Icc r R) →
      (∀ u, P.h (b/8) u ≤ a) → (∀ u, A ≤ P.h (b/4) u) →
      ∀ t ∈ Icc (3*b/4) b, ∀ u : Sphere n,
        ‖iteratedFDeriv ℝ j (P.B t).K.innerSupportFun u.val‖ ≤ C := by
  by_cases hrR : r ≤ R
  · obtain ⟨l,L,hl,_,h⟩ := smoothing hn hr hR hb ha hlt
    have hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ (fun _ : Ambient n => (1:ℝ)) u.val :=
      fun _ => contDiffAt_const
    have h₀ : min r l ≤ max R L := (min_le_left _ _).trans (hrR.trans (le_max_left ..))
    obtain ⟨C,hC,hall⟩ := Expanding.sphere_estimates hn le_rfl
      (Critical.index n) hφ (fun _ => zero_lt_one) (lt_min hr hl) h₀
      (show 0 < b/8 by positivity) j
    refine ⟨C,hC,?_⟩
    intro D P hD hf hI hh hu hv t ht u
    have sub (s) (hs : s ∈ Ioo (b/2) b) : s ∈ Icc 0 b := ⟨by linarith [hs.1],hs.2.le⟩
    have H := family P (I := Ioo (b/2) b) isOpen_Ioo
      (fun s hs => hI (sub s hs)) hf (fun s hs => hh s (sub s hs))
      (fun s hs => h P hD hf hI hh hu hv s ⟨hs.1.le,hs.2.le⟩)
    have hle (s) (hs : s ∈ Ioo (5*b/8) b) :
        ‖iteratedFDeriv ℝ j (P.B s).K.innerSupportFun u.val‖ ≤ C := by
      have hh := hall H s
        (fun w hw => ⟨by linarith [hs.1,hw.1],by linarith [hs.2,hw.2]⟩) u
      rw [cone_eq] at hh
      exact hh
    have ht₀ : 0 < t := by linarith [ht.1]
    have hi := Polar.interior_time hD.window (hI ⟨ht₀.le,ht.2⟩) ht₀
    have hj : ContDiffAt ℝ ∞
        (fun q : ℝ × Ambient n => (P.B q.1).K.innerSupportFun q.2) (t,u.val) :=
      (smooth_support P hi (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))).comp
        (f := fun q : ℝ × Ambient n => (q.2,q.1)) (t,u.val)
        (contDiffAt_snd.prodMk contDiffAt_fst)
    have hc := continuous_norm j (f := fun s => (P.B s).K.innerSupportFun) (x:=u.val) (t:=t) hj
    refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    have ht' : 5*b/8 < t := by linarith [ht.1]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht')] with s hs hs'
    exact hle s ⟨hs', (show s < t from hs).trans_le ht.2⟩
  · refine ⟨0,le_rfl,?_⟩
    intro D P _ _ _ hh _ _ t ht u
    have h := hh 0 (left_mem_Icc.mpr hb.le) u
    exact (hrR (h.1.trans h.2)).elim

end GaussFlow.Harnack
