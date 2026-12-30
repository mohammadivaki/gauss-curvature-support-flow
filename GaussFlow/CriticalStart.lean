import GaussFlow.TraceContinuation
import GaussFlow.CriticalLimit
import GaussFlow.FiniteBound
import GaussFlow.CapStart
import UnifiedFlow.WeakStart

/-! # The critical initial value problem and curvature images in §8.2 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow
namespace GaussFlow.Critical
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 200000


variable {n : ℕ} {Z : Surface n}

theorem start (hn : 0 < n) (hZ : InitialHypersurface Z)
    (h₀ : ∀ u : Sphere n, 0 < Embedding.support Z u)
    (hc : Centered (index n) (one n) (Embedding.support Z)) :
    ∃ (s : Ambient n → ℝ) (z : ℝ → Spherical.Space n), restrictSphere s = Embedding.support Z ∧
      Newton.Smooth s ∧ (∀ u : Sphere n, 0 < s u.val) ∧
      supp z 0 = scaledInitial (index n) (fun _ => 1) s ∧
      Started hn (index n) (fun _ => 1) z ∧ Centered (index n) (one n) (supp z 0) := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hp : ∀ u : Sphere n, 0 < (fun _ : Ambient n => (1:ℝ)) u.val := one_pos n
  obtain ⟨s,hs,hpos,hstrict,he⟩ := Motion.initial_support hZ h₀
  have he' : restrictSphere s = Embedding.support Z := he
  have hcent (w : ℝ → Spherical.Space n) (hi : supp w 0 = scaledInitial (index n) (fun _ => 1) s) :
      Centered (index n) (one n) (supp w 0) := by
    have hr : 0 < factor (index n) (one n) (restrictSphere s) :=
      RadiiFlow.Entropy.scale_pos (dω n) continuous_const hp hs.cont hpos _
    rw [hi]
    rw [← he'] at hc
    exact centered_scale hc hpos hr
  have hb (t) (ht : 0 < t) (w : ℝ → Spherical.Space n)
      (hi : supp w 0 = scaledInitial (index n) (fun _ => 1) s)
      (hm : UnitMoment (index n) (fun _ => 1) (w 0))
      (F : ∀ b ∈ Ioo 0 t, Slab n (index n) (fun _ => 1) b w) :
      Nonempty ((Orbit.Model n hn).Bounds (w '' Ico 0 t)) := by
    obtain ⟨a,b,ha,hh⟩ := finite_support hn ht (Trajectory.finite F) hm (hcent w hi)
    obtain ⟨l,R,hl,hr,hR⟩ := finite_radii hn ht F ha hh
    exact Regularity.bounds_ico hn le_rfl hφ hp ht F hl hr hR
  obtain ⟨z,hinit,hf,E⟩ := UnifiedFlow.normalized_global hn le_rfl hφ hp hs hpos hstrict hb
  exact ⟨s,z,he',hs,hpos,hinit,⟨hf,E⟩,hcent z hinit⟩

theorem launch (hn : 0 < n) {K : ConvexBody (Ambient n)}
    (hs : K.IsSmoothStrictlyConvex) (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hc : Centered (index n) (one n) (Bounds.profile K)) :
    ∃ (z : ℝ → Spherical.Space n) (C L : ℝ → ConvexBody (Ambient n)),
      Image.Family hn (index n) (one n) z C L ∧ ∃ c : ℝ, 0 < c ∧ C 0 = c • K := by
  obtain ⟨Z,hZ,hz⟩ := GaussFlow.Entropy.initial_surface hs hi
  have h₀ (u : Sphere n) : 0 < Embedding.support Z u := by
    rw [hz]
    exact (K.innerSupportFun_pos_iff hi).mpr (norm_ne_zero_iff.mp (by simp))
  obtain ⟨s,z,he,hsm,hp,hinit,G,hc'⟩ := start hn hZ h₀ (by rw [hz]; exact hc)
  obtain ⟨C,L,P⟩ := Image.family G.evolution hc'
  let r := factor (index n) (one n) (restrictSphere s)
  let _ : Nonempty (Sphere n) := directions_nonempty n
  have hr : 0 < r := RadiiFlow.Entropy.scale_pos (dω n) (one_cont n)
    (one_pos n) hsm.cont hp _
  refine ⟨z,C,L,P,r,hr,ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr ?_⟩
  intro u
  rw [P.support _ le_rfl u,ConvexBody.innerSupportFun_smul hr.le,hinit]
  change r * restrictSphere s u = r * WeakRescale.sh K u
  rw [he,hz]

end GaussFlow.Critical
