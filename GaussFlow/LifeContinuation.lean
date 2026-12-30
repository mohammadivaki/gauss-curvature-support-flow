import GaussFlow.TraceContinuation
import UnifiedFlow.Maximal

/-!
# Continuation from the estimates of §4

Adapted from M. N. Ivaki's UnifiedFlow/MaximalContinuation.lean and
UnifiedFlow/Maximal.lean, commit 296a144d1abbf5ed486b035048927ce6ebc23e71.
In dimension two the single principal radius equals the curvature
density. In higher dimensions at the critical exponent we use the
trace estimate for the polar body in Lemma 4.5.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow

namespace GaussFlow.Life

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p a b t T c m M : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}

def RadiiEstimate (n : ℕ) (p : ℝ) (φ : Ambient n → ℝ) : Prop :=
  ∀ {a b T : ℝ} {z : ℝ → Spherical.Space n}, 0 < T →
    (∀ s ∈ Ioo 0 T, Slab n p φ s z) → 0 < a →
    (∀ t ∈ Ico 0 T, ∀ u, supp z t u ∈ Icc a b) → UniformBounds (Ico 0 T) z

theorem critical_radii (hn : 0 < n) :
    RadiiEstimate n (Critical.index n) (fun _ => 1) := by
  intro a b T z
  exact Critical.finite_radii hn

theorem planar_radii {φ : Ambient 1 → ℝ} (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere 1, 0 < φ u.val) : RadiiEstimate 1 p φ := by
  intro a b T z hT F ha hh
  have hn : 0 < 1 := Nat.zero_lt_one
  obtain ⟨A,M,hA,hσ⟩ := finite_density hn hφ hp hT F ha hh
  refine ⟨min a A,max b M,lt_min ha hA,
    fun t ht u => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hh t ht u),?_⟩
  intro t ht u r hr i
  obtain ⟨R,hR,he⟩ := ((Trajectory.finite F).eqn _ ht).1 u
  obtain ⟨δ,hδ⟩ := hr.permutation hR
  rw [hδ i,Subsingleton.elim (δ i) 0]
  have he' : R 0 = dens 1 z t u := by simpa [sigma,pk_top] using he
  rw [he']
  exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (hσ t ht u)

variable (F : Nonextendible p (restrictSphere φ) D X ν) (hR : RadiiEstimate n p φ)
include F hR

/-- A bound for the original support gives uniform parabolicity on
each finite interval in the normalized time variable. -/
theorem continuation (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) (hm : 0 < m) (hM : 0 < M)
    (hB : ∀ τ ∈ D, ∀ u, Motion.support X τ u ∈ Icc m M)
    (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hstrict : ∀ u v : Sphere n, ⟪u.val,v.val⟫ = 0 →
      0 < Newton.form s u.val v.val v.val)
    (he : restrictSphere s = Embedding.support (X 0)) :
    ∃ (z : ℝ → Spherical.Space n) (l : ℝ), 0 < l ∧ Started hn p φ z ∧
      supp z 0 = scaledInitial p φ s ∧ ∀ t, 0 ≤ t → ∀ u, l ≤ supp z t u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let f := RadiiFlow.factor p (restrictSphere φ) (restrictSphere s)
  have hf : 0 < f := RadiiFlow.Entropy.scale_pos _ hφ.cont hp hs.cont hpos _
  let c := f⁻¹
  have hc : 0 < c := inv_pos.mpr hf
  let l := m/(M/(m/c))
  have hl : 0 < l := by unfold l; positivity
  have hi {w : ℝ → Spherical.Space n} (hw : supp w 0 = scaledInitial p φ s)
      (u : Sphere n) : c * supp w 0 u = Motion.support X 0 u := by
    rw [hw,Motion.support,← he]
    exact inv_mul_cancel_left₀ hf.ne' _
  have hb (t) (ht : 0 < t) (w : ℝ → Spherical.Space n) (hw : supp w 0 = scaledInitial p φ s)
      (hu : UnitMoment p φ (w 0)) (G : ∀ b ∈ Ioo 0 t, Slab n p φ b w) :
      Nonempty ((Orbit.Model n hn).Bounds (w '' Ico 0 t)) := by
    have hh (r) (hr : r ∈ Ico 0 t) (u) : supp w r u ∈ Icc l (M/c) := by
      obtain ⟨q,hq,hq'⟩ := exists_between hr.2
      exact F.normalized_bounds hn hφ hp hm hM hB hc (hi hw) (G _ ⟨hr.1.trans_lt hq,hq'⟩)
        hu ⟨hr.1,hq⟩ u
    obtain ⟨a,b,ha,h₁,h₂⟩ := hR ht G hl hh
    exact Regularity.bounds_ico hn le_rfl hφ hp ht G ha h₁ h₂
  obtain ⟨w,hw,G,E⟩ := UnifiedFlow.normalized_global hn le_rfl hφ hp hs hpos hstrict hb
  have hu := unit_initial (y := w 0) hφ hp hs hpos hw
  refine ⟨w,l,hl,⟨G,E⟩,hw,fun t ht u => ?_⟩
  have ht' : t ∈ Ico 0 (t+1) := ⟨ht,lt_add_one _⟩
  exact (F.normalized_bounds hn hφ hp hm hM hB hc (hi hw)
    (G _ (ht.trans_lt ht'.2)) hu ht' u).1

/-- No ball contains all the slices of a nonextendible solution. -/
theorem unbounded (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) (M : ℝ) :
    ∃ t ∈ D, ∃ u, M < Motion.support X t u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  by_contra! hu
  have h₀ := F.domain.initial
  have hz := F.flow.surface _ h₀
  have hh := F.flow.positive _ h₀
  obtain ⟨s,hs,hpos,hstrict,he⟩ := Motion.initial_support hz hh
  obtain ⟨S,hf,ch,_⟩ := F.flow.support_flow F.domain.window le_rfl
  have cont := RadiiFlow.Entropy.slice_cont ch h₀
  obtain ⟨m,hm,hl⟩ := isCompact_univ.exists_forall_le' cont.continuousOn (fun u _ => hh u)
  have hB (τ) (hτ : τ ∈ D) (u) : Motion.support X τ u ∈ Icc m M :=
    ⟨(hl u (mem_univ _)).trans (increasing F.domain hf hp u h₀ hτ (F.domain.slab hτ).1),hu τ hτ u⟩
  obtain ⟨v⟩ := directions_nonempty n
  have hM := (hh v).trans_le (hu 0 h₀ v)
  obtain ⟨w,l,hl,G,hw,hh'⟩ := continuation F hR hn hφ hp hm hM hB hs hpos hstrict he
  obtain ⟨J,A,r,U⟩ := G.unscale hs hpos
  have he' : stretched A r (supp w) 0 = Embedding.support (X 0) := by
    have hc : 0 < RadiiFlow.factor p (restrictSphere φ) (restrictSphere s) :=
      RadiiFlow.Entropy.scale_pos _ hφ.cont hp hs.cont hpos _
    funext u
    rw [stretched,U.zero,U.start,hw,← he]
    exact inv_mul_cancel_left₀ hc.ne' _
  obtain ⟨Y,μ,hY,H,hH⟩ := Motion.reparametrize U.domain.window le_rfl (Started.expands U G)
    (fun _ ht => Started.smooth U G hφ ht) hz he'
  obtain ⟨hsub,heq⟩ := F.agrees hφ hp U.domain H hY
  obtain ⟨t,ht,ht'⟩ := Started.unbounded U G hl hh' M
  have h := hu t (hsub ht) v
  rw [Motion.support,heq ht] at h
  exact (ht' v).not_ge ((congrFun (hH ht) v).symm.trans_le h)

/-- The outer sphere stays bounded up to every finite time for
p ≥ n+1, so the support estimate excludes a finite maximal lifetime. -/
theorem infinite (hn : 0 < n) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (h : (n:ℝ)+1 ≤ p) : D = Ici 0 := by
  rcases F.domain with he|⟨T,hT,rfl⟩
  · exact he
  exfalso
  obtain ⟨S,hf,ch,cs⟩ := F.flow.support_flow F.domain.window le_rfl
  obtain ⟨v⟩ := directions_nonempty n
  have h₀ := F.domain.initial
  have hc := RadiiFlow.Entropy.slice_cont ch h₀
  obtain ⟨x,hx⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.cont.continuousOn
  have hx' (u) : Motion.support X 0 u ≤ x := (Real.le_norm_self _).trans (hx _ (mem_univ _))
  have hb' (u : Sphere n) : φ u.val ≤ b := (Real.le_norm_self _).trans (hb u (mem_univ _))
  have hxp := (F.flow.positive _ h₀ v).trans_le (hx' v)
  have hbp := (hp v).trans_le (hb' v)
  let q := p-(n:ℝ)-1
  have hq : 0 ≤ q := by unfold q; linarith
  have ht (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < x^q + t*q*b := by
    have := ht.1
    positivity
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (radius_cont hxp ht)
  obtain ⟨s,hs,u,hh⟩ := unbounded F hR hn hφ hp M
  have hsub := (F.domain.slab hs).2.trans Ico_subset_Icc_self
  exact hh.not_ge ((outer_ball hb' hp hφ.cont hxp hf ch cs hx' F.domain hs
    (fun t h => ht t (hsub h)) rfl u).trans
    ((Real.le_norm_self _).trans (hM s (Ico_subset_Icc_self hs))))

theorem end_support (hn : 0 < n) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val) :
    Tendsto (fun t : D => ⨆ u, Motion.support X t.val u) atTop atTop := by
  obtain ⟨S,hf,_,_⟩ := F.flow.support_flow F.domain.window le_rfl
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨s,hs,u,hu⟩ := unbounded F hR hn hφ hp M
  filter_upwards [eventually_ge_atTop (⟨s,hs⟩ : D)] with t ht
  have hc : Continuous (Motion.support X t.val) := (Embedding.support (X t.val)).continuous
  exact (hu.le.trans (increasing F.domain hf hp u hs t.prop ht)).trans
    (le_ciSup (isCompact_range hc).bddAbove u)

end GaussFlow.Life
