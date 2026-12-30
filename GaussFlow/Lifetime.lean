import GaussFlow.Cone
import GaussFlow.LifeContinuation
import UnifiedFlow.Maximal
import UnifiedFlow.HausdorffBodies

/-! # Comparisons with spheres and escape of the volume, §4 -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow


open RadiiFlow.Motion

namespace GaussFlow
variable {n : ℕ} {p : ℝ} {D : Set ℝ} {X : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n}

/-- The inner disk reaches infinity in finite time when p < 2.
For p ≥ 2 the outer disk stays bounded at every finite time and
Lemmas 4.1 and 4.2 give continuation. -/
theorem lemma_4_3 {φ : Ambient 1 → ℝ} {X : ℝ → Surface 1}
    {ν : ℝ → Sphere 1 → Sphere 1} (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere 1, 0 < φ u.val) (F : Nonextendible p (restrictSphere φ) D X ν) :
    (p < 2 → ∃ T : ℝ, 0 < T ∧ D = Ico 0 T) ∧ (2 ≤ p → D = Ici 0) := by
  constructor
  · exact fun h => F.finite hφ.cont hp (by norm_num; linarith)
  · exact fun h => Life.infinite F (Life.planar_radii hφ hp) (by decide) hφ hp
      (by norm_num; linarith)

/-- For p ≥ 2 the expanding inner disk gives divergence in every
direction. Below 2 a bound on the support would give continuation. -/
theorem proposition_4_4 {φ : Ambient 1 → ℝ} {X : ℝ → Surface 1}
    {ν : ℝ → Sphere 1 → Sphere 1} (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere 1, 0 < φ u.val) (F : Nonextendible p (restrictSphere φ) D X ν) :
    Tendsto (fun t : D => ⨆ u, Motion.support X t.val u) atTop atTop := by
  rcases le_or_gt 2 p with h|_
  · have hd := (lemma_4_3 hφ hp F).2 h
    subst D
    obtain ⟨S,hf,ch,_⟩ := F.flow.support_flow F.domain.window le_rfl
    apply Filter.tendsto_atTop.2
    intro M
    obtain ⟨s,hs,hh⟩ := expands_by_balls hf hφ.cont hp ch
      (by norm_num; linarith) M
    obtain ⟨u⟩ := directions_nonempty 1
    filter_upwards [eventually_ge_atTop (⟨s,hs⟩ : Ici (0:ℝ))] with t ht
    have hc : Continuous (Motion.support X t.val) := (Embedding.support (X t.val)).continuous
    exact ((hh u).le.trans (increasing F.domain hf hp u hs t.prop ht)).trans
      (le_ciSup (isCompact_range hc).bddAbove u)
  exact Life.end_support F (Life.planar_radii hφ hp) (by decide) hφ hp

theorem lemma_4_6 (F : Nonextendible (Critical.index n) (Critical.one n) D X ν) :
    ∃ T : ℝ, 0 < T ∧ D = Ico 0 T :=
  F.finite (Critical.one_cont _) (Critical.one_pos _) ((Critical.index_neg n).trans (by positivity))

theorem lemma_4_7 (hn : 0 < n) (F : Nonextendible (Critical.index n) (Critical.one n) D X ν) :
    Tendsto (fun t : D => ⨆ u, Motion.support X t.val u) atTop atTop :=
  Life.end_support (φ:=fun _ => 1) F (Life.critical_radii hn) hn
    (fun _ => contDiffAt_const) (Critical.one_pos _)

/-- The initial ball is contained in every slice. The inscribed
cone therefore has a fixed base and unbounded height. -/
theorem proposition_4_8 (hn : 0 < n) (F : Nonextendible (Critical.index n) (Critical.one n) D X ν) :
    Tendsto (fun t : D => V (Motion.support X t.val)) atTop atTop := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have h₀ := F.domain.initial
  obtain ⟨S,hf,ch,_⟩ := F.flow.support_flow F.domain.window le_rfl
  have hc := RadiiFlow.Entropy.slice_cont ch h₀
  obtain ⟨m,hm,hl⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
    (fun u _ => F.flow.positive _ h₀ u)
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨R,_,h⟩ := Cone.upper n hm M
  filter_upwards [(lemma_4_7 hn F).eventually (eventually_gt_atTop R)] with t ht
  let K := Paper.bodyOf (F.flow.surface _ t.property)
  have he (u : Sphere n) : K.innerSupportFun u.val = Motion.support X t.val u :=
    Paper.bodyOf_support _ u
  have hb (u : Sphere n) : m ≤ K.innerSupportFun u.val := by
    rw [he]
    exact (hl u (mem_univ _)).trans (increasing F.domain hf (Critical.one_pos n)
      u h₀ t.property (F.domain.slab t.property).1)
  by_contra! hV
  have hv : Image.vol K ≤ M := hV.le
  exact ht.not_ge (ciSup_le fun u => (he u).symm.trans_le (h K hb hv u))

end GaussFlow
