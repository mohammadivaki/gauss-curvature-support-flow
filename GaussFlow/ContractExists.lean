import GaussFlow.ContractSolution
import GaussFlow.ContractEllipsoid
import GaussFlow.CriticalMotion
import UnifiedFlow.Limit

/-! # The initial value problem (1.5) and the transfer of its limit -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow RadiiFlow.Motion

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} {Y : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {A : Polar.Body n}

theorem countable_end (hd : ∃ T : ℝ, 0 < T ∧ D = Ico 0 T) :
    (atTop : Filter D).IsCountablyGenerated := by
  obtain ⟨T,hT,rfl⟩ := hd
  let _ : Nonempty (Ico 0 T) := ⟨⟨0,le_rfl,hT⟩⟩
  have H : (atTop : Filter (Ico 0 T)).HasBasis (fun q : ℚ => (q:ℝ) ∈ Ico 0 T)
      (fun q => {s : Ico 0 T | (q:ℝ) ≤ s.val}) := by
    refine atTop_basis.to_hasBasis ?_ ?_
    · intro s _
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn s.prop.2
      exact ⟨q,⟨s.prop.1.trans hq.le,hq'⟩,fun _ h => hq.le.trans h⟩
    · intro q hq
      exact ⟨⟨q,hq⟩,trivial,Subset.rfl⟩
  exact H.isCountablyGenerated

/-- Smoothness and positive radii realize the polar initial body
in the Gauss parametrization. The density is absorbed in the weight
when applying the realization lemma. -/
theorem embedding (L : Polar.Body n) :
    ∃ Z : Surface n, InitialHypersurface Z ∧ Embedding.Outward Z id ∧
      Embedding.support Z = support L.K := by
  have hs : Newton.Smooth (Spherical.extend (support L.K)) := by
    rw [extend_support]
    exact fun u => smooth L (dir_ne u)
  have he : Soliton n 1 (fun u => (L.S u)⁻¹) (support L.K) 1 := by
    refine ⟨L.h_pos,one_pos,_,L.density,fun u => ?_⟩
    rw [RadiiFlow.rate,sub_self,Real.rpow_zero,mul_one,inv_mul_cancel₀ (L.S_pos u).ne']
  obtain ⟨Z,hZ,ho,h,_⟩ := RadiiFlow.realized hs he
  exact ⟨Z,hZ,ho,h⟩

theorem family (hn : 0 < n)
    (F : Nonextendible (Critical.index n) (Critical.one n) D Y ν) :
    ∃ P : Polar.Family n D, (∀ t ∈ D, support (P.B t).K = Embedding.support (Y t)) ∧
      ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S := by
  obtain ⟨s,hg,h⟩ := F.flow.geometry F.domain.window
  obtain ⟨P,hP⟩ := Polar.Family.of_geometry hn F.domain.initial hg
  have he (t : ℝ) (ht : t ∈ D) : P.h t = Motion.support Y t :=
    funext fun u => (hP _ ht u).trans (h _ ht u)
  have HF := F.flow.expands F.domain.window le_rfl hg h
  have hS (t : ℝ) (ht : t ∈ D) : P.S t = Motion.density n s t :=
    (P.B t).density.unique (show HasDensity n (P.h t) _ by rw [he _ ht]; exact (HF t ht).1)
  refine ⟨P,fun t ht => ContinuousMap.ext fun u => congrFun (he t ht) u,fun t ht =>
    ⟨(P.B t).density,fun u => ⟨(P.B t).h_pos u,?_⟩⟩⟩
  rw [he t ht,hS t ht]
  exact ((HF _ ht).2 u).2.congr_of_mem (fun r hr => congrFun (he r hr) u) ht

/-- The polar solution and the original motion have the same lifetime. -/
theorem of_motion (F : Nonextendible (Critical.index n) (Critical.one n) D Y ν)
    (hi : Embedding.support (Y 0) = support A.dual.K) :
    ∃ K : ℝ → Polar.Body n, Solution A D K ∧
      ∀ t ∈ D, support (K t).dual.K = Embedding.support (Y t) := by
  obtain ⟨P,he,hf⟩ := family A.dim F
  have h₀ : P.B 0 = A.dual := body_eq (congrArg DFunLike.coe ((he 0 F.domain.initial).trans hi))
  have hu (M : ℝ) : ∃ t ∈ D, ∃ u, M < P.h t u := by
    let _ : Nonempty D := ⟨⟨0,F.domain.initial⟩⟩
    let _ : Nonempty (Sphere n) := directions_nonempty n
    obtain ⟨t,ht⟩ := ((lemma_4_7 A.dim F).eventually (eventually_gt_atTop M)).exists
    refine ⟨t.val,t.prop,?_⟩
    by_contra! h
    apply ht.not_ge
    apply ciSup_le
    intro u
    exact (congrFun (congrArg DFunLike.coe (he _ t.prop)) u).symm.trans_le (h u)
  refine ⟨fun t => (P.B t).dual,?_,?_⟩
  · have H := maximal P F.domain hf (lemma_4_6 F) hu
    rwa [h₀,Polar.Body.dual_dual] at H
  intro t ht
  simp only [Polar.Body.dual_dual,he _ ht]

/-- Existence and uniqueness of the solution of (1.5), independently
of the assertion about the limit at the maximal time. -/
theorem existence (H : UnifiedFlow.Image.center A.K = 0) :
    ∃ (D : Set ℝ) (K : ℝ → Polar.Body n), Solution A D K := by
  obtain ⟨Z,hZ,_,hi⟩ := embedding A.dual
  have hp : ∀ u, 0 < Embedding.support Z u := by rw [hi]; exact A.dual.h_pos
  have hc : Centered (Critical.index n) (Critical.one n) (Embedding.support Z) := by
    rw [hi]
    exact (Critical.centroid_iff A.inside).mp H
  obtain ⟨D,X,ν,_,_,_,_,_,_,G,h₀,_⟩ := Critical.motion A.dim hZ hp hc
  obtain ⟨K,hK,_⟩ := of_motion (A:=A) G (by rwa [h₀])
  exact ⟨D,K,hK⟩

/-- Theorem 1.3 from the smooth convergence of the critical expansion.
The time variable and the initial body are unchanged by this argument. -/
theorem transfer (F : Nonextendible (Critical.index n) (Critical.one n) D Y ν)
    (hi : Embedding.support (Y 0) = support A.dual.K)
    {L : Polar.Body n} (he : Ellipsoid L.K)
    (hl : FullLimit D Y (support L.K)) :
    ∃ (K : ℝ → Polar.Body n) (J : Polar.Body n), Solution A D K ∧
      Ellipsoid J.K ∧ V (support J.K) = UnifiedFlow.ball n ∧
      UnifiedFlow.SmoothLimit atTop (fun t : D => normalized (support (K t.val).K))
        (support J.K) := by
  obtain ⟨K,hK,h⟩ := of_motion (A:=A) F hi
  let : (atTop : Filter D).IsCountablyGenerated := countable_end hK.domain
  have hh (t : D) : normalized (support (K t.val).dual.K) = Embedding.support (rescale (Y t.val)) := by
    rw [h _ t.prop,support_rescale (Hausdorff.volume_pos (F.flow.surface _ t.prop))]
  have hl' : UnifiedFlow.SmoothLimit atTop
      (fun t : D => normalized (support (K t.val).dual.K)) (support L.K) := by
    simp_rw [hh]
    exact hl
  obtain ⟨J,hJ,hv,hc⟩ := ellipsoid_limit (B:=fun t : D => (K t.val).dual) he hl'
  exact ⟨K,J,hK,hJ,hv,by simpa only [Polar.Body.dual_dual] using hc⟩

end GaussFlow.Contract
