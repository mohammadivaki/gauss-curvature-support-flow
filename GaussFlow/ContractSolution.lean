import GaussFlow.ContractFamily
import GaussFlow.ContractSmooth
import GaussFlow.Lifetime

/-! # The contraction on its original time interval, Theorem 1.3 -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Estimates
open UnifiedFlow.Polar UnifiedFlow

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} {T : ℝ} {H S G R : ℝ → Profile n}

def height (K : ℝ → Polar.Body n) (t : ℝ) : Profile n := (K t).h
def density (K : ℝ → Polar.Body n) (t : ℝ) : Profile n := (K t).S

/-- Smooth positive solution of (1.5). Every other classical solution
with the same initial support is its restriction. -/
structure Solution (A : Polar.Body n) (D : Set ℝ) (K : ℝ → Polar.Body n) : Prop where
  domain : ∃ T : ℝ, 0 < T ∧ D = Ico 0 T
  initial : K 0 = A
  flow : ContractsOn D (height K) (density K)
  smooth : ∀ t ∈ D, ∀ u : Directions n,
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × Ambient n => (K q.1).K.innerSupportFun q.2)
      (D ×ˢ univ) (t,u.val)
  continuous : ContinuousOn (height K).uncurry (D ×ˢ univ)
  continuous_density : ContinuousOn (density K).uncurry (D ×ˢ univ)
  unique : ∀ {J : Set ℝ} {H S : ℝ → Profile n}, Lifetime J → ContractsOn J H S →
      ContinuousOn H.uncurry (J ×ˢ univ) → ContinuousOn S.uncurry (J ×ˢ univ) → H 0 = A.h →
      J ⊆ D ∧ EqOn (height K) H J ∧ EqOn (density K) S J

theorem body_eq {A B : Polar.Body n} (he : A.h = B.h) : A = B := by
  have he' : WeakRescale.sh A.K = WeakRescale.sh B.K :=
    ContinuousMap.ext fun u => congrFun he u
  have hh : A.K = B.K := dist_eq_zero.mp (by rw [← WeakRescale.metric,he',dist_self])
  cases A
  cases B
  dsimp only at hh
  subst_vars
  rfl

variable (P : Polar.Family n D) (hD : Lifetime D)
    (F : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)

include hD F

theorem all_density : ContinuousOn P.density.uncurry (D ×ˢ univ) := by
  rintro ⟨t,u⟩ ⟨ht,_⟩
  obtain ⟨T,hT,hlt,_⟩ := hD.window.later t ht
  apply (star_density_cont P hD.window F hT _ ⟨⟨(hD.slab ht).1,hlt.le⟩,mem_univ u⟩).mono_of_mem_nhdsWithin
  have he : ∀ᶠ z : ℝ × Directions n in 𝓝 (t,u), z.1 < T :=
    (continuous_fst.tendsto (t,u)).eventually (gt_mem_nhds hlt)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with z hz ht'
  exact ⟨⟨(hD.slab hz.1).1,ht'.le⟩,mem_univ _⟩

private theorem agrees {J : Set ℝ} (hJ : Lifetime J)
    (hc : ContractsOn J H S)
    (ch : ContinuousOn H.uncurry (J ×ˢ univ)) (cs : ContinuousOn S.uncurry (J ×ˢ univ))
    (hi : H 0 = P.star 0) {t : ℝ} (ht : t ∈ D) (ht' : t ∈ J) : P.star t = H t := by
  have h₁ := (hD.slab ht).2
  have h₂ := (hJ.slab ht').2
  have c := (star_cont P).mono (prod_mono_left h₁)
  have c' := ch.mono (prod_mono_left h₂)
  have hm := right_mem_Icc.mpr (hD.slab ht).1
  exact funext fun u => le_antisymm
    (compare h₁ h₂ (forward P hD.window F) hc c c'
      ((reciprocal_cont hc ch cs).mono (prod_mono_left h₂)) (fun v => (congrFun hi v).ge) t hm u)
    (compare h₂ h₁ hc (forward P hD.window F) c' c
      (star_rate P hD.window F ht) (fun v => (congrFun hi v).le) t hm u)

theorem maximal (hd : ∃ T : ℝ, 0 < T ∧ D = Ico 0 T)
    (hu : ∀ M : ℝ, ∃ t ∈ D, ∃ u, M < P.h t u) :
    Solution (P.B 0).dual D (fun t => (P.B t).dual) := by
  refine ⟨hd,rfl,forward P hD.window F,fun _ ht => P.dual_smooth ht,star_cont P,
    all_density P hD F,?_⟩
  intro J H S hJ hc ch cs hi
  have he {t : ℝ} (ht : t ∈ D) (ht' : t ∈ J) := agrees P hD F hJ hc ch cs hi ht ht'
  have hs : J ⊆ D := by
    intro t ht
    by_contra ht'
    have hinc : D ⊆ Icc 0 t := by
      intro r hr
      have hh := hD.slab hr
      exact ⟨hh.1,le_of_not_ge (fun htr => ht' (hh.2 ⟨(hJ.slab ht).1,htr⟩))⟩
    have Hc := ch.mono (prod_mono (hJ.slab ht).2 (Subset.rfl : (univ : Set (Sphere n)) ⊆ univ))
    obtain ⟨m,hm,hl⟩ := (isCompact_Icc.prod isCompact_univ).exists_forall_le' Hc
      (fun z hz => ((hc _ ((hJ.slab ht).2 hz.1)).2 z.2).1)
    obtain ⟨r,hr,u,hg⟩ := hu m⁻¹
    let B := P.B r
    have hle : m ≤ H r (B.dir u) := hl (r,B.dir u) ⟨hinc hr,mem_univ _⟩
    rw [← he hr ((hJ.slab ht).2 (hinc hr))] at hle
    change m ≤ B.dual.h (B.dir u) at hle
    rw [B.h_dir] at hle
    have hh : B.h u ≤ ‖B.X u‖ := by
      rw [← B.X_normal]
      simpa using real_inner_le_norm (B.X u) u.val
    have hg' := (inv_lt_inv₀ (norm_pos_iff.mpr (B.X_ne_zero u)) (inv_pos.mpr hm)).mpr
      (hg.trans_le hh)
    rw [inv_inv] at hg'
    exact hle.not_gt hg'
  refine ⟨hs,fun t ht => he (hs ht) ht,fun t ht => ((P.B t).dual.density).unique ?_⟩
  change HasDensity n (P.star t) (S t)
  rw [he (hs ht) ht]
  exact (hc t ht).1

end GaussFlow.Contract
