module
public import GaussFlow.MonotoneClass

/-! # Lemma 7.7 above the critical exponent -/

@[expose] public section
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


theorem logRoot_mono {f g : Profile n} (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hf : Continuous f) (hf₀ : ∀ u, 0 < f u)
    (hg : Continuous g) (hg₀ : ∀ u, 0 < g u) (p : ℝ) (h : ∀ u, f u ≤ g u) :
    logRoot p φ f ≤ logRoot p φ g := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hi := int_of_cont (μ := dω n) (RadiiFlow.Entropy.weight_cont hφ hφ₀ hf hf₀ p)
  have hj := int_of_cont (μ := dω n) (RadiiFlow.Entropy.weight_cont hφ hφ₀ hg hg₀ p)
  unfold logRoot
  split
  · apply div_le_div_of_nonneg_right _ (mass_pos (dω n) hφ hφ₀).le
    exact integral_mono (int_of_cont (logWeight_cont hφ hφ₀ hf hf₀))
      (int_of_cont (logWeight_cont hφ hφ₀ hg hg₀)) (fun u =>
        div_le_div_of_nonneg_right (Real.log_le_log (hf₀ u) (h u)) (hφ₀ u).le)
  · next hp =>
      rcases lt_or_gt_of_ne hp with hp|hp
      · apply div_le_div_of_nonpos_of_le hp.le
        exact Real.log_le_log (moment_pos (dω n) hφ hφ₀ hg hg₀ p)
          (integral_mono hj hi fun u => div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (hf₀ u) (h u) hp.le) (hφ₀ u).le)
      · apply div_le_div_of_nonneg_right _ hp.le
        exact Real.log_le_log (moment_pos (dω n) hφ hφ₀ hf hf₀ p)
          (integral_mono hi hj fun u => div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (hf₀ u).le (h u) hp.le) (hφ₀ u).le)

/-- The conclusion about the outer radius in Proposition 4.4 and Lemma 4.7. -/
def Outer (K : ℝ → ConvexBody (Ambient n)) (D : Set ℝ) :=
  ∀ c : ℝ, ∃ t ∈ D, ∃ u, c < profile (K t) u

namespace Trajectory

variable (F : Trajectory p φ D K S)
include F

theorem increasing (u : Sphere n) : MonotoneOn (fun s => profile (K s) u) D := by
  have hd (t) (ht : t ∈ interior D) := ((F.expands t (interior_subset ht)).2 u).2.hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  apply monotoneOn_of_deriv_nonneg F.interval
    (fun s hs => ((F.expands s hs).2 u).2.continuousWithinAt)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
  intro s hs
  rw [(hd s hs).deriv]
  have h := F.expands s (interior_subset hs)
  exact (mul_pos (mul_pos (F.pos u) (Real.rpow_pos_of_pos (h.2 u).1 _)) (h.1.pos le_rfl _)).le

/-- Corollary 7.5 gives min h / max h ≥ r / R. -/
theorem ratio_support (hp : -((n:ℝ)+1) < p)
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ D, ∀ u v, c * profile (K t) u ≤ profile (K t) v := by
  obtain ⟨r,R,hr,hR,h⟩ := F.uniform_support hp ha hc
  refine ⟨r/R,div_pos hr hR,fun t ht u v => ?_⟩
  apply le_of_mul_le_mul_left _ (F.dilation_pos ht)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (h t ht u).2 (div_pos hr hR).le).trans
    ((div_mul_cancel₀ _ hR.ne').trans_le (h t ht v).1)

theorem logRoot_outer (hp : -((n:ℝ)+1) < p)
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    ∃ C : ℝ, ∀ t ∈ D, ∀ u, Real.log (profile (K t) u) + C ≤ logRoot p φ (profile (K t)) := by
  obtain ⟨c,hc',h⟩ := F.ratio_support hp ha hc
  refine ⟨logRoot p φ (fun _ => c),fun t ht u => ?_⟩
  have h₀ : 0 < profile (K t) u := F.flow.posh t ht u
  rw [← logRoot_scale F.weight F.pos continuous_const (fun _ => hc') p h₀]
  exact logRoot_mono F.weight F.pos continuous_const (fun _ => mul_pos h₀ hc')
    (slice_cont F.flow.conth ht) (F.flow.posh t ht) p
    (fun v => (mul_comm _ _).trans_le (h t ht u v))

theorem logRoot_tendsto (hp : -((n:ℝ)+1) < p)
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) (ho : Outer K D) :
    Tendsto (fun s : D => logRoot p φ (profile (K s.val))) atTop atTop := by
  obtain ⟨C,h⟩ := F.logRoot_outer hp ha hc
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨s,hs,u,hu⟩ := ho (Real.exp (b-C))
  filter_upwards [eventually_ge_atTop (⟨s,hs⟩ : D)] with t ht
  have he := Real.log_le_log (Real.exp_pos (b-C))
    (hu.le.trans (F.increasing u hs t.prop ht))
  rw [Real.log_exp] at he
  exact (sub_le_iff_le_add.mp he).trans (h t.val t.prop u)

/-- The power case of Lemma 7.7 when p > −(n+1). -/
theorem lemma_7_7 (hp : -((n:ℝ)+1) < p) (hp₀ : p ≠ 0)
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) (ho : Outer K D) :
    Tendsto (fun s : D => Real.log (M p φ K s.val) / p) atTop atTop := by
  simpa only [logRoot,ite_eq_right hp₀,M] using F.logRoot_tendsto hp ha hc ho

theorem logRoot_deriv (ht : t ∈ interior D) :
    HasDerivAt (fun s => logRoot p φ (profile (K s))) (multiplier p φ K t) t := by
  have hm := F.M_pos (interior_subset ht)
  by_cases hp : p = 0
  · subst p
    have h := F.flow.diff_logMoment (μ := dω n) ht
    rw [zero_mul,sub_zero] at h
    simp only [logRoot,multiplier,M,moment_zero]
    apply (h.div_const (mass (dω n) φ)).congr_deriv
    exact congrArg (· / mass (dω n) φ) (F.mixed_eq (interior_subset ht))
  simp only [logRoot,ite_eq_right hp]
  apply (((F.M_deriv ht).log hm.ne').div_const p).congr_deriv
  unfold multiplier
  field_simp

omit F in
theorem lemma_7_7_log (G : Trajectory 0 φ D K S)
    (ha : Admissible 0 φ (K 0)) (hc : point 0 φ (K 0) = 0) (ho : Outer K D) :
    Tendsto (fun s : D => logMoment (dω n) φ (profile (K s.val))) atTop atTop := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) G.weight G.pos
  have h := G.logRoot_tendsto (neg_lt_zero.mpr (by positivity)) ha hc ho
  simpa only [logRoot,ite_true,div_mul_cancel₀ _ hm.ne'] using h.atTop_mul_const hm

end Trajectory
end GaussFlow.Entropy
