module
public import GaussFlow.MonotoneScale

/-!
# The entropy class along the original flow

For bodies of the same volume a lower bound for A is an upper
bound for `logRoot`. Thus Lemma 5.3 places the volume-normalized
bodies in a single class of Theorem 7.4.
-/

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

variable {n : ℕ} {p a r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ h : Profile n}

theorem logRoot_bound (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (p b : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ h : Profile n, Continuous h → (∀ u, 0 < h u) →
      logRoot p φ h ≤ b → Bound p a φ h := by
  let : Nonempty (Sphere n) := directions_nonempty _
  rcases lt_trichotomy p 0 with hp|hp|hp
  · refine ⟨Real.exp (b*p),Real.exp_pos _,fun h hh h₀ hl => ?_⟩
    rw [logRoot,ite_eq_right hp.ne,div_le_iff_of_neg hp] at hl
    rw [Bound,ite_eq_right hp.not_gt,ite_eq_right hp.ne]
    exact (Real.le_log_iff_exp_le (moment_pos (dω n) hφ hφ₀ hh h₀ p)).mp hl
  · refine ⟨Real.exp (-(b*mass (dω n) φ) / omega n),Real.exp_pos _,fun h _ _ hl => ?_⟩
    rw [logRoot,ite_eq_left hp,div_le_iff₀ (mass_pos (dω n) hφ hφ₀)] at hl
    rw [Bound,ite_eq_right (not_lt_of_ge hp.le),ite_eq_left hp]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hl) (omega_pos n).le)
  refine ⟨Real.exp (b*p),Real.exp_pos _,fun h hh h₀ hl => ?_⟩
  rw [logRoot,ite_eq_right hp.ne',div_le_iff₀ hp] at hl
  rw [Bound,ite_eq_left hp]
  exact (Real.log_le_iff_le_exp (moment_pos (dω n) hφ hφ₀ hh h₀ p)).mp hl

theorem class_compact (hn : 0 < n) (hp : -((n:ℝ)+1) < p)
    (ha : 0 < a) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    IsCompact {K | InClass p a φ K} := by
  obtain ⟨_,R,_,hR,h⟩ := theorem_7_4 hn hp ha hφ hφ₀
  refine (ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) R)).of_isClosed_subset
    (class_closed p a hn hφ hφ₀) (fun K hK => ?_)
  exact (CurvatureImageIterations.subset_closedBall_iff_supportOnSphere_le (K:=K) hR.le).mpr
    (fun u => (CurvatureImageIterations.supportOnSphere_eq_innerSupportFun K u).trans_le (h K hK u).2)

theorem logRoot_continuous (p : ℝ) (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ContinuousOn (fun J => logRoot p φ (shifted p φ J)) (bodies p φ) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro K
  apply tendsto_iff_seq_tendsto.mpr
  intro D hD
  have hc := continuous_subtypeVal.continuousAt.tendsto.comp hD
  have hi (i) := (D i).property.1
  have ha (i) := (D i).property.2
  change Tendsto (fun i => logRoot p φ (shifted p φ (D i).val)) atTop
    (𝓝 (logRoot p φ (shifted p φ K.val)))
  unfold logRoot
  by_cases hp : p = 0
  · simp only [ite_eq_left hp]
    exact (shifted_log_limit hn hφ hφ₀ K.property.1 K.property.2 hi ha hc).div_const _
  simp only [ite_eq_right hp]
  exact ((shifted_moment_limit hn hφ hφ₀ K.property.1 K.property.2 hi ha hc).log
    (shifted_moment_pos hn K.property.1 hφ hφ₀ K.property.2).ne').div_const _

/-- Continuity of log B divided by 1-p, using Theorem 7.6. -/
theorem logB_continuous (p : ℝ) (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ContinuousOn (fun J => Real.log (invariantB p φ J) / (1-p)) (bodies p φ) := by
  have hv := UnifiedFlow.Image.continuous_vol (n := n)
  have hc := hv.comp_continuousOn (image_continuous p hn hφ hφ₀)
  have hj (J) (hJ : J ∈ bodies p φ) :=
    UnifiedFlow.Image.vol_pos (image_spec hn hJ.1 hφ hφ₀ hJ.2).full
  have ha : ContinuousOn (invariantA p φ) (bodies p φ) :=
    (hv.continuousOn.mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := -((n:ℝ)+1))).mul (logRoot_continuous p hn hφ hφ₀)))).congr
        (fun _ hJ => invariantA_exp hn hJ.1 hφ hφ₀ hJ.2)
  have hb : ContinuousOn (invariantB p φ) (bodies p φ) :=
    ha.mul ((hv.continuousOn.div hc (fun J hJ => (hj J hJ).ne')).pow n)
  refine (hb.log ?_).div_const _
  intro J hJ
  have hp := UnifiedFlow.Image.vol_pos hJ.1
  rw [invariantB,invariantA_exp hn hJ.1 hφ hφ₀ hJ.2]
  exact (mul_pos (mul_pos hp (Real.exp_pos _)) (pow_pos (div_pos hp (hj J hJ)) n)).ne'

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}

namespace Trajectory

open UnifiedFlow.Image (rescaled)

variable (F : Trajectory p φ D K S)
include F

theorem dilation_pos (ht : t ∈ D) : 0 < dilation (profile (K t)) :=
  UnifiedFlow.dilation_pos ((F.volume_pos ht).trans_eq (WeakRescale.volume_eq (K t)).symm)

theorem entropy_class (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ D, InClass p b φ (rescaled (K t)) := by
  have hd := fun t ht => F.dilation_pos (t:=t) ht
  have hi (t) (ht : t ∈ D) : (interior (rescaled (K t) : Set (Ambient n))).Nonempty :=
    cap_interior_smul (F.full ht) (hd t ht)
  have had (t) (ht : t ∈ D) : Admissible p φ (rescaled (K t)) :=
    (F.admissible ha ht).scale (hd t ht)
  have hv (t) (ht : t ∈ D) : vol (rescaled (K t)) = omega n :=
    UnifiedFlow.Image.shrink_volume ((F.volume_pos ht).trans_eq (WeakRescale.volume_eq (K t)).symm)
  have he (t) (ht : t ∈ D) : point p φ (rescaled (K t)) = 0 :=
    scaled_center F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)
      (F.lemma_5_1 ha hc ht) (hd t ht)
  have heq (t) (ht : t ∈ D) : invariantA p φ (K t) =
      omega n * Real.exp (-((n:ℝ)+1) * logRoot p φ (profile (rescaled (K t)))) := by
    have H : invariantA p φ (rescaled (K t)) = invariantA p φ (K t) :=
      invariantA_scale F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)
        (F.lemma_5_1 ha hc ht) (hd t ht)
    rw [← H,invariantA_exp F.dim (hi t ht) F.weight F.pos (had t ht),hv t ht,shifted,
        he t ht,gap_zero]
  obtain ⟨b,hb,h⟩ := logRoot_bound F.weight F.pos p
    (logRoot p φ (profile (rescaled (K 0))))
  refine ⟨b,hb,fun t ht => ⟨hi _ ht,had _ ht,hv _ ht,he _ ht,?_⟩⟩
  have hpos := shifted_pos F.dim (hi _ ht) F.weight F.pos (had _ ht)
  change ∀ u, 0 < shifted p φ (rescaled (K t)) u at hpos
  rw [shifted,he _ ht,gap_zero] at hpos
  apply h _ (Convex.continuous_innerSupportFun_sphere _) hpos
  have hm := F.invariantA_monotone ha hc F.start ht (F.time _ ht)
  dsimp only at hm
  rw [heq 0 F.start,heq t ht,mul_le_mul_iff_right₀ (omega_pos n),Real.exp_le_exp,
    neg_mul,neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)] at hm
  exact hm

theorem uniform_support (hp : -((n:ℝ)+1) < p)
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ t ∈ D, ∀ u,
      dilation (profile (K t)) * profile (K t) u ∈ Icc r R := by
  obtain ⟨b,hb,h⟩ := F.entropy_class ha hc
  obtain ⟨r,R,hr,hR,H⟩ := theorem_7_4 F.dim hp hb F.weight F.pos
  refine ⟨r,R,hr,hR,fun t ht u => ?_⟩
  have hs := H _ (h t ht) u
  change profile (dilation (profile (K t)) • K t) u ∈ Icc r R at hs
  rwa [profile_scale _ (F.dilation_pos ht)] at hs

theorem upper_logB (hp : -((n:ℝ)+1) < p)
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) :
    ∃ C : ℝ, ∀ t ∈ D, Real.log (invariantB p φ (K t)) / (1-p) ≤ C := by
  obtain ⟨b,hb,h⟩ := F.entropy_class ha hc
  have H := class_compact F.dim hp hb F.weight F.pos
  have hu := (logB_continuous p F.dim F.weight F.pos).mono
    (show {J | InClass p b φ J} ⊆ bodies p φ from fun _ hJ => ⟨hJ.full,hJ.cases⟩)
  obtain ⟨C,hC⟩ := H.exists_bound_of_continuousOn hu
  refine ⟨C,fun t ht => ?_⟩
  have he : invariantB p φ (rescaled (K t)) = invariantB p φ (K t) :=
    invariantB_scale F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)
      (F.lemma_5_1 ha hc ht) (F.dilation_pos ht)
  rw [← he]
  exact (Real.le_norm_self _).trans (hC _ (h _ ht))

end Trajectory
end GaussFlow.Entropy
