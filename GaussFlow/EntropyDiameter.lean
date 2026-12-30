module
public import GaussFlow.EntropyRegions
public import GaussFlow.EntropyContinuity

/-! # The diameter bound and the entropy classes in Lemma 6.1 and Theorem 7.4 -/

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

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}


/-- The alternatives of Lemma 6.1. The restriction p > −(n+1)
is imposed separately. -/
def Bound (p a : ℝ) (φ : Profile n) (h : Profile n) : Prop :=
  if 0 < p then moment (dω n) φ p h ≤ a
  else if p = 0 then a ≤ Real.exp (-logMoment (dω n) φ h / omega n)
  else a ≤ moment (dω n) φ p h

theorem positive_bound (hp : 0 < p) (ha : 0 < a) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ R : ℝ, 0 < R ∧ ∀ (K : ConvexBody (Ambient n)) (x : Ambient n),
      x ∈ interior (K : Set (Ambient n)) → moment (dω n) φ p (Center.gap K x) ≤ a →
      diam (K : Set (Ambient n)) ≤ R := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ.continuousOn
  let c := Support.capBound (volume : Measure (Ambient n))
  have hc : 0 < c := Support.capBound_pos _
  let M := φ y * a
  have hm : 0 < M := mul_pos (hφ₀ y) ha
  refine ⟨2 * (2 * (M/c) ^ p⁻¹),by positivity,?_⟩
  intro K x hx hnorm
  have hs : Support.IsSupport ((-x) +ᵥ K : ConvexBody (Ambient n)) (Center.gap K x) := by
    rw [gap_eq]
    exact profile_support _
  refine diam_translate (by positivity) x (hs.subset_ball (by positivity) ?_)
  intro u
  obtain ⟨w,hw,hwu⟩ := (hs u).1
  have hr : Center.gap K x u ≤ ‖w‖ := by
    rw [← hwu]; simpa [norm_eq_of_mem_sphere] using real_inner_le_norm w u.val
  obtain ⟨v,hv⟩ := Support.exists_cap hs hw (norm_pos_iff.mp ((gap_pos hx u).trans_le hr))
  have hi : Integrable (fun z => Center.gap K x z ^ p) (dω n) :=
    int_of_cont ((gap_cont K x).rpow_const (fun z => Or.inl (gap_pos hx z).ne'))
  have hle : c * (‖w‖ / 2) ^ p ≤ M := by
    calc
      _ ≤ (dω n).real (ball v (1 / 2)) * (‖w‖ / 2) ^ p :=
        mul_le_mul_of_nonneg_right (Support.capBound_le _ v) (by positivity)
      _ = ∫ _ in ball v (1 / 2), (‖w‖ / 2) ^ p ∂dω n := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in ball v (1 / 2), Center.gap K x z ^ p ∂dω n := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
          measurableSet_ball fun z hz => ?_
        exact Real.rpow_le_rpow (by positivity) (hv z hz) hp.le
      _ ≤ ∫ z, Center.gap K x z ^ p ∂dω n := setIntegral_le_integral hi
        (Eventually.of_forall fun z => Real.rpow_nonneg (gap_pos hx z).le _)
      _ ≤ M := (weighted_integral_le (μ := dω n) (p := p) hφ hφ₀ (gap_cont K x)
        (gap_pos hx) (fun z => hy (mem_univ z))).trans
          (mul_le_mul_of_nonneg_left hnorm (hφ₀ _).le)
  have hb := Real.rpow_le_rpow (by positivity) ((le_div_iff₀' hc).mpr hle)
    (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv (by positivity) hp.ne'] at hb
  linarith

theorem unweighted_lower (p : ℝ) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    {h : Profile n} (hc : Continuous h) (hh : ∀ u, 0 < h u)
    {m : ℝ} (hm : ∀ u, m ≤ φ u) :
    m * moment (dω n) φ p h ≤ (∫ u, h u ^ p ∂dω n) := by
  unfold moment
  rw [← integral_const_mul]
  refine integral_mono ((int_of_cont (RadiiFlow.Entropy.weight_cont hφ hφ₀ hc hh p)).const_mul m)
    (int_of_cont (hc.rpow_const (fun u => Or.inl (hh u).ne'))) ?_
  intro u
  change m * (h u ^ p / φ u) ≤ h u ^ p
  rw [← mul_div_assoc, div_le_iff₀ (hφ₀ u), mul_comm m]
  exact mul_le_mul_of_nonneg_left (hm u) (Real.rpow_pos_of_pos (hh u) p).le

/-- The logarithmic estimate gives a lower bound for the inverse moment. -/
theorem inverse_of_log (ha : 0 < a) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ b : ℝ, 0 < b ∧ ∀ h : Profile n, Continuous h → (∀ u, 0 < h u) →
      a ≤ Real.exp (-logMoment (dω n) φ h / omega n) → b ≤ moment (dω n) φ (-1) h := by
  let : Nonempty (Sphere n) := directions_nonempty n
  let M := mass (dω n) φ
  have hm : 0 < M := mass_pos _ hφ hφ₀
  let d := -(omega n * Real.log a) / M
  refine ⟨M / Real.exp d,by positivity,?_⟩
  intro h hc hh hlog
  have hi := Real.log_le_log ha hlog
  rw [Real.log_exp,le_div_iff₀ (omega_pos n)] at hi
  have hu : logMoment (dω n) φ h ≤ d * M := by
    unfold d
    rw [div_mul_cancel₀ _ hm.ne']
    linarith
  have h₁ : Integrable (fun u => 1 / φ u) (dω n) :=
    int_of_cont (continuous_const.div hφ (fun u => (hφ₀ u).ne'))
  have h₂ := int_of_cont (μ := dω n) (logWeight_cont hφ hφ₀ hc hh)
  have h₃ := int_of_cont (μ := dω n) (RadiiFlow.Entropy.weight_cont hφ hφ₀ hc hh (-1))
  have hl : (d+1) * M - logMoment (dω n) φ h ≤ Real.exp d * moment (dω n) φ (-1) h := by
    unfold M mass logMoment moment
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (h₁.const_mul _) h₂]
    refine integral_mono ((h₁.const_mul _).sub h₂) (h₃.const_mul _) fun u => ?_
    have h' := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos d) (hh u))
    rw [Real.log_div (Real.exp_pos d).ne' (hh u).ne',Real.log_exp] at h'
    simp only [← mul_div_assoc,← sub_div,mul_one,Real.rpow_neg_one,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (hφ₀ u).le
  rw [div_le_iff₀' (Real.exp_pos d)]
  linarith only [hu,hl]

/-- The John comparison in the proof of Lemma 6.1. -/
theorem john_moment_bound (hp : p < 0) (hpn : -((n:ℝ)+1) < p)
    (ha : 0 < a) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ R : ℝ, 0 < R ∧ ∀ (K : ConvexBody (Ambient n)),
      (interior (K : Set (Ambient n))).Nonempty → vol K = omega n →
      (∀ z ∈ interior (K : Set (Ambient n)), a ≤ Center.energy K p φ z) →
      diam (K : Set (Ambient n)) ≤ R := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨v,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  let c := omega n / ((n:ℝ)+1)^(n+1)
  have hc : 0 < c := div_pos (omega_pos n) (by positivity)
  obtain ⟨R,hR,hr⟩ := inverse_moment_bound n (by positivity) hp hpn
    (mul_pos (hφ₀ v) ha) (polarBound n c)
  refine ⟨2 * (((n:ℝ)+1)*R),by positivity,?_⟩
  intro K hi hv h
  obtain ⟨z,J,hz,hJ,hs,h₁,h₂,hvJ⟩ := ellipsoid hi hv
  have hpJ (u) : 0 < profile J u := by simpa only [gap_zero] using gap_pos hJ u
  refine diam_ellipsoid hR.le h₂ (hr J hs hpJ (ellipsoid_polar hc hvJ hJ hs) ?_)
  refine (mul_le_mul_of_nonneg_left (h z hz) (hφ₀ v).le).trans ?_
  refine (unweighted_lower p hφ hφ₀ (gap_cont K z) (gap_pos hz) (fun u => hm (mem_univ u))).trans ?_
  refine integral_mono (int_of_cont ((gap_cont K z).rpow_const (fun u => Or.inl (gap_pos hz u).ne')))
    (int_of_cont ((profile_cont J).rpow_const (fun u => Or.inl (hpJ u).ne'))) ?_
  intro u
  refine Real.rpow_le_rpow_of_nonpos (hpJ u) ?_ hp.le
  obtain ⟨x,hx,he⟩ := (profile_support J u).1
  rw [← he,gap_eq]
  exact (profile_support _).inner_le (h₁ hx) u

/-- Lemma 6.1. The constant is uniform in the body and in its translation. -/
theorem lemma_6_1 (hn : 0 < n) (hp : -((n:ℝ)+1) < p)
    (ha : 0 < a) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ R : ℝ, 0 < R ∧ ∀ (K : ConvexBody (Ambient n)),
      (interior (K : Set (Ambient n))).Nonempty → Admissible p φ K → vol K = omega n →
      Bound p a φ (shifted p φ K) → diam (K : Set (Ambient n)) ≤ R := by
  rcases lt_trichotomy p 0 with h|rfl|h
  · obtain ⟨R,hR,hr⟩ := john_moment_bound h hp ha hφ hφ₀
    refine ⟨R,hR,?_⟩
    intro K hi had hv hb
    simp only [Bound,ite_eq_right h.not_gt,ite_eq_right h.ne] at hb
    refine hr K hi hv ?_
    intro z hz
    refine le_trans (show a ≤ Center.energy K p φ (point p φ K) from hb) ?_
    by_cases he : point p φ K = z
    · exact (congrArg _ he).le
    exact ((point_spec hn hi hφ hφ₀ had).neg h hφ hφ₀ hz he).le
  · obtain ⟨b,hb,hl⟩ := inverse_of_log ha hφ hφ₀
    obtain ⟨R,hR,hr⟩ := john_moment_bound (by norm_num : (-1:ℝ) < 0)
      (by linarith [Nat.cast_pos (α := ℝ) |>.mpr hn]) hb hφ hφ₀
    refine ⟨R,hR,?_⟩
    intro K hi had hv h
    simp only [Bound,lt_self_iff_false,ite_false,ite_true] at h
    refine hr K hi hv ?_
    intro z hz
    refine hl _ (gap_cont K z) (gap_pos hz) (h.trans ?_)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (omega_pos n).le
    by_cases he : point 0 φ K = z
    · rw [shifted,he]
    exact ((point_spec hn hi hφ hφ₀ had).log hφ hφ₀ hz he).le
  · obtain ⟨R,hR,hr⟩ := positive_bound h ha hφ hφ₀
    refine ⟨R,hR,?_⟩
    intro K hi had _ hb
    rw [Bound,ite_eq_left h] at hb
    exact hr K _ (point_spec hn hi hφ hφ₀ had).1 hb

end GaussFlow.Entropy
