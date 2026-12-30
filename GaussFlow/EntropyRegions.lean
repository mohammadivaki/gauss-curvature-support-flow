module
public import GaussFlow.EntropyEllipsoid
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Lemma 6.1, the three subsets of the sphere on pp. 2149–2150

The small and middle regions lie in a shrinking equatorial strip.
We use Hölder's inequality on the small region and the bound for the
inverse volume moment of the inscribed ellipsoid.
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

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}


variable {h : Profile n} {C R : ℝ}

private def band (R t : ℝ) (v : Sphere n) :=
  {u : Sphere n | R * |⟪v.val,u.val⟫| ≤ t}

private theorem band_measurable (R t : ℝ) (v : Sphere n) :
    MeasurableSet (band R t v) :=
  isClosed_le (continuous_const.mul
    (continuous_const.inner continuous_subtypeVal).abs) continuous_const |>.measurableSet

private theorem band_same (R t : ℝ) (v w : Sphere n) :
    (dω n).real (band R t v) = (dω n).real (band R t w) := by
  let T := (ℝ ∙ (v.val - w.val))ᗮ.reflection
  have he : T v.val = w.val := Submodule.reflection_sub (by simp [norm_eq_of_mem_sphere])
  have heq : Newton.sphereIso T ⁻¹' (band R t w) = band R t v := by
    ext u
    change R * |⟪w.val,T u.val⟫| ≤ t ↔ R * |⟪v.val,u.val⟫| ≤ t
    rw [← he,T.inner_map_map]
  rw [← heq,Measure.real,Measure.real,
    (Newton.sphereIso_preserving T).measure_preimage (band_measurable _ _ _).nullMeasurableSet]

private theorem band_limit (t : ℝ) (v : Sphere n) :
    Tendsto (fun m : ℕ => (dω n).real (band m t v)) atTop (𝓝 0) := by
  let f := fun m : ℕ => Set.indicator (band m t v) (fun _ => (1:ℝ))
  have hf : ∀ᵐ u ∂dω n, Tendsto (fun m => f m u) atTop (𝓝 0) := by
    filter_upwards [ae_inner_ne v] with u hu
    apply tendsto_const_nhds.congr'
    have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (abs_pos.mpr hu)
    filter_upwards [hh.eventually (eventually_gt_atTop t)] with m hm
    exact (Set.indicator_of_notMem (show u ∉ band m t v from hm.not_ge) _).symm
  have hd := tendsto_integral_of_dominated_convergence (μ := dω n)
    (F := f) (f := fun _ => 0) (fun _ => (1 : ℝ))
    (fun m => aestronglyMeasurable_const.indicator (band_measurable _ _ _))
    (integrable_const _) (by
      intro m
      filter_upwards with u
      by_cases h : u ∈ band m t v <;> simp [f,h]) hf
  simpa only [f,integral_indicator (band_measurable _ _ _),setIntegral_const,
    smul_eq_mul,mul_one,integral_zero] using hd

private theorem first_region {d : ℝ} (hd : 0 < d) (hp : p < 0) (hpd : -d < p)
    (hc : Continuous h) (hh : ∀ u, 0 < h u)
    (hC : (∫ u, h u ^ (-d) ∂dω n) ≤ C) (A : Set (Sphere n)) :
    (∫ u in A, h u ^ p ∂dω n) ≤ C ^ (-p/d) * ((dω n).real A) ^ ((p+d)/d) := by
  let r := d / (-p)
  let s := d / (p+d)
  have hs : 0 < p + d := by linarith
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    unfold r s
    exact ⟨(one_lt_div (by linarith : 0 < -p)).mpr (by linarith),by
      field_simp
      ring⟩
  have hf : Continuous (fun u => h u ^ p) := hc.rpow_const (fun u => Or.inl (hh u).ne')
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (dω n).restrict A)
    (f := fun u => h u ^ p) (g := fun _ => 1) hrs
    (Eventually.of_forall fun u => Real.rpow_nonneg (hh u).le _)
    (Eventually.of_forall fun _ => zero_le_one)
    (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (memLp_const (1 : ℝ))
  have he (u) : (h u ^ p) ^ r = h u ^ (-d) := by
    rw [← Real.rpow_mul (hh u).le,show p*r = -d by unfold r; field_simp [hp.ne]]
  simp only [mul_one, Real.one_rpow,he,setIntegral_const,smul_eq_mul] at ht
  rw [show 1/r = -p/d by rw [one_div]; exact inv_div _ _,
    show 1/s = (p+d)/d by rw [one_div]; exact inv_div _ _] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg measureReal_nonneg _))
  have hnn : ∀ u, 0 ≤ h u ^ (-d) := fun u => Real.rpow_nonneg (hh u).le _
  exact Real.rpow_le_rpow (integral_nonneg hnn)
    ((setIntegral_le_integral (int_of_cont (hc.rpow_const (fun u => Or.inl (hh u).ne')))
      (Eventually.of_forall hnn)).trans hC) (div_nonneg (neg_nonneg.mpr hp.le) hd.le)

private theorem other_region (hp : p < 0) (hc : Continuous h) (hh : ∀ u, 0 < h u)
    {A : Set (Sphere n)} (hA : MeasurableSet A) (hr : 0 < r) (ha : ∀ u ∈ A, r ≤ h u) :
    (∫ u in A, h u ^ p ∂dω n) ≤ (dω n).real A * r ^ p := by
  have hf := int_of_cont (μ := dω n)
    (hc.rpow_const (p := p) (fun u => Or.inl (hh u).ne'))
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn hA
    (fun u hu => Real.rpow_le_rpow_of_nonpos hr (ha u hu) hp.le)


private theorem three_regions {d : ℝ} (hd : 0 < d) (hp : p < 0) (hpd : -d < p)
    (hc : Continuous h) (hh : ∀ u, 0 < h u)
    (hC : (∫ u, h u ^ (-d) ∂dω n) ≤ C)
    (hδ : 0 < δ) (hr : δ ≤ r) {v : Sphere n}
    (hv : ∀ u : Sphere n, R * |⟪v.val,u.val⟫| ≤ h u) :
    let b := (dω n).real (band R r v)
    (∫ u, h u ^ p ∂dω n) ≤
      C ^ (-p/d) * b ^ ((p+d)/d) + b * δ ^ p + (dω n).real univ * r ^ p := by
  intro b
  let S := {u | h u ≤ r}
  let S₁ := {u | h u < δ}
  let S₂ := S \ S₁
  have hm : MeasurableSet S := (isClosed_le hc continuous_const).measurableSet
  have hm₁ : MeasurableSet S₁ := (isOpen_lt hc continuous_const).measurableSet
  have hm₂ : MeasurableSet S₂ := hm.diff hm₁
  have hs : S₁ ⊆ S := fun _ h => le_trans (le_of_lt h) hr
  have hs' : S ⊆ band R r v := fun u hu => (hv u).trans hu
  have h₁ : (∫ u in S₁, h u ^ p ∂dω n) ≤ C ^ (-p/d) * b ^ ((p+d)/d) := by
    have hc₀ : 0 ≤ C := (integral_nonneg (fun u => Real.rpow_nonneg (hh u).le (-d))).trans hC
    refine (first_region hd hp hpd hc hh hC S₁).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (hs.trans hs')) (div_nonneg (by linarith) hd.le))
      (Real.rpow_nonneg hc₀ _)
  have h₂ : (∫ u in S₂, h u ^ p ∂dω n) ≤ b * δ ^ p := by
    refine (other_region hp hc hh hm₂ hδ (fun _ hu => le_of_not_gt hu.2)).trans ?_
    exact mul_le_mul_of_nonneg_right (measureReal_mono
      (show S₂ ⊆ band R r v from fun _ hu => hs' hu.1)) (by positivity)
  have h₃ : (∫ u in Sᶜ, h u ^ p ∂dω n) ≤ (dω n).real univ * r ^ p := by
    have hr' := hδ.trans_le hr
    refine (other_region hp hc hh hm.compl hr' (fun _ hu => le_of_not_ge hu)).trans ?_
    exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (by positivity)
  have hi := int_of_cont (μ := dω n)
    (hc.rpow_const (p := p) (fun u => Or.inl (hh u).ne'))
  rw [← integral_add_compl hm hi]
  have he := setIntegral_sdiff hm₁ (hi.integrableOn (s := S)) hs
  unfold S₂ at h₂
  linarith only [he,h₁,h₂,h₃]


/-- First choose ε so that the last integral is small. Then take the long
axis large enough that the first two integrals are small as well. -/
theorem inverse_moment_bound (n : ℕ) {d : ℝ} (hd : 0 < d) (hp : p < 0)
    (hpd : -d < p) (ha : 0 < a) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (J : ConvexBody (Ambient n)), J.IsOriginSymmetric →
      (∀ u, 0 < profile J u) → (∫ u, profile J u ^ (-d) ∂dω n) ≤ C →
      a ≤ (∫ u, profile J u ^ p ∂dω n) → ∀ u, profile J u ≤ R := by
  obtain ⟨v⟩ := directions_nonempty n
  let m := (dω n).real univ
  have ht : Tendsto (fun r : ℝ => m * r ^ p) atTop (𝓝 0) := by
    simpa only [neg_neg,mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).const_mul m
  obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop 1).and (ht.eventually (gt_mem_nhds ha))).exists
  have hδ : 0 < r⁻¹ := by positivity
  have hδr : r⁻¹ ≤ r := (inv_le_one_of_one_le₀ hr.le).trans hr.le
  let b := fun i : ℕ => (dω n).real (band i r v)
  have he : 0 < (p+d)/d := div_pos (by linarith) hd
  have hb : Tendsto (fun i => C ^ (-p/d) * b i ^ ((p+d)/d) +
      b i * (r⁻¹) ^ p + m * r ^ p) atTop (𝓝 (m * r ^ p)) := by
    have hu := band_limit r v
    simpa only [Real.zero_rpow he.ne',mul_zero,zero_mul,add_zero,zero_add,b] using
      ((((hu.rpow_const (Or.inr he.le)).const_mul (C ^ (-p/d))).add
        (hu.mul_const ((r⁻¹) ^ p))).add_const (m * r ^ p))
  obtain ⟨i,hi,hi'⟩ := ((eventually_gt_atTop 0).and (hb.eventually (gt_mem_nhds hr'))).exists
  refine ⟨i,Nat.cast_pos.mpr hi,?_⟩
  intro J hs hJ hC hA u
  by_contra! h
  obtain ⟨w,hw⟩ := long_segment (Nat.cast_pos.mpr hi) hs u h
  have h' := (three_regions hd hp hpd (profile_cont J) hJ hC hδ hδr hw)
  dsimp only at h'
  rw [band_same _ _ w v] at h'
  exact hi'.not_ge (hA.trans h')

end GaussFlow.Entropy
