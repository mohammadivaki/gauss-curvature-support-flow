module
public import GaussFlow.EntropyBasic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strict convexity in Lemma 3.1

The sign of the primitive is chosen so that all four optimization problems
are minimizations. We also use the supporting lines of the primitive in
the lower semicontinuity argument on p. 2151.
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


def orientation (p : ℝ) : ℝ := if p < 1 then 1 else -1

def primitive (p : ℝ) : ℝ → ℝ := fun t =>
  if p = 0 then -Real.log t else (-orientation p / p) * t ^ p

def weight (p t : ℝ) := orientation p * t ^ (p-1)

def functional (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) (x : Ambient n) :=
  ∫ u, primitive p (Center.gap K x u) / φ u ∂dω n

theorem primitive_cont (p : ℝ) : ContinuousOn (primitive p) (Ioi 0) := by
  unfold primitive
  by_cases hp : p = 0
  · simp only [hp,ite_true]
    exact (continuousOn_id.log (s := Ioi (0 : ℝ)) fun _ h => ne_of_gt h).neg
  simp only [ite_eq_right hp]
  exact continuousOn_const.mul (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx)))

theorem primitive_deriv (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive p) (-weight p t) t := by
  unfold primitive
  by_cases hp : p = 0
  · subst p
    simpa [weight,orientation,Real.rpow_neg_one] using! (Real.hasDerivAt_log ht.ne').neg
  simp only [ite_eq_right hp]
  apply (((hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.ne')).const_mul
    (-orientation p / p)).congr_deriv
  unfold weight
  field_simp

theorem weight_continuous (p : ℝ) : ContinuousOn (weight p) (Ioi 0) :=
  continuousOn_const.mul (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx)))

theorem weight_strictAnti (hp : p ≠ 1) : StrictAntiOn (weight p) (Ioi 0) := by
  intro x hx y _ hxy
  rcases lt_or_gt_of_ne hp with hp|hp
  · simpa only [weight,orientation,ite_eq_left hp,one_mul] using
      Real.rpow_lt_rpow_of_neg (show 0 < x from hx) hxy (sub_neg.mpr hp)
  · simp only [weight,orientation,ite_eq_right hp.not_gt,neg_one_mul,neg_lt_neg_iff]
    exact Real.rpow_lt_rpow (le_of_lt hx) hxy (sub_pos.mpr hp)

theorem primitive_cont' (hp : 0 < p) : Continuous (primitive p) := by
  unfold primitive
  simp only [ite_eq_right hp.ne']
  exact continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))

/-- The strict supporting line inequality, also at the endpoint 0 for p > 0. -/
theorem strict_tangent (hp : p ≠ 1) (ha : 0 < a) (hb : 0 < b ∨ (0 < p ∧ 0 ≤ b))
    (hne : a ≠ b) : primitive p a + (a-b) * weight p a < primitive p b := by
  have hc : ContinuousOn (primitive p) (Icc b a) := by
    rcases hb with hb | ⟨hp,_⟩
    · exact (primitive_cont p).mono fun _ hx => hb.trans_le hx.1
    · exact (primitive_cont' hp).continuousOn
  have hb' : 0 ≤ b := hb.elim le_of_lt And.right
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨c,hc',hd⟩ := exists_hasDerivAt_eq_slope (primitive p) (fun t => -weight p t) h
      ((primitive_cont p).mono (fun _ hx => ha.trans_le hx.1))
      (fun _ hx => primitive_deriv p (ha.trans hx.1))
    have ht := weight_strictAnti hp ha (ha.trans hc'.1) hc'.1
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hd
    linarith only [hd,mul_lt_mul_of_pos_right ht (sub_pos.mpr h)]
  · obtain ⟨c,hc',hd⟩ := exists_hasDerivAt_eq_slope (primitive p) (fun t => -weight p t) h
      hc (fun _ hx => primitive_deriv p (hb'.trans_lt hx.1))
    have ht := weight_strictAnti hp (hb'.trans_lt hc'.1) ha hc'.2
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hd
    linarith only [hd,mul_lt_mul_of_pos_right ht (sub_pos.mpr h)]

theorem tangent (hp : p ≠ 1) (ha : 0 < a) (hb : 0 < b ∨ (0 < p ∧ 0 ≤ b)) :
    primitive p a + (a-b) * weight p a ≤ primitive p b := by
  by_cases h : a = b
  · simp [h]
  exact (strict_tangent hp ha hb h).le

theorem functional_eq (hp : p ≠ 0) (φ : Profile n) (K : ConvexBody (Ambient n)) (x : Ambient n) :
    functional p φ K x = (-orientation p / p) * Center.energy K p φ x := by
  simp only [functional,primitive,ite_eq_right hp,Center.energy,moment,mul_div_assoc,integral_const_mul]

theorem functional_zero (φ : Profile n) (K : ConvexBody (Ambient n)) (x : Ambient n) :
    functional 0 φ K x = -logMoment (dω n) φ (Center.gap K x) := by
  simp [functional,primitive,logMoment,neg_div,integral_neg]

theorem functional_cont (p : ℝ) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hδ : 0 < δ) :
    ContinuousOn (functional p φ K) (core K δ) := by
  refine continuousOn_integral_of_compact_support (f := fun y u => primitive p (Center.gap K y u) / φ u)
    isCompact_univ ?_ (fun _ x _ hx => (hx (mem_univ x)).elim)
  have hc : Continuous (Function.uncurry (Center.gap K)) :=
    ((profile_cont K).comp continuous_snd).sub
      (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd))
  have hs : MapsTo (Function.uncurry (Center.gap K)) (core K δ ×ˢ univ) (Ioi 0) :=
    fun x hx => hδ.trans_le (hx.1 x.2)
  exact ((primitive_cont p).comp hc.continuousOn hs).div
    (hφ.comp continuous_snd).continuousOn (fun _ _ => (hφ₀ _).ne')

def plane (p : ℝ) (K : ConvexBody (Ambient n)) (x y : Ambient n) : Profile n :=
  fun u => primitive p (Center.gap K x u) + (Center.gap K x u - Center.gap K y u) * weight p (Center.gap K x u)

theorem plane_cont (p : ℝ) (hx : x ∈ interior (K : Set (Ambient n))) (y : Ambient n) :
    Continuous (plane p K x y) :=
  ((primitive_cont p).comp_continuous (gap_cont K x) (gap_pos hx)).add
    (((gap_cont K x).sub (gap_cont K y)).mul
      ((weight_continuous p).comp_continuous (gap_cont K x) (gap_pos hx)))

theorem plane_integral (p : ℝ) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hx : x ∈ interior (K : Set (Ambient n))) (y : Ambient n) :
    (∫ u, plane p K x y u / φ u ∂dω n) = functional p φ K x +
      orientation p * ∫ u : Sphere n, ⟪u.val,y-x⟫ * (Center.gap K x u ^ (p-1) / φ u) ∂dω n := by
  have hf : Continuous (fun u => primitive p (Center.gap K x u) / φ u) :=
    ((primitive_cont p).comp_continuous (gap_cont K x) (gap_pos hx)).div
    hφ (fun u => (hφ₀ u).ne')
  have hg : Continuous (fun u : Sphere n => ⟪u.val,y-x⟫ * (Center.gap K x u ^ (p-1) / φ u)) :=
    (continuous_subtypeVal.inner continuous_const).mul
      (RadiiFlow.Entropy.weight_cont hφ hφ₀ (gap_cont K x) (gap_pos hx) _)
  rw [functional,← integral_const_mul,← integral_add (int_of_cont hf) ((int_of_cont hg).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [plane,weight,Center.gap,inner_sub_right,real_inner_comm u.val]
  ring

theorem strict_integral (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) {f g : Profile n}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ u, f u ≤ g u)
    {v : Sphere n} (hlt : f v < g v) :
    (∫ u, f u / φ u ∂dω n) < ∫ u, g u / φ u ∂dω n := by
  have hf' : Continuous (fun u => f u / φ u) := hf.div hφ (fun u => (hφ₀ u).ne')
  have hg' : Continuous (fun u => g u / φ u) := hg.div hφ (fun u => (hφ₀ u).ne')
  have ht := integral_pos_of_integrable_nonneg_ne_zero (μ := dω n)
    (hg'.sub hf') (int_of_cont (hg'.sub hf'))
    (fun u => sub_nonneg.mpr (div_le_div_of_nonneg_right (hle u) (hφ₀ u).le))
    (sub_pos.mpr (div_lt_div_of_pos_right hlt (hφ₀ v))).ne'
  change 0 < ∫ u, g u / φ u - f u / φ u ∂dω n at ht
  rwa [integral_sub (int_of_cont hg') (int_of_cont hf'),sub_pos] at ht

theorem exists_gap_ne (K : ConvexBody (Ambient n)) (h : x ≠ y) :
    ∃ u, Center.gap K x u ≠ Center.gap K y u := by
  have hv := sub_ne_zero.mpr h
  let v : Sphere n := ⟨‖x-y‖⁻¹ • (x-y), by simp [norm_smul,hv]⟩
  refine ⟨v,fun he => ?_⟩
  have he' : ⟪x-y,v.val⟫ = 0 := by
    rw [inner_sub_left]
    unfold Center.gap at he
    linarith
  change ⟪x-y,‖x-y‖⁻¹ • (x-y)⟫ = 0 at he'
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at he'
  exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) (sq_pos_of_pos (norm_pos_iff.mpr hv))).ne' he'

def Domain (p : ℝ) (K : ConvexBody (Ambient n)) :=
  if 0 < p then (K : Set (Ambient n)) else interior (K : Set (Ambient n))

theorem mem_domain (p : ℝ) (hx : x ∈ interior (K : Set (Ambient n))) : x ∈ Domain p K := by
  unfold Domain
  split
  · exact interior_subset hx
  exact hx

theorem IsPoint.strict (he : IsPoint p φ K x) (hp : p ≠ 1)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hy : y ∈ Domain p K) (hne : x ≠ y) :
    functional p φ K x < functional p φ K y := by
  have hy' (u : Sphere n) : 0 < Center.gap K y u ∨ (0 < p ∧ 0 ≤ Center.gap K y u) := by
    unfold Domain at hy
    split at hy
    · exact Or.inr ⟨by assumption,sub_nonneg.mpr ((profile_support K).inner_le hy u)⟩
    exact Or.inl (gap_pos hy u)
  have hc : Continuous (fun u => primitive p (Center.gap K y u)) := by
    unfold Domain at hy
    split at hy
    · exact (primitive_cont' (by assumption : 0 < p)).comp (gap_cont K y)
    exact (primitive_cont p).comp_continuous (gap_cont K y) (gap_pos hy)
  obtain ⟨v,hv⟩ := exists_gap_ne K hne
  have h := strict_integral hφ hφ₀ (plane_cont p he.1 y) hc
    (fun u => tangent hp (he.pos u) (hy' u)) (v := v) (strict_tangent hp (he.pos v) (hy' v) hv)
  rwa [plane_integral p hφ hφ₀ he.1,he.2,mul_zero,add_zero] at h

theorem IsPoint.unique (hx : IsPoint p φ K x) (hy : IsPoint p φ K y)
    (hp : p ≠ 1) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) : x = y := by
  by_contra hne
  exact (hx.strict hp hφ hφ₀ (mem_domain p hy.1) hne).not_ge
    (hy.strict hp hφ hφ₀ (mem_domain p hx.1) (Ne.symm hne)).le

theorem isPoint_even (p : ℝ) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφe : ∀ u, φ (-u) = φ u) (hK : ∀ u, profile K (-u) = profile K u) :
    IsPoint p φ K 0 := by
  obtain ⟨x,hx⟩ := hi
  refine ⟨interior_of_gap (fun u => ?_),?_⟩
  · have hh := gap_pos hx u
    have hh' := gap_pos hx (-u)
    rw [Center.gap,hK,coe_neg_sphere,inner_neg_right] at hh'
    rw [gap_zero]
    unfold Center.gap at hh
    linarith
  · rw [gap_zero]
    exact centered_of_even p hφe hK

theorem point_eq (hp : p ≠ 1) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (he : IsPoint p φ K x) : point p φ K = x := by
  have hex : ∃ z, IsPoint p φ K z := ⟨x,he⟩
  rw [point,ite_eq_right hp,dite_eq_left hex]
  exact IsPoint.unique hex.choose_spec he hp hφ hφ₀

theorem point_even (p : ℝ) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hφe : ∀ u, φ (-u) = φ u) (hK : ∀ u, profile K (-u) = profile K u) :
    point p φ K = 0 := by
  by_cases hp : p = 1
  · rw [point,ite_eq_left hp]
  exact point_eq hp hφ hφ₀ (isPoint_even p hi hφe hK)

end GaussFlow.Entropy
