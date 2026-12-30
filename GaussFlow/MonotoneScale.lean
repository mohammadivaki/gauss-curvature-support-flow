module
public import GaussFlow.MonotoneB
public import GaussFlow.EntropyCorollary
public import GaussFlow.CapScale

/-! # The dilation invariance used in §§7–8 -/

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

def logRoot (p : ℝ) (φ h : Profile n) : ℝ :=
  if p = 0 then logMoment (dω n) φ h / mass (dω n) φ
  else Real.log (moment (dω n) φ p h) / p

theorem logRoot_scale (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hh : Continuous h) (hh₀ : ∀ u, 0 < h u) (p : ℝ) (hr : 0 < r) :
    logRoot p φ (fun u => r * h u) = Real.log r + logRoot p φ h := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) hφ hφ₀
  unfold logRoot
  split
  · rw [logMoment_mul hφ hφ₀ hh hh₀ hr]
    field_simp
  · next hp =>
      rw [moment_mul hh₀ p hr,Real.log_mul (Real.rpow_pos_of_pos hr _).ne'
        (moment_pos (dω n) hφ hφ₀ hh hh₀ p).ne',Real.log_rpow hr]
      field_simp

theorem invariantA_exp (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K) :
    invariantA p φ K = vol K * Real.exp (-((n:ℝ)+1) * logRoot p φ (shifted p φ K)) := by
  unfold invariantA logRoot
  split
  · rw [mul_div_assoc]
  · rw [Real.rpow_def_of_pos (shifted_moment_pos hn hi hφ hφ₀ ha)]
    congr 2
    ring

theorem profile_scale (K : ConvexBody (Ambient n)) (hr : 0 < r) :
    profile (r • K) = fun u => r * profile K u :=
  funext fun u => ConvexBody.innerSupportFun_smul hr.le K u.val

theorem Admissible.scale (ha : Admissible p φ K) (hr : 0 < r) :
    Admissible p φ (r • K) := by
  rcases ha with h|h|⟨he,hK⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Admissible.of_even _ he (fun u => by simp only [profile_scale K hr,hK])

theorem scaled_center (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K)
    (hc : point p φ K = 0) (hr : 0 < r) : point p φ (r • K) = 0 := by
  have he := point_spec hn hi hφ hφ₀ ha
  rw [hc] at he
  have hp := he.pos
  have hm := he.2
  rw [gap_zero] at hp hm
  refine point_zero hn hφ hφ₀ (interior_of_gap ?_) ?_
  · rw [gap_zero,profile_scale K hr]
    exact fun u => mul_pos hr (hp u)
  · rw [profile_scale K hr]
    exact centered_scale hm hp hr

theorem scaled_shift (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K)
    (hc : point p φ K = 0) (hr : 0 < r) :
    shifted p φ (r • K) = fun u => r * shifted p φ K u := by
  rw [shifted,scaled_center hn hi hφ hφ₀ ha hc hr,gap_zero,profile_scale K hr,shifted,hc,gap_zero]

theorem invariantA_scale (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K)
    (hc : point p φ K = 0) (hr : 0 < r) :
    invariantA p φ (r • K) = invariantA p φ K := by
  have hp := shifted_pos hn hi hφ hφ₀ ha
  rw [invariantA_exp hn (cap_interior_smul hi hr) hφ hφ₀ (ha.scale hr),
    invariantA_exp hn hi hφ hφ₀ ha,cap_vol_smul hr,scaled_shift hn hi hφ hφ₀ ha hc hr,
    logRoot_scale hφ hφ₀ (shifted_cont _ _ _) hp p hr,mul_add,Real.exp_add,
    neg_mul,Real.exp_neg,← Nat.cast_one (R:=ℝ),← Nat.cast_add,Real.exp_natCast_mul,Real.exp_log hr]
  field_simp

theorem scaled_density (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K)
    (hc : point p φ K = 0) (hr : 0 < r) (u : Sphere n) :
    density p φ (r • K) u = r ^ n * density p φ K u := by
  have hpos := shifted_pos hn hi hφ hφ₀ ha
  simp only [density,coefficient,cap_vol_smul hr,scaled_shift hn hi hφ hφ₀ ha hc hr,
    moment_mul hpos p hr]
  rw [density_scale_factor n (shifted_moment_pos hn hi hφ hφ₀ ha) (hpos u) _ p hr,mul_div_assoc]

theorem scaled_volume (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K)
    (hc : point p φ K = 0) (hr : 0 < r) :
    vol (image p φ (r • K)) = r^(n+1)*vol (image p φ K) := by
  have I := image_spec hn hi hφ hφ₀ ha
  have I' := image_spec hn (cap_interior_smul hi hr) hφ hφ₀ (ha.scale hr)
  rw [← cap_vol_smul hr]
  apply vol_eq_of_area hn (cap_interior_smul I.full hr) I'.full
  rw [I'.area,area_dilate hr I.area]
  simp only [scaled_density hn hi hφ hφ₀ ha hc hr]

theorem invariantB_scale (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ K)
    (hc : point p φ K = 0) (hr : 0 < r) :
    invariantB p φ (r • K) = invariantB p φ K := by
  rw [invariantB,invariantB,invariantA_scale hn hi hφ hφ₀ ha hc hr,cap_vol_smul hr,
    scaled_volume hn hi hφ hφ₀ ha hc hr,mul_div_mul_left _ _ (pow_pos hr _).ne']

end GaussFlow.Entropy
