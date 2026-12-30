module

public import GaussFlow.EntropyClass
public import UnifiedFlow.Bounds
public import UnifiedFlow.ImageDilation
public import UnifiedFlow.Data
public import UnifiedFlow.ShortSolutions

/-!
# Corollary 7.5

The moment condition is preserved. Monotonicity of the volume at fixed
moment puts every volume-normalized body in the entropy class determined
by the initial one. Theorem 7.4 then gives the two support bounds.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open RadiiFlow.Parabolic UnifiedFlow UnifiedFlow.Bounds

namespace GaussFlow.Entropy

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {p a : ℝ} {K : ConvexBody (Ambient n)}
    {φ h : Profile n}

/-- The entropy threshold at fixed volume. -/
def threshold (p c : ℝ) (φ : Profile n) :=
  if p = 0 then Real.exp (-(Real.log c * mass (dω n) φ) / omega n)
  else c ^ p * mass (dω n) φ

theorem threshold_pos (p : ℝ) {c : ℝ} (hc : 0 < c)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    0 < threshold p c φ := by
  let : Nonempty (Sphere n) := directions_nonempty n
  unfold threshold
  split
  · exact Real.exp_pos _
  exact mul_pos (Real.rpow_pos_of_pos hc _) (mass_pos _ hφ hφ₀)

theorem slice_class (hn : 0 < n) (ha : 0 < a) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (H : Slice p a φ K h)
    (hc : (φ = (fun _ => 1) ∧ p ≠ 1) ∨ p ≤ -(n:ℝ) ∨
      ((∀ u, φ (-u) = φ u) ∧ (∀ u, h (-u) = h u))) :
    let b := threshold p ((omega n / a)^(((n:ℝ)+1)⁻¹)) φ
    ∃ J : ConvexBody (Ambient n), InClass p b φ J ∧
      profile J = fun u => dilation h * h u := by
  intro b
  let : Nonempty (Sphere n) := directions_nonempty n
  have he : UnifiedFlow.Image.supportFn K = h := by
    funext u
    refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr (fun x hx =>
      H.supp.inner_le hx u)) ?_
    obtain ⟨x,hx,hxu⟩ := (H.supp u).1
    rw [← hxu]
    exact ConvexBody.inner_le_innerSupportFun u.val hx
  have hv : a ≤ V h := by
    rw [← he]
    exact H.vol.trans_eq (WeakRescale.volume_eq K).symm
  have hd := dilation_pos (ha.trans_le hv)
  let c := (omega n / a)^(((n:ℝ)+1)⁻¹)
  have hc' : dilation h ≤ c := Real.rpow_le_rpow
    (div_pos (omega_pos n) (ha.trans_le hv)).le
    (div_le_div_of_nonneg_left (omega_pos n).le ha hv) (by positivity)
  let J := UnifiedFlow.Image.rescaled K
  have hj : profile J = fun u => dilation h * h u := by
    funext u
    change (dilation (UnifiedFlow.Image.supportFn K) • K).innerSupportFun u.val = _
    rw [he,ConvexBody.innerSupportFun_smul hd.le]
    exact congrArg (dilation h * ·) (congrFun he u)
  have h₀ : (0 : Ambient n) ∈ interior (J : Set (Ambient n)) := by
    apply interior_of_gap
    rw [gap_zero,hj]
    exact fun u => mul_pos hd (H.pos u)
  have hvol : UnifiedFlow.Image.vol J = omega n :=
    UnifiedFlow.Image.shrink_volume (show 0 < V (UnifiedFlow.Image.supportFn K) by
      rw [he]; exact ha.trans_le hv)
  have hpoint : point p φ J = 0 := point_zero hn hφ hφ₀ h₀ (by
    rw [hj]; exact centered_scale H.center H.pos hd)
  have had : Admissible p φ J := by
    rcases hc with h|h|⟨heφ,heh⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Admissible.of_even p heφ (fun u => by simp only [hj,heh])
  refine ⟨J,⟨⟨0,h₀⟩,had,hvol,hpoint,?_⟩,hj⟩
  have hm := mass_pos (dω n) hφ hφ₀
  rw [hj]
  rcases lt_trichotomy p 0 with hp|hp|hp
  · simp only [Bound,ite_eq_right hp.not_gt,ite_eq_right hp.ne,b,threshold,
      moment_mul H.pos p hd,H.norm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd hc' hp.le) hm.le
  · simp only [Bound,ite_eq_right (not_lt_of_ge hp.le),ite_eq_left hp,b,threshold,
      logMoment_mul hφ hφ₀ H.cont H.pos hd,H.log hp,add_zero]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
      (mul_le_mul_of_nonneg_right (Real.log_le_log hd hc') hm.le)) (omega_pos n).le)
  simp only [Bound,ite_eq_left hp,b,threshold,ite_eq_right hp.ne',moment_mul H.pos p hd,H.norm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hc' hp.le) hm.le

/-- Corollary 7.5 in physical time. No uniform curvature or support
bound occurs in the hypotheses on the auxiliary flow. -/
theorem corollary_7_5 (hn : 0 < n) (hp : -((n:ℝ)+1) < p)
    {ψ s : Ambient n → ℝ} (hψ : Newton.Smooth ψ) (hψ₀ : ∀ u : Sphere n, 0 < ψ u.val)
    (hs : Newton.Smooth s) (hs₀ : ∀ u : Sphere n, 0 < s u.val)
    (had : UnifiedFlow.Admissible p (restrictSphere ψ) (restrictSphere s))
    {D : Set ℝ} {z : ℝ → Spherical.Space n} {A τ : ℝ → ℝ}
    (F : Started hn p ψ z) (U : Unscale n p ψ s z D A τ)
    (hi : supp z 0 = scaledInitial p ψ s) :
    let H := stretched A τ (supp z)
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ t ∈ D, ∀ u, dilation (H t) * H t u ∈ Icc r R := by
  intro H
  let : Nonempty (Sphere n) := directions_nonempty n
  let g := restrictSphere ψ
  have h₀ : (0:ℝ) ∈ Ici (0:ℝ) := le_rfl
  have hcases := normalized_data hn hψ hψ₀ hs hs₀ (convex_Ici _) h₀
    (Trajectory.global F.flow) hi had
  have hinit : Centered p g (supp z 0) := by
    rcases hcases with ⟨he,hg⟩|⟨h,_⟩
    · exact centered_of_even p hg (he 0 h₀)
    exact h
  have hl (h : p = 0) : logMoment (dω n) g (supp z 0) = 0 := by
    rw [hi,h]
    exact normalized_logMoment hψ.cont hψ₀ hs.cont hs₀
  have E := F.evolution
  obtain ⟨hv,hsl⟩ := normalized_slices hn hψ.cont hψ₀ (convex_Ici _) h₀
    (Subset.refl _) E.path E.motion E.init hl hinit
  have hb := threshold_pos p
    (Real.rpow_pos_of_pos (div_pos (omega_pos n) hv) (((n:ℝ)+1)⁻¹)) hψ.cont hψ₀
  obtain ⟨r,R,hr,hR,hb'⟩ := theorem_7_4 hn hp hb hψ.cont hψ₀
  refine ⟨r,R,hr,hR,?_⟩
  intro t ht u
  obtain ⟨K,hK⟩ := hsl _ (U.maps ht)
  have hc : (g = (fun _ => 1) ∧ p ≠ 1) ∨ p ≤ -(n:ℝ) ∨
      ((∀ u, g (-u) = g u) ∧ (∀ u, supp z (τ t) (-u) = supp z (τ t) u)) := by
    rcases hcases with ⟨he,hg⟩|⟨_,h|⟨h,hp'⟩⟩
    · exact Or.inr (Or.inr ⟨hg,he _ (U.maps ht)⟩)
    · exact Or.inr (Or.inl h)
    exact Or.inl ⟨funext h,hp'⟩
  obtain ⟨J,hJ,hj⟩ := slice_class hn hv hψ.cont hψ₀ hK hc
  have h := hb' J hJ u
  rw [hj] at h
  change dilation (stretched A τ (supp z) t) * (A (τ t) * supp z (τ t) u) ∈ _
  rw [← mul_assoc,F.dilation_eq U ht]
  exact h

end GaussFlow.Entropy
