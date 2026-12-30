import GaussFlow.AndrewsLimitLocal

/-! # The speed in the weighted norm

The derivative of the multiplier is twice the integral of the square
of the relative speed with weight h^p/φ, divided by the fixed mass.
We apply the Cauchy–Schwarz inequality to each fixed continuous test.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow.Andrews

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

open RadiiFlow.Entropy

variable {p b t : ℝ} {g : Profile 1} {z : ℝ → Spherical.Space 1}
    (F : RadiiFlow.Orbit.Evolution one_pos p g z)
    (w : ContinuousMap (Directions 1) ℝ)

def relative (p : ℝ) (g : Profile 1) (z : ℝ → Spherical.Space 1) (t : ℝ) (u : Directions 1) :=
  g u * supp z t u ^ (1-p) * dens 1 z t u - Image.eta 1 g z t

def tested (w : ContinuousMap (Directions 1) ℝ) (x : Spherical.Space 1) : ℝ :=
  ∫ u, w u * Spherical.Space.S 1 x u ∂dω 1

theorem tested_continuous : Continuous (tested w) :=
  (integrate (dω 1)).continuous.comp (continuous_const.mul (Spherical.Space.S 1).continuous)

private theorem young {x a m : ℝ} (hx : 0 < x) (ha : 0 < a) (w r V : ℝ)
    (hb : w^2 * a * x^(2-p) ≤ m) :
    2*r*(w*(x*V)) ≤ r^2 * m + x^p/a*V^2 := by
  have hp := div_pos (Real.rpow_pos_of_pos hx p) ha
  have hi : (w*x)^2 ≤ m*(x^p/a) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb hp.le)
    rw [mul_pow,mul_assoc _ (x^(2-p)),← mul_div_assoc,← Real.rpow_add hx,sub_add_cancel,
      Real.rpow_two]
    field_simp
  apply le_of_mul_le_mul_right _ hp
  linarith only [sq_nonneg (r*(w*x)-(x^p/a)*V),mul_le_mul_of_nonneg_left hi (sq_nonneg r)]

private theorem scalar {A B v u : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hu : 0 ≤ u)
    (h : ∀ r : ℝ, 2*r*v ≤ A*r^2 + B*u) :
    v ≤ (A+B)*Real.sqrt u := by
  have hn := add_pos_of_nonneg_of_pos hA hB
  rcases hu.eq_or_lt with he|hu
  · rw [← he,Real.sqrt_zero,mul_zero]
    by_contra! hpos
    let r := v/(A+B)
    have hr : 0 < r := div_pos hpos hn
    have hr' : r*(A+B) = v := div_mul_cancel₀ _ hn.ne'
    have h' := h r
    rw [← he,mul_zero,add_zero] at h'
    have hl := le_of_mul_le_mul_left (show r*(2*v) ≤ r*(r*A) by linarith only [h']) hr
    linarith only [hl,hr',mul_pos hr hB,hpos]
  have hs := Real.sqrt_pos.mpr hu
  have h' := h (Real.sqrt u)
  have he := Real.sq_sqrt hu.le
  apply le_of_mul_le_mul_left _ hs
  linarith only [h',congrArg (fun x => B*x) he,mul_pos hn (sq_pos_of_pos hs)]

include F

theorem derivative_test (ht : 0 < t) :
    HasDerivAt (tested w ∘ z)
      (∫ u, w u * (supp z t u * relative p g z t u) ∂dω 1) t := by
  have hm : t ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici,mem_Ioi]
  have hz := (F.diff.differentiableAt (isOpen_interior.mem_nhds hm)).hasDerivAt
  have hs := (Spherical.Space.S 1).hasFDerivAt.comp_hasDerivAt (f:=z) t hz
  have hmul := (hasDerivAt_const t w).mul hs
  rw [zero_mul,zero_add] at hmul
  have hd := (integrate (dω 1)).hasFDerivAt.comp_hasDerivAt t hmul
  have he (u) : Spherical.Space.S 1 (deriv z t) u = supp z t u * relative p g z t u := by
    have hh : 0 < supp z t u := ((F.motion t ht.le).2 u).1
    have hp : supp z t u ^ (2-p) = supp z t u ^ (1-p) * supp z t u := by
      rw [← Real.rpow_add_one hh.ne',show 1-p+1=2-p by ring]
    have h := ((ContinuousMap.evalCLM (M:=ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t hs).unique
      ((((F.motion t ht.le).2 u).2).hasDerivAt (Ici_mem_nhds ht))
    refine h.trans ?_
    change g u * supp z t u ^ (2-p) * dens 1 z t u - supp z t u * Image.eta 1 g z t = _
    rw [hp,relative]
    ring
  exact hd.congr_deriv (integral_congr_ae (Eventually.of_forall fun u => congrArg (w u * ·) (he u)))

theorem derivative_eta (ht : 0 < t) :
    2 * (∫ u, supp z t u ^ p / g u * relative p g z t u ^ 2 ∂dω 1) =
      mass (dω 1) g * deriv (Image.eta 1 g z) t := by
  let _ : Nonempty (Sphere 1) := directions_nonempty 1
  have hm := mass_pos (dω 1) F.contφ F.posφ
  have he : moment (dω 1) g p (supp z t) = mass (dω 1) g := F.conserved ht.le
  have hh : Continuous (supp z t) := (Spherical.Space.S 1 (z t)).continuous
  have hd : Continuous (dens 1 z t) := Orbit.density_cont (Orbit.Model 1 one_pos) (z t)
  rw [(Image.eta_deriv F ht).deriv,gap_identity F.contφ F.posφ hh
    (fun u => ((F.motion _ ht.le).2 u).1) hd,he]
  have hid (y : ℝ) : 2*y = mass (dω 1) g *
      ((((1:ℕ):ℝ)+1) * (mass (dω 1) g * y) / mass (dω 1) g / mass (dω 1) g) := by
    rw [Nat.cast_one]
    field_simp
    ring
  exact hid _

theorem test_bound (hp : p < 1) (hb : ∀ t, 0 ≤ t → ∀ u, supp z t u ≤ b) :
    ∃ N > (0:ℝ), ∀ t, 0 < t → 0 ≤ deriv (Image.eta 1 g z) t ∧
      deriv (tested w ∘ z) t ≤ N * Real.sqrt (deriv (Image.eta 1 g z) t) := by
  let _ : Nonempty (Sphere 1) := directions_nonempty 1
  have hm := mass_pos (dω 1) F.contφ F.posφ
  have hc : Continuous (fun u => w u ^ 2 * g u * b^(2-p)) :=
    ((w.continuous.pow 2).mul F.contφ).mul continuous_const
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let M := max 0 R
  let A := (dω 1).real univ * M
  have hA : 0 ≤ A := mul_nonneg measureReal_nonneg (le_max_left _ _)
  have hB := half_pos hm
  refine ⟨A + mass (dω 1) g / 2, add_pos_of_nonneg_of_pos hA hB, fun t ht => ?_⟩
  let W := fun u => supp z t u ^ p / g u * relative p g z t u ^ 2
  have hh : Continuous (supp z t) := (Spherical.Space.S 1 (z t)).continuous
  have hd : Continuous (dens 1 z t) := Orbit.density_cont (Orbit.Model 1 one_pos) (z t)
  have hh₀ (u) : 0 < supp z t u := ((F.motion t ht.le).2 u).1
  have hr (q : ℝ) : Continuous (fun u => supp z t u ^ q) :=
    hh.rpow_const (fun u => Or.inl (hh₀ u).ne')
  have hv : Continuous (relative p g z t) :=
    ((F.contφ.mul (hr (1-p))).mul hd).sub continuous_const
  have hW : Continuous W := ((hr p).div F.contφ (fun u => (F.posφ u).ne')).mul (hv.pow 2)
  have hη : mass (dω 1) g / 2 * deriv (Image.eta 1 g z) t = ∫ u, W u ∂dω 1 := by
    rw [div_mul_eq_mul_div,← derivative_eta F ht,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hη' : 0 ≤ deriv (Image.eta 1 g z) t := by
    apply nonneg_of_mul_nonneg_right _ hB
    rw [hη]
    exact integral_nonneg (fun u => mul_nonneg
      (div_pos (Real.rpow_pos_of_pos (hh₀ u) _) (F.posφ u)).le (sq_nonneg _))
  refine ⟨hη',scalar hA hB hη' (fun r => ?_)⟩
  have hb' (u) : w u^2 * g u * supp z t u^(2-p) ≤ M :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hh₀ u).le (hb t ht.le u)
      (by linarith : 0 ≤ 2-p)) (mul_nonneg (sq_nonneg _) (F.posφ u).le)).trans
        ((Real.le_norm_self _).trans ((hR u (mem_univ _)).trans (le_max_right _ _)))
  have hl := (integrable_cont (dω 1) (w.continuous.mul (hh.mul hv))).const_mul (2*r)
  have hr' := integrable_const (μ:=dω 1) (r^2 * M)
  have hW' := integrable_cont (dω 1) hW
  have hi := integral_mono hl (hr'.add hW') (fun u =>
    young (hh₀ u) (F.posφ u) (w u) r (relative p g z t u) (hb' u))
  simp only [Pi.add_apply] at hi
  rw [integral_add hr' hW',integral_const,smul_eq_mul,integral_const_mul] at hi
  rw [(derivative_test F w ht).deriv,hη,show A*r^2 = (dω 1).real univ * (r^2*M) by
    unfold A; ring]
  exact hi

end GaussFlow.Andrews
