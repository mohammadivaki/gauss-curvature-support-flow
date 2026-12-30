/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images.
https://github.com/mohammadivaki/curvature-image-iterations/blob/1b98da54faa2e9d545f0d114d457b7cb0e9ab8da/CurvatureImageIterations/ConvexGeometry/EntropyPoint.lean
-/
module

public import GaussFlow.MonotonePole
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxSynthPendingDepth 3

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Helper: strict `lintegral` inequality from strict pointwise inequality on a positive-measure set -/

lemma lintegral_lt_of_le_of_lt_on {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_fin : ∫⁻ x, f x ∂μ ≠ ⊤)
    (hfg : ∀ x, f x ≤ g x)
    {U : Set α} (hU_pos : 0 < μ U) (hlt : ∀ x ∈ U, f x < g x) :
    ∫⁻ x, f x ∂μ < ∫⁻ x, g x ∂μ := by
  let d : α → ℝ≥0∞ := fun x => g x - f x
  have hd_meas : Measurable d := hg_meas.sub hf_meas
  have hsum : ∀ x, f x + d x = g x := fun x => add_tsub_cancel_of_le (hfg x)
  have hU_sub : U ⊆ Function.support d := fun x hx =>
    (tsub_pos_iff_lt.mpr (hlt x hx)).ne'
  have hd_pos : 0 < ∫⁻ x, d x ∂μ := by
    rw [lintegral_pos_iff_support hd_meas]
    exact hU_pos.trans_le (measure_mono hU_sub)
  have hadd : ∫⁻ x, g x ∂μ = (∫⁻ x, f x ∂μ) + (∫⁻ x, d x ∂μ) := by
    rw [← lintegral_add_left hf_meas]
    exact lintegral_congr fun x => (hsum x).symm
  rw [hadd]
  exact ENNReal.lt_add_right hf_fin hd_pos.ne'

/-! ### Energy functionals on a convex body `M` -/

/-- Extended-real `p`-energy functional for `p < 0`:
`ℰ_{p,φ}(M, x) = ∫⁻_{𝕊ⁿ⁻¹} (φ(u))⁻¹ (h_M(u) - ⟪x, u⟫)_+^p dσ(u) ∈ [0, ∞]`. -/
def negEnergy {n : ℕ} (p : ℝ) (φ : PosContSphere n) (M : ConvexBody (E n)) (x : E n) : ℝ≥0∞ :=
  ∫⁻ u : Sphere n,
    (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪x, u.1⟫)) ^ p
    ∂(sphereMeasure n)

lemma supportOnSphere_sub_inner_eq_translate {n : ℕ} (M : ConvexBody (E n)) (x : E n) (u : Sphere n) :
    supportOnSphere M u - ⟪x, u.1⟫ = supportOnSphere (translate M (-x)) u := by
  change supportFn M u.1 - ⟪x, u.1⟫ = supportFn (translate M (-x)) u.1
  rw [supportFn_translate, inner_neg_left]; ring

lemma supportOnSphere_sub_inner_nonneg {n : ℕ} {M : ConvexBody (E n)} {x : E n}
    (hx : x ∈ M) (u : Sphere n) : 0 ≤ supportOnSphere M u - ⟪x, u.1⟫ :=
  sub_nonneg.mpr (inner_le_supportFn hx u.1)

lemma supportOnSphere_sub_inner_pos {n : ℕ} {M : ConvexBody (E n)} {x : E n}
    (hx : x ∈ interior (M : Set (E n))) (u : Sphere n) :
    0 < supportOnSphere M u - ⟪x, u.1⟫ := by
  rw [supportOnSphere_sub_inner_eq_translate]
  exact supportOnSphere_pos_of_hasOriginInInterior (hasOriginInInterior_translate_neg hx) u

lemma negEnergy_eq_ofReal_integral {n : ℕ} {p : ℝ} (φ : PosContSphere n)
    {M : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (M : Set (E n))) :
    negEnergy p φ M x =
      ENNReal.ofReal (∫ u : Sphere n,
        (supportOnSphere M u - ⟪x, u.1⟫) ^ p / φ u ∂(sphereMeasure n)) := by
  have hint : Integrable (fun u : Sphere n => (supportOnSphere M u - ⟪x, u.1⟫) ^ p / φ u)
      (sphereMeasure n) := by
    refine integrable_of_continuous_sphere ?_
    exact (((continuous_supportOnSphere M).sub
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).rpow_const fun u =>
        Or.inl (supportOnSphere_sub_inner_pos hx u).ne').div φ.continuous fun u => φ.ne_zero u
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => div_nonneg
      (Real.rpow_nonneg (supportOnSphere_sub_inner_pos hx u).le p) (φ.nonneg u))]
  refine lintegral_congr fun u => ?_
  have hpos := supportOnSphere_sub_inner_pos hx u
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (φ.nonneg u)),
    ENNReal.ofReal_inv_of_pos (φ.pos u), ← ENNReal.ofReal_rpow_of_pos hpos]

lemma negEnergy_lt_top {n : ℕ} {p : ℝ} (φ : PosContSphere n)
    {M : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (M : Set (E n))) :
    negEnergy p φ M x < ⊤ := by
  rw [negEnergy_eq_ofReal_integral φ hx]; exact ENNReal.ofReal_lt_top

/-! ### Lower semicontinuity and strict midpoint extremizer uniqueness -/

lemma lsc_negEnergy {n : ℕ} {p : ℝ} (φ : PosContSphere n)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    {x : ℕ → E n} {q : E n}
    (hM : Tendsto M atTop (𝓝 L)) (hx : Tendsto x atTop (𝓝 q)) :
    negEnergy p φ L q ≤ liminf (fun k => negEnergy p φ (M k) (x k)) atTop := by
  have hmeas : ∀ k, Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere (M k) u - ⟪x k, u.1⟫)) ^ p) :=
    fun k => (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere (M k)).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hpt : ∀ u : Sphere n,
      Tendsto (fun k => (ENNReal.ofReal (φ u))⁻¹ *
          (ENNReal.ofReal (supportOnSphere (M k) u - ⟪x k, u.1⟫)) ^ p)
        atTop (𝓝 ((ENNReal.ofReal (φ u))⁻¹ *
          (ENNReal.ofReal (supportOnSphere L u - ⟪q, u.1⟫)) ^ p)) := by
    intro u
    have hsupp : Tendsto (fun k => supportOnSphere (M k) u) atTop (𝓝 (supportOnSphere L u)) := by
      rw [Metric.tendsto_atTop] at hM ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hM ε hε
      exact ⟨N, fun k hk => by
        rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN k hk)⟩
    have hinner : Tendsto (fun k => ⟪x k, u.1⟫) atTop (𝓝 ⟪q, u.1⟫) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).tendsto q).comp hx
    have hsub := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hsupp.sub hinner)
    have hrpow := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hsub
    exact ENNReal.Tendsto.const_mul hrpow
      (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (φ.pos u)).ne'))
  calc negEnergy p φ L q
      = ∫⁻ u : Sphere n, liminf (fun k => (ENNReal.ofReal (φ u))⁻¹ *
          (ENNReal.ofReal (supportOnSphere (M k) u - ⟪x k, u.1⟫)) ^ p) atTop
          ∂(sphereMeasure n) := by
        refine lintegral_congr fun u => (hpt u).liminf_eq.symm
    _ ≤ liminf (fun k => negEnergy p φ (M k) (x k)) atTop :=
        lintegral_liminf_le hmeas

private lemma strictConvexOn_rpow_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => t ^ p) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Ioi (0 : ℝ)) :=
    fun t (ht : 0 < t) => (Real.continuousAt_rpow_const t p (Or.inl ht.ne')).continuousWithinAt
  have hderiv1 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
    fun t (ht : 0 < t) => by
      simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')
  have hderiv2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (deriv fun x : ℝ => x ^ p) (p * (p - 1) * t ^ (p - 2)) t := by
    intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have heq : (deriv fun x : ℝ => x ^ p) =ᶠ[𝓝 t] fun x : ℝ => p * x ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact (hderiv1 x hx).deriv
    have hd : HasDerivAt (fun x : ℝ => p * x ^ (p - 1)) (p * ((p - 1) * t ^ (p - 1 - 1))) t :=
      (((hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht_pos.ne')).congr_deriv (by simp)).const_mul p
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    ring_nf
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ)) hcont fun t ht => ?_
  change 0 < deriv (deriv fun x : ℝ => x ^ p) t
  rw [(hderiv2 t ht).deriv]
  have hpp : 0 < p * (p - 1) := mul_pos_of_neg_of_neg hp (by linarith)
  exact mul_pos hpp (Real.rpow_pos_of_pos ht _)

/-- Strict midpoint decrease for `negEnergy` (`p < 0`): if `e ∈ interior M`, `q ∈ M`, `q ≠ e`,
and `negEnergy p φ M q ≤ negEnergy p φ M e`, then the midpoint `(1/2) • (e + q) ∈ interior M`
has strictly smaller `negEnergy` than `e`. -/
lemma negEnergy_midpoint_lt {n : ℕ} {p : ℝ} (hp : p < 0) (φ : PosContSphere n)
    {M : ConvexBody (E n)} {e q : E n}
    (he : e ∈ interior (M : Set (E n))) (hq : q ∈ M) (hne : q ≠ e)
    (hle : negEnergy p φ M q ≤ negEnergy p φ M e) :
    negEnergy p φ M ((1 / 2 : ℝ) • (e + q)) < negEnergy p φ M e := by
  let m : E n := (1 / 2 : ℝ) • (e + q)
  have hm_int : m ∈ interior (M : Set (E n)) := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
    refine mem_interior.mpr ⟨Metric.ball m (r / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hr_pos)⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let y' : E n := e + (2 : ℝ) • (y - m)
    have hy'_mem : y' ∈ M := by
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hy_eq : y = (1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • q := by
      dsimp [y', m]; module
    rw [hy_eq]
    exact M.convex hy'_mem hq (by norm_num) (by norm_num) (by norm_num)
  have hsc := strictConvexOn_rpow_neg hp
  have hmid_val : ∀ u : Sphere n,
      supportOnSphere M u - ⟪m, u.1⟫ =
        (1 / 2 : ℝ) * (supportOnSphere M u - ⟪e, u.1⟫) +
        (1 / 2 : ℝ) * (supportOnSphere M u - ⟪q, u.1⟫) := fun u => by
    dsimp [m]; rw [real_inner_smul_left, inner_add_left]; ring
  have hpt_le : ∀ u : Sphere n,
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p ≤
      ((ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
       (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) / 2 := by
    intro u
    have ha : 0 < supportOnSphere M u - ⟪e, u.1⟫ := supportOnSphere_sub_inner_pos he u
    have hb : 0 ≤ supportOnSphere M u - ⟪q, u.1⟫ := supportOnSphere_sub_inner_nonneg hq u
    have hmc : 0 < supportOnSphere M u - ⟪m, u.1⟫ := supportOnSphere_sub_inner_pos hm_int u
    by_cases hb0 : supportOnSphere M u - ⟪q, u.1⟫ = 0
    · rw [hb0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hp,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
        add_top, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact le_top
    · have hb_pos : 0 < supportOnSphere M u - ⟪q, u.1⟫ := lt_of_le_of_ne hb (Ne.symm hb0)
      set a := supportOnSphere M u - ⟪e, u.1⟫
      set b := supportOnSphere M u - ⟪q, u.1⟫
      have hconv : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p ≤ (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p := by
        simpa only [smul_eq_mul] using hsc.convexOn.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb_pos)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [← hmid_val u] at hconv
      have hreal : (supportOnSphere M u - ⟪m, u.1⟫) ^ p / φ u ≤
          (a ^ p / φ u + b ^ p / φ u) / 2 := by
        have h1 := div_le_div_of_nonneg_right hconv (φ.pos u).le
        linarith [show ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) / φ u =
            (a ^ p / φ u + b ^ p / φ u) / 2 by ring]
      have hle_enn := ENNReal.ofReal_le_ofReal hreal
      have hrw : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal (t ^ p / φ u) = (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal t) ^ p :=
        fun t ht => by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (φ.nonneg u)),
            ENNReal.ofReal_inv_of_pos (φ.pos u), ← ENNReal.ofReal_rpow_of_pos ht]
      rw [hrw _ hmc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg ha.le _) (φ.nonneg u))
          (div_nonneg (Real.rpow_nonneg hb_pos.le _) (φ.nonneg u)),
        hrw _ ha, hrw _ hb_pos, ENNReal.ofReal_ofNat] at hle_enn
      exact hle_enn
  -- Strict inequality at `u₀ = ‖q - e‖⁻¹ • (q - e)` and hence on an open neighborhood `U`.
  have hdiff_pos : 0 < ‖q - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u₀ : Sphere n := ⟨‖q - e‖⁻¹ • (q - e), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hdiff_pos), inv_mul_cancel₀ hdiff_pos.ne']⟩
  have hu₀_ne : supportOnSphere M u₀ - ⟪e, u₀.1⟫ ≠ supportOnSphere M u₀ - ⟪q, u₀.1⟫ := by
    intro heq
    have h1 : ⟪q - e, u₀.1⟫ = 0 := by rw [inner_sub_left]; linarith
    have h2 : ⟪q - e, u₀.1⟫ = ‖q - e‖ := by
      change ⟪q - e, ‖q - e‖⁻¹ • (q - e)⟫ = ‖q - e‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hdiff_pos.ne']
    linarith
  let U : Set (Sphere n) := {u : Sphere n | supportOnSphere M u - ⟪e, u.1⟫ ≠ supportOnSphere M u - ⟪q, u.1⟫}
  have hU_open : IsOpen U := isOpen_ne_fun
    ((continuous_supportOnSphere M).sub (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
    ((continuous_supportOnSphere M).sub (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
  have hU_pos : 0 < sphereMeasure n U := hU_open.measure_pos (sphereMeasure n) ⟨u₀, hu₀_ne⟩
  have hstrict_on_U : ∀ u ∈ U,
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p <
      ((ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
       (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) / 2 := by
    intro u hu
    have ha := supportOnSphere_sub_inner_pos he u
    have hb := supportOnSphere_sub_inner_nonneg hq u
    have hmc := supportOnSphere_sub_inner_pos hm_int u
    by_cases hb0 : supportOnSphere M u - ⟪q, u.1⟫ = 0
    · rw [hb0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hp,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
        add_top, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      have hfin : (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p < ⊤ := by
        rw [ENNReal.ofReal_rpow_of_pos hmc]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (φ.pos u)))
          ENNReal.ofReal_lt_top
      exact hfin
    · have hb_pos : 0 < supportOnSphere M u - ⟪q, u.1⟫ := lt_of_le_of_ne hb (Ne.symm hb0)
      set a := supportOnSphere M u - ⟪e, u.1⟫
      set b := supportOnSphere M u - ⟪q, u.1⟫
      have hconv : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p < (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p := by
        simpa only [smul_eq_mul] using hsc.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb_pos) hu
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [← hmid_val u] at hconv
      have hreal : (supportOnSphere M u - ⟪m, u.1⟫) ^ p / φ u <
          (a ^ p / φ u + b ^ p / φ u) / 2 := by
        have h1 := div_lt_div_of_pos_right hconv (φ.pos u)
        linarith [show ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) / φ u =
            (a ^ p / φ u + b ^ p / φ u) / 2 by ring]
      have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff (div_pos (add_pos
        (div_pos (Real.rpow_pos_of_pos ha _) (φ.pos u))
        (div_pos (Real.rpow_pos_of_pos hb_pos _) (φ.pos u))) (by norm_num))).mpr hreal
      have hrw : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal (t ^ p / φ u) = (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal t) ^ p :=
        fun t ht => by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (φ.nonneg u)),
            ENNReal.ofReal_inv_of_pos (φ.pos u), ← ENNReal.ofReal_rpow_of_pos ht]
      rw [hrw _ hmc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg ha.le _) (φ.nonneg u))
          (div_nonneg (Real.rpow_nonneg hb_pos.le _) (φ.nonneg u)),
        hrw _ ha, hrw _ hb_pos, ENNReal.ofReal_ofNat] at hlt_enn
      exact hlt_enn
  -- Integrate `hpt_le` with strict inequality on `U` (positive measure, finite LHS!).
  have hmeas_m : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p) :=
    (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hmeas_e : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p) :=
    (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hmeas_q : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) :=
    (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hlt_avg : negEnergy p φ M m < (negEnergy p φ M e + negEnergy p φ M q) / 2 := by
    have hrhs_eq : (negEnergy p φ M e + negEnergy p φ M q) / 2 =
        ∫⁻ u : Sphere n, ((ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
          (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) / 2
          ∂(sphereMeasure n) := by
      have hmeas_sum : Measurable (fun u : Sphere n =>
          (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
          (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) :=
        hmeas_e.add hmeas_q
      rw [negEnergy, negEnergy, ← lintegral_add_left hmeas_e,
        ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ hmeas_sum]
      refine lintegral_congr fun u => ENNReal.div_eq_inv_mul.symm
    rw [hrhs_eq]
    refine lintegral_lt_of_le_of_lt_on hmeas_m ((hmeas_e.add hmeas_q).div_const 2)
      (negEnergy_lt_top φ hm_int).ne hpt_le hU_pos hstrict_on_U
  have havg_le : (negEnergy p φ M e + negEnergy p φ M q) / 2 ≤ negEnergy p φ M e := by
    calc (negEnergy p φ M e + negEnergy p φ M q) / 2
        ≤ (negEnergy p φ M e + negEnergy p φ M e) / 2 := by gcongr
      _ = (negEnergy p φ M e * 2) / 2 := by rw [← two_mul, mul_comm]
      _ = negEnergy p φ M e := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  exact hlt_avg.trans_le havg_le

/-- For `-n ≤ p ≤ -(n - 1)` (`2 ≤ n`), `negEnergy p φ M x = ⊤` at every boundary point
`x ∈ M \ interior M`. -/
theorem negEnergy_eq_top_of_not_mem_interior {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_hi : p ≤ -(n : ℝ) + 1) (φ : PosContSphere n)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty)
    {x₀ : E n} (hx₀ : x₀ ∈ M) (hx₀_not : x₀ ∉ interior (M : Set (E n))) :
    negEnergy p φ M x₀ = ⊤ := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  obtain ⟨u₀, hu₀_le, _⟩ := exists_supportingNormal_of_not_mem_interior hMint hx₀_not
  obtain ⟨_, M_φ, hmφ_pos, hφ_bnds⟩ := φ.exists_bounds hn0
  have hMφ_pos : 0 < M_φ := hmφ_pos.trans_le ((hφ_bnds u₀).1.trans (hφ_bnds u₀).2)
  let N : ConvexBody (E n) := translate M (-x₀)
  have hN_u0 : supportOnSphere N u₀ = 0 := by
    change supportFn (translate M (-x₀)) u₀.1 = 0
    rw [supportFn_translate, inner_neg_left]
    refine le_antisymm ?_ ?_
    · have h1 : supportFn M u₀.1 ≤ ⟪x₀, u₀.1⟫ := by
        rw [supportFn_le_iff]
        intro y hy
        have := hu₀_le y hy; rw [inner_sub_left] at this; linarith
      linarith
    · linarith [inner_le_supportFn hx₀ u₀.1]
  let R : ℝ := N.circumradius + 1
  have hR_pos : 0 < R := by linarith [N.circumradius_nonneg]
  have hlip : ∀ u : Sphere n, supportOnSphere M u - ⟪x₀, u.1⟫ ≤ R * ‖u.1 - u₀.1‖ := by
    intro u
    rw [supportOnSphere_sub_inner_eq_translate M x₀ u]
    have h1 := N.abs_innerSupportFun_sub_le_circumradius_mul_norm u.1 u₀.1
    rw [← supportOnSphere_eq_innerSupportFun N u, ← supportOnSphere_eq_innerSupportFun N u₀] at h1
    rw [hN_u0, sub_zero, abs_of_nonneg (by
      rw [← supportOnSphere_sub_inner_eq_translate M x₀ u]
      exact supportOnSphere_sub_inner_nonneg hx₀ u)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) (norm_nonneg _))
  have hp_le_neg : p ≤ -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
  have hp_neg : p ≤ 0 := hp_le_neg.trans (neg_nonpos.mpr (Nat.cast_nonneg _))
  -- Lower bound integrand on `S = {u | ‖u - u₀‖ ≤ 1}` by `c * ‖u - u₀‖^{-(n-1)}`.
  let c : ℝ≥0∞ := (ENNReal.ofReal M_φ)⁻¹ * (ENNReal.ofReal R) ^ p
  have hc_pos : c ≠ 0 := by
    dsimp [c]
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    rw [ENNReal.ofReal_rpow_of_pos hR_pos]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR_pos p)).ne'
  have hS_top : ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
      (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) = ⊤ := by
    -- On the complement `‖u - u₀‖ > 1`, the integrand is bounded by `1`, so its integral is finite!
    have htot := lintegral_norm_sub_rpow_eq_top hn2 u₀
    have hS_meas : MeasurableSet {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1} :=
      (isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
    have hsplit : ∫⁻ u : Sphere n,
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) =
        (∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)) +
        (∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ,
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)) := by
      rw [← lintegral_add_compl _ hS_meas]
    have hcompl_lt : ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ,
        (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) < ⊤ := by
      calc ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ,
              (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)
          ≤ ∫⁻ _ in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ, (1 : ℝ≥0∞) ∂(sphereMeasure n) := by
            refine setLIntegral_mono' hS_meas.compl fun u hu => ?_
            have hgt : 1 < ‖u.1 - u₀.1‖ := lt_of_not_ge hu
            calc (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))
                ≤ (ENNReal.ofReal 1) ^ (-((n - 1 : ℕ) : ℝ)) :=
                  ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hgt.le)
                    (neg_nonpos.mpr (Nat.cast_nonneg _))
              _ = 1 := by simp
        _ = sphereMeasure n {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ := setLIntegral_one _
        _ < ⊤ := measure_lt_top _ _
    rw [hsplit] at htot
    rcases ENNReal.add_eq_top.mp htot with h | h
    · exact h
    · exact (hcompl_lt.ne h).elim
  have hpt_S : ∀ u ∈ {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
      c * (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ≤
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪x₀, u.1⟫)) ^ p := by
    intro u hu
    have hφ_le : (ENNReal.ofReal M_φ)⁻¹ ≤ (ENNReal.ofReal (φ u))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hφ_bnds u).2)
    have hpow1 : (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ≤
        (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ p :=
      ENNReal.rpow_le_rpow_of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hu) hp_le_neg
    have hpow2 : (ENNReal.ofReal R) ^ p * (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ p ≤
        (ENNReal.ofReal (supportOnSphere M u - ⟪x₀, u.1⟫)) ^ p := by
      rw [← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hR_pos.le]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal (hlip u)) hp_neg
    dsimp [c]
    calc (ENNReal.ofReal M_φ)⁻¹ * (ENNReal.ofReal R) ^ p *
            (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))
        = (ENNReal.ofReal M_φ)⁻¹ * ((ENNReal.ofReal R) ^ p *
            (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) := by ring
      _ ≤ (ENNReal.ofReal (φ u))⁻¹ * ((ENNReal.ofReal R) ^ p *
            (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ p) := by gcongr
      _ ≤ (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪x₀, u.1⟫)) ^ p := by
          gcongr
  have hS_meas : MeasurableSet {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1} :=
    (isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
  have hlow : ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
        c * (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) = ⊤ := by
    have hmS : Measurable (fun u : Sphere n =>
        (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) :=
      ((continuous_subtypeVal.sub continuous_const).norm.measurable.ennreal_ofReal).pow_const _
    rw [lintegral_const_mul _ hmS, hS_top]
    exact ENNReal.mul_top hc_pos
  exact top_unique (hlow ▸ (setLIntegral_mono' hS_meas hpt_S).trans (setLIntegral_le_lintegral _ _))

theorem exists_negEnergy_minimum {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_hi : p ≤ -(n : ℝ) + 1) (φ : PosContSphere n)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty) :
    ∃ e ∈ interior (M : Set (E n)),
      (∀ x ∈ M, negEnergy p φ M e ≤ negEnergy p φ M x) := by
  obtain ⟨q₀, hq₀⟩ := hMint
  let m : ℝ≥0∞ := ⨅ x : M, negEnergy p φ M x.1
  have hm_lt_top : m < ⊤ :=
    (iInf_le (fun x : M => negEnergy p φ M x.1) ⟨q₀, interior_subset hq₀⟩).trans_lt
      (negEnergy_lt_top φ hq₀)
  -- Pick a minimizing sequence `x_k ∈ M` with `negEnergy p φ M (x k) → m`.
  have : Nonempty M := ⟨⟨q₀, interior_subset hq₀⟩⟩
  have hseq : ∀ k : ℕ, ∃ x ∈ M, negEnergy p φ M x ≤ m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    have hlt : m < m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hm_lt_top.ne (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    obtain ⟨⟨x, hx⟩, hle⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨x, hx, hle.le⟩
  choose x hx_mem hx_le using hseq
  obtain ⟨e, he_mem, ψ, hψ_mono, he_lim⟩ := M.isCompact.tendsto_subseq hx_mem
  have htop : Tendsto (fun k : ℕ => m + ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 m) := by
    have hinv : Tendsto (fun k : ℕ => ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k : ℕ => ((ψ k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).comp
          hψ_mono.tendsto_atTop
      have hcongr : (fun k : ℕ => ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) =
          fun k : ℕ => ENNReal.ofReal (((ψ k + 1 : ℕ) : ℝ)⁻¹) := by
        funext k
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      rw [hcongr]
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have he_min_val : negEnergy p φ M e ≤ m := by
    calc negEnergy p φ M e
        ≤ liminf (fun k => negEnergy p φ M (x (ψ k))) atTop :=
          lsc_negEnergy φ tendsto_const_nhds he_lim
      _ ≤ liminf (fun k => m + ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => hx_le (ψ k))
      _ = m := htop.liminf_eq
  have he_min : ∀ y ∈ M, negEnergy p φ M e ≤ negEnergy p φ M y := fun y hy =>
    he_min_val.trans (iInf_le (fun z : M => negEnergy p φ M z.1) ⟨y, hy⟩)
  -- Since `negEnergy p φ M e ≤ m < ⊤`, `e` cannot lie on `∂M`!
  have he_int : e ∈ interior (M : Set (E n)) := by
    by_contra he_not
    have htop_e := negEnergy_eq_top_of_not_mem_interior hn2 hp_hi φ ⟨q₀, hq₀⟩ he_mem he_not
    rw [htop_e] at he_min_val
    exact (lt_irrefl ⊤) (hm_lt_top.trans_le' he_min_val)
  exact ⟨e,he_int,he_min⟩

theorem eq_of_negEnergy_le_min {n : ℕ} {p : ℝ} (hp : p < 0) (φ : PosContSphere n)
    {M : ConvexBody (E n)} {e q : E n}
    (he : e ∈ interior (M : Set (E n)))
    (he_min : ∀ y ∈ M, negEnergy p φ M e ≤ negEnergy p φ M y)
    (hq : q ∈ M) (hle : negEnergy p φ M q ≤ negEnergy p φ M e) :
    q = e := by
  by_contra hne
  have hmid := negEnergy_midpoint_lt hp φ he hq hne hle
  have hm_mem : (1 / 2 : ℝ) • (e + q) ∈ M := by
    rw [smul_add]; exact M.convex (interior_subset he) hq (by norm_num) (by norm_num) (by norm_num)
  exact hmid.not_ge (he_min _ hm_mem)

end
end CurvatureImageIterations
