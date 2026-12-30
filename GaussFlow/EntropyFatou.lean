module
public import GaussFlow.EntropyLimit

/-!
# Fatou's lemma in the proof of Theorem 7.1

We subtract the supporting line of the integrand at the limiting
entropy point. The remainder is nonnegative, including for the
logarithm. A second supporting line at the midpoint gives a strictly
positive lower bound wherever the two candidate support gaps differ.
This interprets the boundary case without assigning a finite value
to a singular integrand.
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


private theorem fatou_zero {F G : ℕ → Profile n} {g : Profile n}
    (hc : ∀ i, Continuous (F i)) (hp : ∀ i u, 0 ≤ F i u)
    (ht : Tendsto (fun i => ∫ u, F i u ∂dω n) atTop (𝓝 0))
    (hg : Continuous g) (hG : ∀ u, Tendsto (fun i => G i u) atTop (𝓝 (g u)))
    (hle : ∀ i u, G i u ≤ F i u) (u : Sphere n) : g u ≤ 0 := by
  let f := fun i u => ENNReal.ofReal (F i u)
  have he (i : ℕ) : (∫⁻ u, f i u ∂dω n) = ENNReal.ofReal (∫ u, F i u ∂dω n) :=
    (ofReal_integral_eq_lintegral_ofReal (int_of_cont (hc i)) (Eventually.of_forall (hp i))).symm
  have ht' : Tendsto (fun i => ∫⁻ u, f i u ∂dω n) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hl (v) : ENNReal.ofReal (g v) ≤ liminf (fun i => f i v) atTop := by
    rw [← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hG v)).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall (fun i => ENNReal.ofReal_le_ofReal (hle i v)))
  have hz : (∫⁻ v, ENNReal.ofReal (g v) ∂dω n) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine (lintegral_mono hl).trans ?_
    exact (lintegral_liminf_le (f := f) fun i => (hc i).measurable.ennreal_ofReal).trans_eq
      ht'.liminf_eq
  have hae := (lintegral_eq_zero_iff hg.measurable.ennreal_ofReal).mp hz
  have hh : (fun v => ENNReal.ofReal (g v)) = (fun _ => 0) :=
    (dω n).eq_of_ae_eq hae (ENNReal.continuous_ofReal.comp hg) continuous_const
  exact ENNReal.ofReal_eq_zero.mp (congrFun hh u)

private def line (p a b : ℝ) := primitive p a + (a-b)*weight p a

private theorem line_strict (hp : p ≠ 1) (ha : 0 < a) (hb : 0 ≤ b) (hne : a ≠ b) :
    line p a b < line p ((a+b)/2) b := by
  have hm : 0 < (a+b)/2 := by positivity
  have h₁ := strict_tangent hp ha (Or.inl hm) (by intro h; apply hne; linarith)
  have h₂ := tangent hp hm (Or.inl ha)
  unfold line
  linarith only [h₁,h₂]

private theorem line_cont (p : ℝ) (hx : x ∈ interior (K : Set (Ambient n)))
    (y : Ambient n) (J : ConvexBody (Ambient n)) :
    Continuous (fun u => line p (Center.gap K x u) (Center.gap J y u)) :=
  ((primitive_cont p).comp_continuous (gap_cont K x) (gap_pos hx)).add
    (((gap_cont K x).sub (gap_cont J y)).mul
      ((weight_continuous p).comp_continuous (gap_cont K x) (gap_pos hx)))

variable {D : ℕ → ConvexBody (Ambient n)} {Y : ℕ → Ambient n}

private theorem line_integral_limit (hx : IsPoint p φ K x)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hD : Tendsto D atTop (𝓝 K)) (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => ∫ u, line p (Center.gap K x u) (Center.gap (D i) (Y i) u) / φ u ∂dω n) atTop
      (𝓝 (functional p φ K x)) := by
  let F := fun z : ConvexBody (Ambient n) × Ambient n => fun u =>
    line p (Center.gap K x u) (Center.gap z.1 z.2 u) / φ u
  have hc : Continuous (Function.uncurry F) :=
    ((((primitive_cont p).comp_continuous (gap_cont K x) hx.pos).comp continuous_snd).add
      ((((gap_cont K x).comp continuous_snd).sub (gap_continuous n)).mul
        (((weight_continuous p).comp_continuous (gap_cont K x) hx.pos).comp continuous_snd))).div
      (hφ.comp continuous_snd) (fun _ => (hφ₀ _).ne')
  have ht := continuous_parametric_integral_of_continuous (μ := dω n) hc isCompact_univ
  simp only [setIntegral_univ] at ht
  have hh : (∫ u, F (K,y) u ∂dω n) = functional p φ K x := by
    change (∫ u, plane p K x y u / φ u ∂dω n) = _
    rw [plane_integral p hφ hφ₀ hx.1,hx.2,mul_zero,add_zero]
  rw [← hh]
  exact ht.continuousAt.tendsto.comp (hD.prodMk_nhds hY)

theorem cluster_fatou (hp : p ≠ 1) (hx : IsPoint p φ K x)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hD : Tendsto D atTop (𝓝 K)) (hY : Tendsto Y atTop (𝓝 y))
    (hc : ∀ i, IsPoint p φ (D i) (Y i)) : x = y := by
  have hy : y ∈ K := member_limit hD hY (fun i => interior_subset (hc i).1)
  let z : Ambient n := (1/2 : ℝ) • (x+y)
  have hz' (u) : Center.gap K z u = (Center.gap K x u + Center.gap K y u)/2 := by
    simp only [Center.gap,z,real_inner_smul_left,inner_add_left]
    ring
  have hy' (u) : 0 ≤ Center.gap K y u := sub_nonneg.mpr ((profile_support K).inner_le hy u)
  have hz : z ∈ interior (K : Set (Ambient n)) := interior_of_gap (fun u => by
    rw [hz']
    exact half_pos (add_pos_of_pos_of_nonneg (hx.pos u) (hy' u)))
  let f (i : ℕ) (u : Sphere n) := Center.gap (D i) (Y i) u
  let F (i : ℕ) (u : Sphere n) := primitive p (f i u) / φ u -
    line p (Center.gap K x u) (f i u) / φ u
  let G (i : ℕ) (u : Sphere n) := line p (Center.gap K z u) (f i u) / φ u -
    line p (Center.gap K x u) (f i u) / φ u
  let g (u : Sphere n) := line p (Center.gap K z u) (Center.gap K y u) / φ u -
    line p (Center.gap K x u) (Center.gap K y u) / φ u
  have hh (i : ℕ) : Continuous (fun u => primitive p (f i u) / φ u) :=
    ((primitive_cont p).comp_continuous (gap_cont (D i) (Y i)) (hc i).pos).div
      hφ (fun u => (hφ₀ u).ne')
  have hl (i : ℕ) : Continuous (fun u => line p (Center.gap K x u) (f i u) / φ u) :=
    (line_cont p hx.1 (Y i) (D i)).div hφ (fun u => (hφ₀ u).ne')
  have hF (i : ℕ) : Continuous (F i) := (hh i).sub (hl i)
  have hpF (i : ℕ) (u) : 0 ≤ F i u :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right
      (tangent hp (hx.pos u) (Or.inl ((hc i).pos u))) (hφ₀ u).le)
  have hGF (i : ℕ) (u) : G i u ≤ F i u :=
    sub_le_sub (div_le_div_of_nonneg_right
      (tangent hp (gap_pos hz u) (Or.inl ((hc i).pos u))) (hφ₀ u).le) le_rfl
  have htF : Tendsto (fun i => ∫ u, F i u ∂dω n) atTop (𝓝 0) := by
    have hu := (integral_tendsto hD tendsto_const_nhds hx.1 hφ hφ₀ (primitive_cont p)).sub
      (line_integral_limit hx hφ hφ₀ hD hY)
    change Tendsto _ _ (𝓝 (functional p φ K x - functional p φ K x)) at hu
    rw [sub_self] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall (fun i => integral_nonneg (hpF i))) ?_
    filter_upwards [eventually_interior hD tendsto_const_nhds hx.1] with i hi
    unfold F
    rw [integral_sub (int_of_cont (hh i)) (int_of_cont (hl i))]
    exact sub_le_sub ((hc i).min hp hφ hφ₀ (mem_domain p hi)) le_rfl
  have hg : Continuous g := ((line_cont p hz y K).div hφ (fun u => (hφ₀ u).ne')).sub
    ((line_cont p hx.1 y K).div hφ (fun u => (hφ₀ u).ne'))
  have hG (u : Sphere n) : Tendsto (fun i => G i u) atTop (𝓝 (g u)) := by
    have hu := gap_tendsto hD hY u
    have hline (a : ℝ) : Tendsto (fun i => line p a (f i u) / φ u) atTop
        (𝓝 (line p a (Center.gap K y u) / φ u)) :=
      (tendsto_const_nhds.add ((tendsto_const_nhds.sub hu).mul_const _)).div_const _
    exact (hline (Center.gap K z u)).sub (hline (Center.gap K x u))
  by_contra hne
  obtain ⟨v,hv⟩ := exists_gap_ne K hne
  have h := fatou_zero hF hpF htF hg hG hGF v
  unfold g at h
  rw [hz'] at h
  exact (sub_pos.mpr (div_lt_div_of_pos_right (line_strict hp (hx.pos v) (hy' v) hv)
    (hφ₀ v))).not_ge h

end GaussFlow.Entropy
