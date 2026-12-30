import GaussFlow.Covariance

/-!
# The cone in Proposition 4.8

The first half of the cone from a fixed ball to x contains disjoint
balls of half the base radius, at equal intervals along the axis.
We use this lower bound for its volume.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow

namespace GaussFlow.Cone

open UnifiedFlow.Image (vol)
variable {n : ℕ} {a M : ℝ} {K : ConvexBody (Ambient n)} {x : Ambient n}

set_option maxHeartbeats 850000

theorem section_ball (ha : 0 < a) (hK : closedBall (0 : Ambient n) a ⊆ K) (hx : x ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    Metric.ball (t • x) (a/2) ⊆ (K : Set (Ambient n)) := by
  intro z hz
  have hb : (2:ℝ) • (z - t • x) ∈ K := by
    apply hK
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [mem_ball,dist_eq_norm] at hz
    linarith
  have hl : (2*t) • x ∈ K := by
    have hu := K.convex (hK (mem_closedBall_self ha.le)) hx
      (show 0 ≤ 1 - 2*t by linarith [ht.2]) (show 0 ≤ 2*t by linarith [ht.1]) (by ring)
    simpa only [smul_zero,zero_add,SetLike.mem_coe] using hu
  have hs := K.convex hb hl (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  convert hs using 1
  module

theorem volume_lower (ha : 0 < a) (hK : closedBall (0 : Ambient n) a ⊆ K) (hx : x ∈ K)
    {m : ℕ} (hm : 0 < m) (hl : 2 * m * a ≤ ‖x‖) :
    (m:ℝ) * volume.real (Metric.ball (0 : Ambient n) (a/2)) ≤ vol K := by
  let t (i : Fin m) : ℝ := i.val / (2 * (m:ℝ))
  let D (i : Fin m) := Metric.ball (t i • x) (a/2)
  have hc : 0 < (m:ℝ) := by positivity
  have hi (i : Fin m) : t i ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨by unfold t; positivity,(div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr ?_⟩
    have h : (i.val:ℝ) < m := by exact_mod_cast i.isLt
    linarith
  have hs : (⋃ i, D i) ⊆ (K : Set (Ambient n)) :=
    iUnion_subset fun i => section_ball ha hK hx (hi i)
  have hsep {i j : Fin m} (h : i < j) : Disjoint (D i) (D j) := by
    have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    apply Metric.ball_disjoint_ball
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    have hb : (2 * (m:ℝ))⁻¹ ≤ |t j - t i| := by
      refine le_trans ?_ (le_abs_self _)
      unfold t
      rw [← sub_div,← one_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      _ = (2 * (m:ℝ))⁻¹ * (2 * m * a) := by field_simp; ring
      _ ≤ _ := mul_le_mul hb hl (by positivity) (abs_nonneg _)
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact hsep h
    · exact (hsep h).symm
  have hv := measureReal_mono (μ:=volume) hs K.isCompact.measure_ne_top
  rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne)] at hv
  simpa only [vol,D,Measure.addHaar_real_ball_center volume,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hv

theorem volume_large (n : ℕ) (ha : 0 < a) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ConvexBody (Ambient n), closedBall (0 : Ambient n) a ⊆ K →
      ∀ x ∈ K, R ≤ ‖x‖ → M < vol K := by
  let v := volume.real (Metric.ball (0 : Ambient n) (a/2))
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne'
    measure_ball_lt_top.ne
  obtain ⟨m,hm⟩ := exists_nat_gt (max (M/v) 0)
  have hp : (0:ℝ) < m := (le_max_right _ _).trans_lt hm
  have hm' : M < (m:ℝ) * v := (div_lt_iff₀ hv).mp ((le_max_left _ _).trans_lt hm)
  exact ⟨2 * m * a,by positivity,fun K hK x hx h =>
    hm'.trans_le (volume_lower ha hK hx (by exact_mod_cast hp : 0 < m) h)⟩

theorem upper (n : ℕ) (ha : 0 < a) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ConvexBody (Ambient n),
      (∀ u : Sphere n, a ≤ K.innerSupportFun u.val) → vol K ≤ M →
      ∀ u : Sphere n, K.innerSupportFun u.val ≤ R := by
  obtain ⟨R,hR,h⟩ := volume_large n ha M
  refine ⟨R,hR,fun K hK hv => ?_⟩
  have hb := (CurvatureImageIterations.closedBall_subset_iff_le_supportOnSphere
    (K:=K) ha.le).mpr hK
  apply (CurvatureImageIterations.subset_closedBall_iff_supportOnSphere_le
    (K:=K) hR.le).mp
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact le_of_not_ge (fun hx' => (h K hb x hx hx').not_ge hv)

end GaussFlow.Cone
