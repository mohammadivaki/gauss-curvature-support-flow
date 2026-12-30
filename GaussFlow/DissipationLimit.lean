import GaussFlow.DissipationCompact

/-! # The whole family converges to the same ellipsoid

The mean square displacement tends to zero uniformly in the second
time. Taking limits in the fixed frame therefore identifies any two
Hausdorff limits. No rotation or dilation is needed in this comparison.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Parabolic
open UnifiedFlow
open GaussFlow.Critical (one index)

open CurvatureImageIterations (linearImage coe_linearImage continuous_linearImage)

namespace GaussFlow.Dissipation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {hn : 0 < n} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n} {t : ℝ}
    (P : Image.Family hn (index n) (one n) z C L)
    (T : Ambient n ≃ₗ[ℝ] Ambient n) (hT : LinearMap.det T.toLinearMap = 1)

variable {K J : ConvexBody (Ambient n)}

private theorem height_tendsto {s : ℕ → ℝ} (h : Tendsto (C ∘ s) atTop (𝓝 K)) :
    Tendsto (fun i => WeakRescale.sh (linearImage T.toLinearMap (C (s i)))) atTop
      (𝓝 (WeakRescale.sh (linearImage T.toLinearMap K))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [WeakRescale.metric]
  exact tendsto_iff_dist_tendsto_zero.mp (((continuous_linearImage T.toLinearMap).tendsto _).comp h)

private theorem separate
    (he : mean (fun u => (WeakRescale.sh (linearImage T.toLinearMap K) u -
      WeakRescale.sh (linearImage T.toLinearMap J) u)^2) = 0) : K = J := by
  let f := WeakRescale.sh (linearImage T.toLinearMap K)
  let g := WeakRescale.sh (linearImage T.toLinearMap J)
  have hc : Continuous (fun u => (f u - g u)^2) := (f.continuous.sub g.continuous).pow 2
  have heq : linearImage T.toLinearMap K = linearImage T.toLinearMap J := by
    refine ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr (fun u => ?_)
    change f u = g u
    by_contra hne
    have hi := integral_pos_of_integrable_nonneg_ne_zero (μ:=dω n) hc (integrable_cont _ hc)
      (fun _ => sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne'
    exact (div_pos hi (Critical.mass_pos_one n)).ne' he
  apply ConvexBody.ext
  apply T.injective.image_injective
  change T.toLinearMap '' (K : Set (Ambient n)) = T.toLinearMap '' (J : Set (Ambient n))
  rw [← coe_linearImage,← coe_linearImage,heq]

include P hT

theorem same_limit (hb : ∀ᶠ t : ℝ in atTop, ∀ u, height T C t u ∈ Icc (1/2) 2)
    (hg : ∃ M > (0:ℝ), ∀ᶠ t : ℝ in atTop, 1 - E C t ≤ M * deriv (E C) t)
    {s w : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hw : Tendsto w atTop atTop)
    (hK : Tendsto (C ∘ s) atTop (𝓝 K)) (hJ : Tendsto (C ∘ w) atTop (𝓝 J)) :
    K = J := by
  obtain ⟨M,hM,hgap⟩ := hg
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hb.and hgap)
  have he (i : ℕ) : ∃ j ≥ i, w i < s j :=
    ((eventually_ge_atTop i).and (hs.eventually (eventually_gt_atTop (w i)))).exists
  choose l hl hlt using he
  have ht : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  let D (i : ℕ) := mean (fun u => (height T C (s (l i)) u - height T C (w i) u)^2)
  have hD : Tendsto D atTop (𝓝 0) := by
    have hu : Tendsto (fun i => 4*(2:ℝ)^(n+3)*M*(1 - E C (w i))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,mul_zero] using
        (tendsto_const_nhds (x:=(1:ℝ)) |>.sub ((tendsto_one P).comp hw)).const_mul
          (4*(2:ℝ)^(n+3)*M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => div_nonneg
        (integral_nonneg (fun _ => sq_nonneg _)) (Critical.mass_pos_one n).le) ?_
    filter_upwards [hw.eventually (eventually_ge_atTop a),hw.eventually (eventually_gt_atTop 0)]
      with i hi hp
    exact displacement_uniform P T hT hp (hlt i) (fun t h => (ha t (hi.trans h.1)).1)
      hM (fun t h => (ha t (hi.trans h.1.le)).2)
  have hd := (height_tendsto T (s:=s ∘ l) (hK.comp ht)).sub (height_tendsto T hJ)
  have hm := (((integrate (dω n)).continuous.tendsto _).comp (hd.pow 2)).div_const
    ((dω n).real univ)
  exact separate T (tendsto_nhds_unique hm hD)

theorem convergence (hb : ∀ᶠ t : ℝ in atTop, ∀ u, height T C t u ∈ Icc (1/2) 2)
    (hg : ∃ M > (0:ℝ), ∀ᶠ t : ℝ in atTop, 1 - E C t ≤ M * deriv (E C) t) :
    ∃ B : Polar.Body n, IsEllipsoid B.K ∧ Tendsto C atTop (𝓝 B.K) := by
  obtain ⟨a,ha,b,hh⟩ := support_bounds P T hb
  obtain ⟨B,s,hB,hs,hK,_⟩ := fixed_subsequence P T hb
  refine ⟨B,hB,?_⟩
  apply tendsto_of_subseq_tendsto
  intro w hw
  have hw' : Tendsto (fun i => max 0 (w i)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) hw
  obtain ⟨J,l,ml,hJ⟩ := WeakCluster.select ha hh P.support (t:=fun i => max 0 (w i))
    (fun i => le_max_left 0 (w i))
  have he := same_limit P T hT hb hg hs (hw'.comp ml.tendsto_atTop) hK hJ
  rw [he]
  refine ⟨l,hJ.congr' ?_⟩
  filter_upwards [(hw.comp ml.tendsto_atTop).eventually (eventually_ge_atTop 0)] with i hi
  exact congrArg C (max_eq_right hi)

end GaussFlow.Dissipation
