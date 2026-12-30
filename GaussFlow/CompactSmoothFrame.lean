import GaussFlow.CompactSmooth
import GaussFlow.Dissipation

/-!
# Smooth convergence in the original coordinates

Under a fixed invertible map the homogeneous support function
changes by composition with the transpose. We estimate the
derivatives after composing with the inverse transpose and
apply compactness in the original coordinates.
-/

noncomputable section

open Set Metric Filter Topology ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar UnifiedFlow
open CurvatureImageIterations (linearImage unitBall)
open GaussFlow.Transform (transpose)

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {ι : Type*} {l : Filter ι} {K : ι → Polar.Body n} {B : Polar.Body n}
    {hn : 0 < n} {z : ℝ → Spherical.Space n} {C L : ℝ → ConvexBody (Ambient n)}

theorem original_derivative (T : Ambient n ≃ₗ[ℝ] Ambient n) (A : Polar.Body n)
    {j : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (linearImage T.toLinearMap A.K).innerSupportFun u.val‖ ≤ M)
    (u : Sphere n) :
    ‖iteratedFDeriv ℝ j A.K.innerSupportFun u.val‖ ≤
      ‖transpose T.symm‖ * (M * (‖transpose T‖ * ‖transpose T.symm‖)^j) := by
  let X := transpose T.symm u.val
  let G := ‖X‖⁻¹ • transpose T.symm
  have hn : 0 < ‖X‖ := norm_pos_iff.mpr (Transform.nonzero T.symm (sphere_ne u.prop))
  have hu : G u.val ∈ sphere (0 : Ambient n) 1 := by
    change ‖X‖⁻¹ • X ∈ sphere (0 : Ambient n) 1
    simp [norm_smul,hn.ne']
  have he : A.K.innerSupportFun = ‖X‖ • ((Transform.image T A).innerSupportFun ∘ G) := by
    rw [Transform.support]
    funext y
    change A.K.innerSupportFun y =
      ‖X‖ * A.K.innerSupportFun (transpose T (‖X‖⁻¹ • transpose T.symm y))
    rw [map_smul,show transpose T (transpose T.symm y) = y from Affine.adjoint_inverse T y,
      innerSupportFun_smul_of_nonneg _ _ (inv_nonneg.mpr hn.le),mul_inv_cancel_left₀ hn.ne']
  have ho : IsOpen ({0}ᶜ : Set (Ambient n)) := isClosed_singleton.isOpen_compl
  have ho' := ho.preimage G.continuous
  have hm : G u.val ∈ ({0}ᶜ : Set (Ambient n)) := sphere_ne hu
  have hs := Transform.smooth T A
  have hc := G.iteratedFDerivWithin_comp_right hs ho.uniqueDiffOn ho'.uniqueDiffOn hm
    (show (j : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen j ho' hm,iteratedFDerivWithin_of_isOpen j ho hm] at hc
  have hd := (hs.contDiffAt (ho.mem_nhds hm)).comp_continuousLinearMap G
  have hx : ‖X‖ ≤ ‖transpose T.symm‖ := by simpa [X] using (transpose T.symm).le_opNorm u.val
  have hg : ‖G‖ ≤ ‖transpose T‖ * ‖transpose T.symm‖ := by
    unfold G
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    refine mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hn).mpr ?_) (norm_nonneg _)
    have h₀ := (transpose T).le_opNorm X
    rw [show transpose T X = u.val from Affine.adjoint_inverse T u.val] at h₀
    rw [show ‖u.val‖ = 1 by simp] at h₀
    exact h₀
  rw [he,iteratedFDeriv_const_smul_apply (hd.of_le (by simp)),hc,norm_smul,
    Real.norm_eq_abs,abs_of_pos hn]
  refine mul_le_mul hx ?_ (norm_nonneg _) (norm_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    mul_le_mul (h ⟨_,hu⟩) (pow_le_pow_left₀ (norm_nonneg G) hg j) (by positivity) hM

theorem smooth_congr {f g : ι → C(Sphere n,ℝ)} {q : C(Sphere n,ℝ)}
    (h : SmoothLimit l f q) (he : ∀ᶠ i in l, f i = g i) : SmoothLimit l g q := by
  constructor
  · intro j
    refine (h.1 j).congr ?_
    filter_upwards [he] with i hi
    rw [hi]
    exact Set.eqOn_refl _ _
  · intro j
    refine (h.2 j).congr ?_
    filter_upwards [he] with i hi
    rw [hi]
    exact Set.eqOn_refl _ _

theorem smooth_original (P : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (T : Ambient n ≃ₗ[ℝ] Ambient n)
    (hb : ∀ j : ℕ, ∃ M ≥ 0, ∀ᶠ t : ℝ in atTop, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (linearImage T.toLinearMap (C t)).innerSupportFun u.val‖ ≤ M)
    (h : Tendsto C atTop (𝓝 B.K)) :
    SmoothLimit atTop (fun t : ℝ => normalized (support (C t))) (normalized (support B.K)) := by
  choose A hA using fun t : ℝ => Dissipation.slice P (le_max_left 0 t)
  have he : ∀ᶠ t : ℝ in atTop, (A t).K = C t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hA t).1.trans (congrArg C (max_eq_right ht))
  have h' : Tendsto (fun t => (A t).K) atTop (𝓝 B.K) := h.congr' (he.mono fun _ hi => hi.symm)
  have hh (j : ℕ) : ∃ M ≥ 0, ∀ᶠ t : ℝ in atTop, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (A t).K.innerSupportFun u.val‖ ≤ M := by
    obtain ⟨M,hM,hM'⟩ := hb j
    refine ⟨‖transpose T.symm‖ * (M * (‖transpose T‖ * ‖transpose T.symm‖)^j),
      by positivity,?_⟩
    filter_upwards [he,hM'] with t ht h₀
    rw [← ht] at h₀
    exact original_derivative T (A t) hM h₀
  refine smooth_congr (normalized_smooth_of_estimates h' hh) ?_
  filter_upwards [he] with t ht
  rw [ht]

theorem ball_smooth (n : ℕ) : (unitBall (n+1)).IsSmoothStrictlyConvex := by
  constructor
  · have hs : (unitBall (n+1)).innerSupportFun = fun x => ‖x‖ := by
      funext x
      rw [← CurvatureImageIterations.supportFn_eq_innerSupportFun,
        CurvatureImageIterations.supportFn_unitBall]
    rw [hs]
    intro x hx
    exact (contDiffAt_id.norm ℝ (show x ≠ 0 from hx)).contDiffWithinAt
  · have he : unitBall (n+1) = ConvexBody.closedUnitBall (Ambient n) := by
      apply SetLike.ext'
      rw [CurvatureImageIterations.coe_unitBall,ConvexBody.coe_closedUnitBall]
    rw [he]
    exact ConvexBody.isC2Plus_closedUnitBall (n+1)

theorem normalized_unitBall (n : ℕ) :
    normalized (support (unitBall (n+1))) = support (unitBall (n+1)) := by
  have hv : V (support (unitBall (n+1))) = UnifiedFlow.ball n := by
    change V (WeakRescale.sh _) = _
    rw [WeakRescale.volume_eq]
    rfl
  rw [normalized,dilation,hv,div_self (ball_pos _).ne',Real.one_rpow,one_smul]

theorem smooth_ball [l.IsCountablyGenerated] (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (h : Tendsto (fun i => (K i).K) l (𝓝 (R • unitBall (n+1))))
    (hb : ∀ j : ℕ, ∃ M ≥ 0, ∀ᶠ i in l, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (K i).K.innerSupportFun u.val‖ ≤ M) :
    SmoothLimit l (fun i => normalized (support (K i).K)) (support (unitBall (n+1))) := by
  let A : Polar.Body n :=
    ⟨unitBall (n+1),hn,CurvatureImageIterations.hasOriginInInterior_unitBall _,ball_smooth n⟩
  have H := normalized_smooth_of_estimates (L := scaled A hR) h hb
  rw [scaled_normalized] at H
  exact (normalized_unitBall n) ▸ H

theorem smooth_ball_rescaled [l.IsCountablyGenerated] (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (h : Tendsto (fun i => (K i).K) l (𝓝 (R • unitBall (n+1))))
    (hb : ∀ j : ℕ, ∃ M ≥ 0, ∀ᶠ i in l, ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (K i).K.innerSupportFun u.val‖ ≤ M)
    {A : ι → ConvexBody (Ambient n)}
    (he : ∀ᶠ i in l, ∃ a : ℝ, 0 < a ∧ ∀ u : Sphere n,
      (K i).h u = a * (A i).innerSupportFun u.val) :
    SmoothLimit l (fun i => normalized (support (A i))) (support (unitBall (n+1))) := by
  refine smooth_congr (smooth_ball hn hR h hb) ?_
  filter_upwards [he] with i hi
  obtain ⟨a,ha,hs⟩ := hi
  have H : support (scaled (K i) (inv_pos.mpr ha)).K = support (A i) := by
    ext u
    change (scaled (K i) (inv_pos.mpr ha)).K.innerSupportFun u.val = (A i).innerSupportFun u.val
    rw [scaled_value]
    exact (congrArg (a⁻¹ * ·) (hs u)).trans (inv_mul_cancel_left₀ ha.ne' _)
  rw [← H,scaled_normalized]

end GaussFlow.Contract
