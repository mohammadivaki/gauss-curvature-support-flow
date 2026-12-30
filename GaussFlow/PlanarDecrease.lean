module

public import GaussFlow.PlanarTranslated
public import GaussFlow.PlanarEnvelope
public import UnifiedFlow.Volume
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume

/-! # Strict decrease at positive times in the example for Lemma 5.3 -/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy (mixed moment moment_pos flow_of_expanding sphere_variation)
open UnifiedFlow UnifiedFlow.Bounds UnifiedFlow.Center
open UnifiedFlow.Image (vol)
open GaussFlow.Entropy (A IsPoint point point_spec interior_of_gap gap_zero shifted)

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

theorem regular {T : ℝ} (hT : 0 < T) {H S : ℝ → Profile 1} {K : ℝ → ConvexBody (Ambient 1)}
    (hs : Local.SmoothOn T H) (F : ExpandsOn 1 3 weight (Icc 0 T) H S)
    (hK : ∀ t ∈ Ico 0 T, profile (K t) = H t) :
    ContinuousOn (fun t => A 3 weight (K t)) (Ico 0 T) ∧
    DifferentiableOn ℝ (fun t => A 3 weight (K t)) (interior (Ico 0 T)) := by
  let _ : Nonempty (Sphere 1) := directions_nonempty 1
  have E : ExpandsOn 1 3 weight (Ico 0 T) H S := by
    intro t ht
    have h := F t (Ico_subset_Icc_self ht)
    exact ⟨h.1,fun u => ⟨(h.2 u).1,(h.2 u).2.mono Ico_subset_Icc_self⟩⟩
  have G := flow_of_expanding one_pos le_rfl continuous_const (fun _ => one_pos) (hs.path hT) E
  let P (t : ℝ) := point 3 weight (K t)
  have he (t) (ht : t ∈ Ico 0 T) : IsPoint 3 weight (K t) (P t) := by
    have h₀ : (0 : Ambient 1) ∈ interior (K t : Set (Ambient 1)) :=
      interior_of_gap (by rw [gap_zero,hK t ht]; exact G.posh t ht)
    exact point_spec one_pos ⟨0,h₀⟩ continuous_const (fun _ => one_pos) (Or.inl ⟨rfl,by norm_num⟩)
  have hP (t) (ht : t ∈ Ico 0 T) : ∀ u, 0 < translated (H t) (P t) u := by
    rw [← hK t ht]
    exact (he t ht).pos
  have hC (t) (ht : t ∈ Ico 0 T) : Centered 3 weight (translated (H t) (P t)) := by
    rw [← hK t ht]
    exact (he t ht).2
  obtain ⟨h₁,h₂⟩ := cubic_regular G hP hC
  have hm (t) (ht : t ∈ Ico 0 T) :
      moment (dω 1) weight 3 (shifted 3 weight (K t)) = cubic (H t) (P t) := by
    rw [← hK t ht,moment,cubic]
    refine integral_congr_ae (ae_of_all _ (fun u => ?_))
    change gap (K t) (P t) u ^ (3:ℝ) / 1 = |gap (K t) (P t) u| ^ 3
    rw [abs_of_pos ((he t ht).pos u),div_one]
    norm_num
  have hp (t) (ht : t ∈ Ico 0 T) : 0 < cubic (H t) (P t) := by
    rw [← hm t ht]
    exact moment_pos _ continuous_const (fun _ => one_pos) (gap_cont (K t) (P t)) (he t ht).pos _
  let M (t) := mixed (dω 1) (H t) (S t)
  have hc : ContinuousOn M (Ico 0 T) := G.cont_mixed
  have hd : DifferentiableOn ℝ M (interior (Ico 0 T)) := fun t ht =>
    (sphere_variation one_pos le_rfl (hs.path hT) G (fun t h => (E t h).1)
      t ht).differentiableAt.differentiableWithinAt
  have ha (t) (ht : t ∈ Ico 0 T) :
      A 3 weight (K t) = M t / 2 * cubic (H t) (P t) ^ (-2/3:ℝ) := by
    have hv : V (H t) = vol (K t) := by
      rw [← hK t ht]
      change volume.real (Convex.wulffShape (fun u : Sphere 1 => (K t).innerSupportFun u.val)) = _
      rw [Convex.wulffShape_innerSupportFun_eq]
      rfl
    obtain ⟨z,_,_,hz⟩ := hs.path hT
    have hv' : (↑(1:ℕ)+1 : ℝ) * V (H t) = M t :=
      integral_volume ⟨z t,hz t ht⟩ (G.posh t ht) (E t ht).1
    rw [A,ite_eq_right (by norm_num : (3:ℝ) ≠ 0),hm t ht,← hv',hv]
    norm_num
  exact ⟨((hc.div_const 2).mul (h₁.rpow_const (p:=-2/3)
      (fun t ht => Or.inl (hp t ht).ne'))).congr ha,
    ((hd.div_const 2).mul (h₂.rpow_const (p:=-2/3)
      (fun t ht => Or.inl (hp t (interior_subset ht)).ne'))).congr
        (fun t ht => ha t (interior_subset ht))⟩

end GaussFlow.Planar.Disk

namespace GaussFlow

open Planar.Disk

/-- On the solution starting at the translated disk, the derivative of
A₃ is strictly negative at arbitrarily small positive times. -/
theorem lemma_5_3_negative_derivative :
    ∃ T : ℝ, 0 < T ∧ ∃ (H S : ℝ → Profile 1) (K : ℝ → ConvexBody (Ambient 1)),
      H 0 = (fun u => 1 + ⟪offset,u.val⟫) ∧ point 3 weight (K 0) ≠ 0 ∧
      Local.SmoothOn T H ∧ ExpandsOn 1 3 (fun _ => 1) (Icc 0 T) H S ∧
      (∀ t ∈ Ico 0 T, profile (K t) = H t) ∧
      ∀ τ > 0, ∃ t ∈ Ioo 0 (min τ T), ∃ d < (0:ℝ),
        HasDerivAt (fun s => A 3 weight (K s)) d t := by
  obtain ⟨T,hT,H,S,K,hi,hK,hs,F,hp,h⟩ := lemma_5_3_off_center
  refine ⟨T,hT,H,S,K,hi,hK,hs,F,hp,?_⟩
  obtain ⟨hc,hd⟩ := Planar.Disk.regular hT hs F hp
  intro τ hτ
  obtain ⟨t,ht,he⟩ := h τ hτ
  let f (s : ℝ) := A 3 weight (K s)
  have hi : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right (ht.2.trans_le (min_le_right _ _))
  by_contra! h
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.mono hi) (hd.mono (interior_mono hi))
    intro s h'
    have h₀ := h'
    rw [interior_Icc] at h₀
    have hd' := (hd.differentiableAt (isOpen_interior.mem_nhds (interior_mono hi h'))).hasDerivAt
    exact le_of_not_gt (fun hl => h s ⟨h₀.1,h₀.2.trans ht.2⟩ (deriv f s) hl hd')
  exact he.not_ge (hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le)

end GaussFlow
