module

public import GaussFlow.PlanarBody
public import GaussFlow.EntropyPoint

/-!
# Lemma 5.3 and the initial entropy point

The first assertion for the unweighted functional requires a centering
condition. For p = 3 a disk of radius one centered at (1/2, 0) starts at
the maximum of the translation-invariant functional. By (1.2) the two
coordinate widths have distinct derivatives at zero. Thus the functional
is strictly smaller at arbitrarily small positive times.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy (moment mass)
open UnifiedFlow UnifiedFlow.Bounds UnifiedFlow.Center
open UnifiedFlow.Image (vol mix mix_self mix_translate)
open GaussFlow.Entropy (A IsPoint point point_eq shifted point_spec interior_of_gap gap_zero)

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

private theorem translate_volume (K : ConvexBody (Ambient 1)) (v : Ambient 1) :
    vol (v +ᵥ K) = vol K := by
  rw [← mix_self,← mix_self K,mix_translate]

theorem initial_point : point 3 weight (offset +ᵥ unit) = offset := by
  have he : gap (offset +ᵥ unit) offset = weight := by
    rw [gap_eq,neg_vadd_vadd,unit_profile]
  refine point_eq (by norm_num) continuous_const (fun _ => one_pos) ⟨?_,?_⟩
  · exact interior_of_gap (by rw [he]; exact fun _ => one_pos)
  rw [he]
  exact centered_of_even _ (fun _ => rfl) (fun _ => rfl)

private theorem round {K : ConvexBody (Ambient 1)} (hp : ∀ u, 0 < profile K u)
    (h : A 3 weight (offset +ᵥ unit) ≤ A 3 weight K) (u v : Sphere 1) :
    width (profile K) u = width (profile K) v := by
  have h₀ : (0 : Ambient 1) ∈ interior (K : Set (Ambient 1)) :=
    interior_of_gap (by rw [gap_zero]; exact hp)
  have he : IsPoint 3 weight K (point 3 weight K) :=
    point_spec one_pos ⟨0,h₀⟩ continuous_const (fun _ => one_pos) (Or.inl ⟨rfl,by norm_num⟩)
  let x := point 3 weight K
  have hx : ∀ w, 0 < profile ((-x) +ᵥ K) w := by
    rw [← gap_eq]
    exact he.pos
  have hE : shifted 3 weight (offset +ᵥ unit) = weight := by
    rw [shifted,initial_point,gap_eq,neg_vadd_vadd,unit_profile]
  have hF : shifted 3 weight K = profile ((-x) +ᵥ K) := gap_eq K x
  rw [A,A,ite_eq_right (by norm_num : (3:ℝ) ≠ 0),
    ite_eq_right (by norm_num : (3:ℝ) ≠ 0),hE,hF,weight_moment,translate_volume,
    show -(((1:ℕ):ℝ)+1) = -2 by norm_num] at h
  obtain ⟨a,ha,hr⟩ := maximum hx (by rw [translate_volume]; exact h)
  rw [← gap_eq] at hr
  have hw (w : Sphere 1) : a * width (profile K) w = 2 := by
    have h₁ := hr w
    have h₂ := hr (-w)
    rw [gap] at h₁
    rw [gap,coe_neg_sphere,inner_neg_right] at h₂
    unfold width
    linarith
  exact mul_left_cancel₀ ha.ne' ((hw u).trans (hw v).symm)

end GaussFlow.Planar.Disk

namespace GaussFlow

open Planar.Disk

/-- Without eₚ(K₀) = 0, the first inequality of Lemma 5.3 fails for p = 3. -/
theorem lemma_5_3_off_center :
    ∃ T : ℝ, 0 < T ∧ ∃ (H S : ℝ → Profile 1) (K : ℝ → ConvexBody (Ambient 1)),
      H 0 = (fun u => 1 + ⟪offset,u.val⟫) ∧ point 3 weight (K 0) ≠ 0 ∧
      Local.SmoothOn T H ∧ ExpandsOn 1 3 (fun _ => 1) (Icc 0 T) H S ∧
      (∀ t ∈ Ico 0 T, profile (K t) = H t) ∧
      ∀ τ > 0, ∃ t ∈ Ioo 0 (min τ T), A 3 weight (K t) < A 3 weight (K 0) := by
  obtain ⟨T,hT,H,S,K,hi,hK,hs,F,hp⟩ := solution
  refine ⟨T,hT,H,S,K,hi,?_,hs,F,hp,?_⟩
  · rw [hK,initial_point]
    exact norm_ne_zero_iff.mp (by rw [offset,norm_smul,norm_eq_of_mem_sphere]; norm_num)
  intro τ hτ
  obtain ⟨t,ht,he⟩ := variation hT hi F hτ
  refine ⟨t,ht,lt_of_not_ge ?_⟩
  intro h
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le,ht.2.trans_le (min_le_right _ _)⟩
  rw [hK] at h
  rw [← hp t ht'] at he
  refine he (Planar.Disk.round ?_ h _ _)
  rw [hp t ht']
  exact fun u => ((F t ⟨ht'.1,ht'.2.le⟩).2 u).1

end GaussFlow
