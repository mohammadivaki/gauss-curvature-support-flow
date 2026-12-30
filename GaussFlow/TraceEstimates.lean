import GaussFlow.TraceContinuous
import GaussFlow.TraceConstants
import GaussFlow.TraceComparison

/-! # The bound for the sum of the polar principal radii in Lemma 4.5 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace GaussFlow.Trace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open UnifiedFlow GuanMa GuanMa.Parallel Pinching Continuation
variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t T : ℝ} (u : Directions n) 

variable {a b d M : ℝ}

def C (n : ℕ) (a b M : ℝ) := growth n b⁻¹ (floorS n b a M)⁻¹
def K (n : ℕ) (a b d : ℝ) := decayRate n a⁻¹ (floorS n a b d)⁻¹

theorem C_pos (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) : 0 < C n a b M :=
  growth_pos _ (inv_pos.mpr hb) (inv_pos.mpr (floor_pos n hb ha hM))

theorem K_pos (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) : 0 < K n a b d :=
  rate_pos hn (inv_pos.mpr ha) (inv_pos.mpr (floor_pos n ha hb hd))

variable (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 0 < M)
  (hD : Motion.Window D)
  (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
  (hT : T ∈ D)
  (hh : ∀ t ∈ Icc 0 T, ∀ v, P.h t v ∈ Icc a b)
  (hs : ∀ t ∈ Icc 0 T, ∀ v, P.S t v ∈ Icc d M)
include hn ha hb hd hM hD hf hT hh hs

theorem maximum :
    Differential (F P) (C n a b M) (K n a b d) (expn n) T := by
  intro t ht v hm
  have ht' := Ioc_subset_Icc_self ht
  have hi := Polar.interior_time hD (hD.slab hT ht') ht.1
  obtain ⟨V,hV,hv⟩ := differential P v hf hi hm
  obtain ⟨hu,hw⟩ := polar (P.B t) ha hb hd hM (hh t ht') (hs t ht') v
  exact ⟨V,hV,fun _ => hv.trans (numerical hn (inv_pos.mpr hb) (inv_pos.mpr ha)
    (inv_pos.mpr (floor_pos n hb ha hM)) (inv_pos.mpr (floor_pos n ha hb hd))
    hu hw (strict _ v) (prod _ v))⟩

theorem smoothing (ht : 0 < T) :
    F P T u ≤ cutoff (C n a b M) (K n a b d) (expn n) +
      weight (K n a b d) (expn n) * T^(-(↑(n-1):ℝ)) := by
  have he := estimate (C_pos n ha hb hM) (K_pos hn ha hb hd) (expn_pos hn)
    (continuous P hD hT) (fun _ _ v => positive _ v (by omega))
    (maximum P hn ha hb hd hM hD hf hT hh hs) ht u
  simpa only [expn,inv_inv] using he

theorem uniform_bound {Z : ℝ} (hz : ∀ v, F P 0 v ≤ Z) :
    F P T u ≤ max Z (cutoff (C n a b M) (K n a b d) (expn n)) :=
  uniform (C_pos n ha hb hM) (K_pos hn ha hb hd) (expn_pos hn)
    (continuous P hD hT) (fun _ _ v => positive _ v (by omega))
    (maximum P hn ha hb hd hM hD hf hT hh hs) hz (hD.nonneg _ hT) u

end GaussFlow.Trace
