import GaussFlow.PinchingIntervals
import GaussFlow.PinchingCompact

/-!
# Page 2157. The smooth subsequence from near equality in Blaschke–Santaló

We apply the argument of [27, §§3–5] in the polar-volume normalization.
The comparison intervals also cover the planar case of [29, §6].
The limit is identified by the volume product, as the Santaló point
of every transformed body is the origin.
-/
noncomputable section

open Set Metric Filter Topology ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
open CurvatureImageIterations (linearImage unitBall supportOnSphere_unitBall
  supportOnSphere_eq_innerSupportFun)
open RadiiFlow.Parabolic

namespace GaussFlow.Window

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D)
    {hn : 0 < n} {a r : ℝ → ℝ} {s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}
    (F : Image.Family hn (Critical.index n) (Critical.one n) z C L)
    (U : Unscale n (Critical.index n) (fun _ => 1) s z D a r)
    (H : ∀ t ∈ D, ∀ u, P.h t u = stretched a r (supp z) t u)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (he : Escapes P)


include F U H hf he in
theorem round_smooth_of_pinching :
    ∃ (s : ℕ → ℝ) (T : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧ (∀ i, LinearMap.det (T i).toLinearMap = 1) ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => normalized (Contract.support (linearImage (T i).toLinearMap (C (s i)))))
        (Contract.support (unitBall (n+1))) := by
  obtain ⟨w,T,hw,ht,hT,hb⟩ := pinched_intervals P F U H hf he
  let A (i : ℕ) := linearImage (T i).toLinearMap (C (w i))
  choose B hI _ _ using fun i => Critical.transport hn (T i) (hT i) (F.image _ (hw i).le)
  have hs (i : ℕ) : (A i).IsSmoothStrictlyConvex := by
    obtain ⟨D,hD,_⟩ := Dissipation.slice F (hw i).le
    unfold A
    rw [← hD]
    exact Transform.convex (T i) D
  have hv : Tendsto (Image.vol ∘ A) atTop (𝓝 (UnifiedFlow.ball n)) :=
    ((Critical.product_limit F).1.comp ht).congr'
      (Eventually.of_forall fun i => (Critical.volume_map (T i) (hT i) _).symm)
  obtain ⟨l,V,ml,hV,hlim⟩ := Critical.compact_pinched hn (A:=A) (B:=B) hI hs hv hb
  refine ⟨w ∘ l,fun i => (T (l i)).trans V,fun i => hw (l i),ht.comp ml.tendsto_atTop,
    fun i => (Critical.compose_frame _ _ (hT (l i)) hV).1,?_⟩
  apply Contract.smooth_congr hlim
  refine Eventually.of_forall fun i => ?_
  unfold A
  rw [(Critical.compose_frame _ _ (hT (l i)) hV).2]
  rfl

include F U H in
/-- The factor relating the two time parametrizations disappears under
volume normalization, also after a linear change of coordinates. -/
theorem physical_frame_normalized (T : Ambient n ≃ₗ[ℝ] Ambient n) (t : D) :
    normalized (Contract.support (linearImage T.toLinearMap (P.B t.val).K)) =
      normalized (Contract.support (linearImage T.toLinearMap (C (r t.val)))) := by
  obtain ⟨A,hA,_⟩ := Dissipation.slice F (U.maps t.prop)
  let B := Transform.body T A
  have he : Contract.support (linearImage T.toLinearMap (P.B t.val).K) =
      Contract.support (Contract.scaled B (U.pos (r t.val))).K := by
    ext u
    change (Transform.family T P).h t.val u =
      (Contract.scaled B (U.pos (r t.val))).K.innerSupportFun u.val
    rw [frame_value P F U H T t.prop,Contract.scaled_value,← hA]
    rfl
  rw [he,Contract.scaled_normalized,← hA]
  rfl

include F U H hf he in
/-- Page 2157 in the original time variable. The order on the maximal
interval D = [0,T) expresses convergence of the times to T from below.
The special linear maps preserve volume. -/
theorem page_2157 :
    ∃ (t : ℕ → D) (A : ℕ → Ambient n ≃ₗ[ℝ] Ambient n),
      Tendsto t atTop atTop ∧ (∀ i, LinearMap.det (A i).toLinearMap = 1) ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => normalized (Contract.support (linearImage (A i).toLinearMap (P.B (t i).val).K)))
        (Contract.support (unitBall (n+1))) := by
  obtain ⟨w,A,hw,ht,hA,hlim⟩ := round_smooth_of_pinching P F U H hf he
  have hm (i : ℕ) : ∃ t : D, r t.val = w i := by
    have hi : w i ∈ r '' D := by rw [U.range]; exact (hw i).le
    obtain ⟨t,ht,hr⟩ := hi
    exact ⟨⟨t,ht⟩,hr⟩
  choose t h using hm
  refine ⟨t,A,?_,hA,Contract.smooth_congr hlim (Eventually.of_forall fun i => ?_)⟩
  · apply Filter.tendsto_atTop.2
    intro q
    filter_upwards [ht.eventually (eventually_ge_atTop (r q.val))] with i hi
    exact (U.mono.le_iff_le q.prop (t i).prop).mp ((h i).symm ▸ hi : r q.val ≤ r (t i).val)
  rw [physical_frame_normalized P F U H, h]

end GaussFlow.Window
