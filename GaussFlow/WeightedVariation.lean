module

public import GaussFlow.WeightedInitial

/-! # Variation with the initial center kept fixed -/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy UnifiedFlow UnifiedFlow.Bounds
open UnifiedFlow.Image (vol)
open GaussFlow.Entropy GaussFlow.Entropy.Trajectory

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {T t : ℝ} {K : ℝ → ConvexBody (Ambient 1)} {S : ℝ → Profile 1}

variable (G : Trajectory (-1) phi (Ico 0 T) K S) (hK : K 0 = offset +ᵥ unit)

def velocity (K : ℝ → ConvexBody (Ambient 1)) (S : ℝ → Profile 1) :=
  rate phi (-1) (supports K) S (fun _ => 0)

def changeTest (K : ℝ → ConvexBody (Ambient 1)) (S : ℝ → Profile 1) (t : ℝ) :=
  ∫ u, -(a u * velocity K S t u) / (distH K t u)^2 ∂dω 1

def upper (K : ℝ → ConvexBody (Ambient 1)) (t : ℝ) := vol (K t) * (test K t)^2

def changeUpper (K : ℝ → ConvexBody (Ambient 1)) (S : ℝ → Profile 1) (t : ℝ) :=
  U (-1) phi K S t * (test K t)^2 + vol (K t) * (2 * test K t * changeTest K S t)

include G in
theorem dist_cont : ContinuousOn (distH K).uncurry (Ico 0 T ×ˢ univ) :=
  G.flow.conth.sub ((continuous_const.inner (continuous_subtypeVal.comp
    (continuous_snd : Continuous (Prod.snd : ℝ × Sphere 1 → Sphere 1)))).continuousOn)

include G hK

theorem dist_pos (ht : t ∈ Ico 0 T) (u : Sphere 1) : 0 < distH K t u := by
  have hm : MonotoneOn (fun s => distH K s u) (Ico 0 T) := by
    have hc : ContinuousOn (fun s => distH K s u) (Ico 0 T) :=
      (dist_cont G).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs => ⟨hs,mem_univ _⟩)
    have hd (s : ℝ) (hs : s ∈ interior (Ico 0 T)) :
        HasDerivAt (fun t => distH K t u) (velocity K S s u) s :=
      (G.flow.equation s hs u).sub_const ⟪offset,u.val⟫
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) hc
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s hs).deriv,velocity,RadiiFlow.Entropy.rate,mul_zero,sub_zero,RadiiFlow.Entropy.speed]
    have h₁ := G.flow.posh s (interior_subset hs) u
    have h₂ := (G.expands s (interior_subset hs)).1.pos le_rfl u
    exact (mul_pos (mul_pos (phi_pos u) (Real.rpow_pos_of_pos h₁ _)) h₂).le
  apply lt_of_lt_of_le _ (hm G.start ht ht.1)
  change 0 < distH K 0 u
  rw [dist_zero hK]
  exact one_pos

theorem test_cont : ContinuousOn (fun z : ℝ × Sphere 1 => a z.2 / distH K z.1 z.2)
    (Ico 0 T ×ˢ univ) :=
  (a_cont.comp continuous_snd).continuousOn.div (dist_cont G) (fun _ hz => (dist_pos G hK hz.1 _).ne')

theorem ct_cont : ContinuousOn (fun z : ℝ × Sphere 1 =>
    -(a z.2 * velocity K S z.1 z.2) / (distH K z.1 z.2)^2) (Ico 0 T ×ˢ univ) :=
  ((a_cont.comp continuous_snd).continuousOn.mul G.flow.cont_rate).neg.div
    ((dist_cont G).pow 2) (fun _ hz => pow_ne_zero _ (dist_pos G hK hz.1 _).ne')

theorem test_deriv (ht : t ∈ interior (Ico 0 T)) :
    HasDerivAt (test K) (changeTest K S t) t := by
  refine diff_int (F:=fun s u => a u / distH K s u)
    (G:=fun s u => -(a u * velocity K S s u) / (distH K s u)^2)
    (test_cont G hK) ((ct_cont G hK).mono (Set.prod_mono interior_subset Subset.rfl)) ?_ ht
  intro s hs u
  have hd : HasDerivAt (fun t => distH K t u) (velocity K S s u) s :=
    (G.flow.equation s hs u).sub_const ⟪offset,u.val⟫
  simpa only [zero_mul,zero_sub] using! (hasDerivAt_const s (a u)).div hd
    (dist_pos G hK (interior_subset hs) u).ne'

theorem upper_deriv (ht : t ∈ interior (Ico 0 T)) :
    HasDerivAt (upper K) (changeUpper K S t) t := by
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using!
    (G.volume_deriv ht).mul ((test_deriv G hK ht).pow 2)

theorem upper_cont : ContinuousOn (upper K) (Ico 0 T) :=
  (UnifiedFlow.Image.continuous_vol.comp_continuousOn G.continuous).mul
    ((cont_int (F:=fun s u => a u / distH K s u) (test_cont G hK)).pow 2)

theorem change_cont : ContinuousOn (changeUpper K S) (Ico 0 T) := by
  have hc : ContinuousOn (test K) (Ico 0 T) :=
    cont_int (F:=fun s u => a u / distH K s u) (test_cont G hK)
  have he : ContinuousOn (changeTest K S) (Ico 0 T) :=
    cont_int (F:=fun s u => -(a u * velocity K S s u) / (distH K s u)^2) (ct_cont G hK)
  have hu : ContinuousOn (U (-1) phi K S) (Ico 0 T) := by
    refine (cont_int (μ:=dω 1) (F:=fun s u => velocity K S s u * S s u)
      (G.flow.cont_rate.mul G.flow.contσ)).congr ?_
    intro s hs
    simpa only [zero_mul,sub_zero] using! (G.flow.integral_rate (μ:=dω 1) hs).symm
  exact (hu.mul (hc.pow 2)).add ((UnifiedFlow.Image.continuous_vol.comp_continuousOn
    G.continuous).mul ((continuousOn_const.mul hc).mul he))

end GaussFlow.Planar.Disk
