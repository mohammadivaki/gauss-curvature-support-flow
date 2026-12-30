module

public import GaussFlow.WeightedSpeed
public import GaussFlow.MonotoneVolume

/-! # The weighted flow starting at a translated disk -/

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

theorem phi_pos (u : Sphere 1) : 0 < phi u := inv_pos.mpr (a_pos u)

def smoothWeight (v : Ambient 1) := (1 + (3/2:ℝ)*⟪offset,v⟫^2)⁻¹

theorem phi_smooth : Newton.Smooth smoothWeight := by
  intro v
  have hh : ContDiffAt ℝ ∞ (fun x : Ambient 1 => ⟪offset,x⟫) v.val :=
    (innerSL ℝ offset).contDiff.contDiffAt
  exact (contDiffAt_const.add (contDiffAt_const.mul (hh.pow 2))).inv (by
    change 1 + (3/2:ℝ)*⟪offset,v.val⟫^2 ≠ 0
    positivity)

theorem weighted_solution :
    ∃ T : ℝ, 0 < T ∧ ∃ (K : ℝ → ConvexBody (Ambient 1)) (S : ℝ → Profile 1),
      K 0 = offset +ᵥ unit ∧ Trajectory (-1) phi (Ico 0 T) K S := by
  obtain ⟨T,hT,H,S,hi,hs,F,_⟩ :=
    Local.short_time (n := 1) (k := 1) (φ := smoothWeight) one_pos le_rfl (-1)
      phi_smooth phi_pos smooth positive strict
  have hsub : Ico (0:ℝ) T ⊆ Icc 0 T := Ico_subset_Icc_self
  obtain ⟨K,hK,G⟩ := Trajectory.of_local one_pos phi_cont phi_pos hT hs
    (p:= -1) (S:=S) (fun t ht =>
      ⟨(F t (hsub ht)).1,fun u => ⟨((F t (hsub ht)).2 u).1,((F t (hsub ht)).2 u).2.mono hsub⟩⟩)
  exact ⟨T,hT,K,S,ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr
    (fun u => congrFun ((hK G.start).trans (hi.trans translated_profile.symm)) u),G⟩

def distH (K : ℝ → ConvexBody (Ambient 1)) (t : ℝ) :=
  Center.gap (K t) offset

def test (K : ℝ → ConvexBody (Ambient 1)) (t : ℝ) :=
  ∫ u, a u / distH K t u ∂dω 1

theorem test_eq (K : ℝ → ConvexBody (Ambient 1)) (t : ℝ) :
    test K t = Center.energy (K t) (-1) phi offset := by
  simp only [Center.energy,moment,Real.rpow_neg_one,phi,div_inv_eq_mul,test,distH]
  simp only [div_eq_mul_inv,mul_comm]

theorem dist_zero (hK : K 0 = offset +ᵥ unit) : distH K 0 = weight := by
  rw [distH,hK,Center.gap_eq,neg_vadd_vadd,unit_profile]

theorem weighted_point (hK : K 0 = offset +ᵥ unit) : point (-1) phi (K 0) = offset := by
  apply point_eq (by norm_num) phi_cont phi_pos
  have he : Center.gap (K 0) offset = weight := dist_zero hK
  refine ⟨interior_of_gap (by rw [he]; exact fun _ => one_pos),?_⟩
  rw [he]
  refine centered_of_even _ ?_ (fun _ => rfl)
  intro u
  change (1 + (3/2:ℝ)*⟪offset,-u.val⟫^2)⁻¹ = _
  rw [inner_neg_right,neg_sq]
  rfl

end GaussFlow.Planar.Disk
