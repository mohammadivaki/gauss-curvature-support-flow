import GaussFlow.Logarithmic
import GaussFlow.EntropyPoint

/-! # The failure of the printed logarithmic inequality on expanding disks -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow


open CurvatureImageIterations (unitBall supportOnSphere_smul_body supportOnSphere_unitBall
  hasOriginInInterior_unitBall hasOriginInInterior_smul vol_smul_of_nonneg)
namespace GaussFlow.Logarithmic

def weight : Profile 1 := fun _ => 1/2
def diskBody (r : ℝ) : ConvexBody (Ambient 1) := r • unitBall 2

theorem disk_support {r : ℝ} (hr : 0 < r) :
    Bounds.profile (diskBody r) = fun _ => r := by
  ext u
  change CurvatureImageIterations.supportOnSphere (r • unitBall 2) u = r
  rw [supportOnSphere_smul_body _ hr.le,supportOnSphere_unitBall,mul_one]

theorem disk_entropy {r : ℝ} (hr : 0 < r) :
    GaussFlow.Entropy.A 0 weight (diskBody r) =
      printed 1 weight (fun _ => r) (r^2 * UnifiedFlow.ball 1) := by
  have hi : (interior (diskBody r : Set (Ambient 1))).Nonempty :=
    ⟨0,hasOriginInInterior_smul hr (hasOriginInInterior_unitBall _)⟩
  have he := GaussFlow.Entropy.point_even 0 hi (show Continuous weight from continuous_const)
    (fun u => show (0:ℝ) < 1 / 2 by norm_num) (fun _ => rfl)
    (fun u => by rw [disk_support hr])
  have hv : Image.vol (diskBody r) = r^2 * UnifiedFlow.ball 1 :=
    vol_smul_of_nonneg hr.le (unitBall 2)
  rw [GaussFlow.Entropy.A,ite_eq_left rfl,GaussFlow.Entropy.shifted,he,GaussFlow.Entropy.gap_zero,
    disk_support hr,hv]
  rfl

theorem lemma_5_3_counterexample :
    ∃ K : ℝ → ConvexBody (Ambient 1), ∃ S : ℝ → Profile 1,
      ExpandsOn 1 0 weight (Icc 0 (1/2)) (fun t => Bounds.profile (K t)) S ∧
      (∀ t ∈ Icc (0:ℝ) (1/2), ∀ u, Bounds.profile (K t) (-u) = Bounds.profile (K t) u) ∧
      StrictAntiOn (fun t => GaussFlow.Entropy.A 0 weight (K t)) (Icc 0 (1/2)) := by
  obtain ⟨r,_,hf,hd⟩ := counterexample
  have hp (s) (hs : s ∈ Icc (0:ℝ) (1/2)) : 0 < r s := by
    obtain ⟨u⟩ := directions_nonempty 1
    exact ((hf _ hs).2 u).1
  refine ⟨fun s => diskBody (r s),fun t _ => r t ^ 1,?_,?_,?_⟩
  · intro t ht
    dsimp only
    rw [disk_support (hp t ht)]
    refine ⟨(hf _ ht).1,fun u => ⟨hp t ht,?_⟩⟩
    exact ((hf _ ht).2 u).2.congr_of_mem (fun s hs => congrFun (disk_support (hp s hs)) u) ht
  · intro t ht u
    rw [disk_support (hp t ht)]
  · intro t ht u hu htu
    dsimp only
    rw [disk_entropy (hp t ht),disk_entropy (hp u hu)]
    exact hd ht hu htu

end GaussFlow.Logarithmic
