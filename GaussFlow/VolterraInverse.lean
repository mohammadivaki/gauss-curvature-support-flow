import GaussFlow.Volterra
import TauCeti.Analysis.Normed.Operator.Banach

/-! # The initial value map has invertible derivative -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace GaussFlow.Shooting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open scoped NNReal

def solve (g : Y) (a : ℝ) (v w : Y) := v + J (g * H (a,w))

theorem fixed (g : Y) (a : ℝ) (v : Y) :
    ∃! w : Y, solve g a v w = w := by
  let k := 2*‖g‖ + 1
  have hk : 0 < k := by unfold k; positivity
  have hg : 2*‖g‖ ≤ k*k := by unfold k; nlinarith [norm_nonneg g]
  let F : Y → Y := fun w => weight (-k) * solve g a v (weight k * w)
  have hc : ContractingWith (1/2:ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hh : H (a,weight k*x) - H (a,weight k*y) = J (weight k * (x-y)) := by
      ext t
      simp only [sub_apply,H_apply,mul_sub,map_sub]
      ring
    simp only [dist_eq_norm, F,solve,← mul_sub,add_sub_add_left_eq_sub,← map_sub,hh]
    simpa using weighted hk g (x-y) hg
  let z := ContractingWith.fixedPoint F hc
  have hz : F z = z := hc.fixedPoint_isFixedPt
  have he (f : Y) : weight k * (weight (-k) * f) = f := by simpa using cancel (-k) f
  refine ⟨weight k * z,?_,?_⟩
  · have hh := congrArg (weight k * ·) hz
    unfold F at hh
    rwa [he] at hh
  intro w hw
  have h : F (weight (-k)*w) = weight (-k)*w := by unfold F;rw [he,hw]
  rw [← show weight (-k)*w = z from hc.fixedPoint_unique h,he]

theorem invertible (g : Y) (L : X →L[ℝ] X)
    (h : ∀ x, L x = (x.1,x.2 - J (g * H x))) : L.IsInvertible := by
  rw [ContinuousLinearMap.isInvertible_iff_bijective]
  have h₁ (x : X) (v : Y) : (L x).2 = v ↔ solve g x.1 v x.2 = x.2 := by
    rw [h,solve]
    exact sub_eq_iff_eq_add'.trans (by simp [eq_comm,add_comm])
  constructor
  · intro x y he
    have hxy : x.1 = y.1 := by simpa [h] using congrArg Prod.fst he
    apply Prod.ext hxy
    apply (fixed g x.1 (L y).2).unique ((h₁ x _).mp (congrArg Prod.snd he))
    rw [hxy]
    exact (h₁ y _).mp rfl
  · rintro ⟨a,v⟩
    obtain ⟨w,hw,_⟩ := fixed g a v
    exact ⟨(a,w), Prod.ext (by rw [h]) ((h₁ (a,w) v).mpr hw)⟩

end GaussFlow.Shooting
