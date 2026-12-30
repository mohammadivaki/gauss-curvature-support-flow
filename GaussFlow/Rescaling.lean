import GaussFlow.ContractScale
import GaussFlow.TransformFlow
import UnifiedFlow.Balls

/-! # The rescaled flow based at a time t in §8.2 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

def after (D : Set ℝ) (t d : ℝ) : Set ℝ := {s | 0 ≤ s ∧ t + d*s ∈ D}

theorem domain {d : ℝ} (hd : 0 < d) (hD : Lifetime D) (ht : t ∈ D) :
    Lifetime (after D t d) := by
  have ht' := (hD.slab ht).1
  rcases hD with rfl|⟨T,_,rfl⟩
  · left
    ext s
    exact ⟨fun h => h.1,fun h => ⟨h,add_nonneg ht' (mul_nonneg hd.le h)⟩⟩
  right
  refine ⟨(T-t)/d,div_pos (sub_pos.mpr ht.2) hd,?_⟩
  ext s
  change (0 ≤ s ∧ (0 ≤ t + d*s ∧ t + d*s < T)) ↔ 0 ≤ s ∧ s < (T-t)/d
  rw [lt_div_iff₀ hd]
  exact ⟨fun h => ⟨h.1,by linarith [h.2.2]⟩,fun h =>
    ⟨h.1,add_nonneg ht' (mul_nonneg hd.le h.1),by linarith [h.2]⟩⟩

def dilate (t d : ℝ) (hc : 0 < c) : Polar.Family n (after D t d) where
  B := fun s => Contract.scaled (P.B (t+d*s)) hc
  F := fun s x => c * P.F (t+d*s) x
  agrees := by
    intro s hs
    funext x
    rw [Contract.scaled_value, P.agrees _ hs.2]
  smooth := by
    intro s hs v
    have hi : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient n => (t+d*z.1,z.2)) (s,v.val) :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).prodMk contDiffAt_snd
    have hg : ContDiffAt ℝ ∞ P.F.uncurry (t+d*s,v.val) := P.smooth _ hs.2 v
    have hu := hg.comp (f := fun z : ℝ × Ambient n => (t+d*z.1,z.2)) (s,v.val) hi
    exact (contDiffAt_const (c := c)).mul hu

variable (hc : 0 < c) {d : ℝ}
theorem dilate_h (s : ℝ) (u : Directions n) :
    (dilate P t d hc).h s u = c * P.h (t+d*s) u :=
  Contract.scaled_value _ hc _

theorem dilate_S (s : ℝ) (u : Directions n) :
    (dilate P t d hc).S s u = c^n * P.S (t+d*s) u := by
  have he : (dilate P t d hc).h s = fun v => c * P.h (t+d*s) v := funext (dilate_h P hc s)
  have hh : HasDensity n ((dilate P t d hc).h s) (fun v => c^n * P.S (t+d*s) v) := by
    rw [he]
    exact (P.B _).density.scale hc
  exact congrFun (((dilate P t d hc).B s).density.unique hh) u

def exponent (n : ℕ) : ℝ := Critical.index n - n - 1

theorem negative : exponent n < 0 := by
  unfold exponent Critical.index
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem expand (t : ℝ)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S) :
    let Q := dilate P t (c^(-exponent n)) hc
    ExpandsOn n (Critical.index n) (Critical.one n) (after D t (c^(-exponent n))) Q.h Q.S := by
  dsimp only
  let d := c^(-exponent n)
  let Q := dilate P t d hc
  intro s hs
  refine ⟨(Q.B s).density,fun v => ⟨(Q.B s).h_pos v,?_⟩⟩
  have hg : HasDerivAt (fun y : ℝ => t+d*y) d s := by
    simpa using (((hasDerivAt_id' s).const_mul d).const_add t)
  have hm : MapsTo (fun y => t+d*y) (after D t d) D := fun _ h => h.2
  have h := ((((hf _ hs.2).2 v).2.comp s hg.hasDerivWithinAt hm).const_mul c)
  change HasDerivWithinAt (fun w => Q.h w v) (RadiiFlow.speed (Critical.index n) (Critical.one n v) (Q.h s v) (Q.S s v)) (after D t d) s
  simp only [Q,dilate_h,dilate_S]
  refine h.congr_deriv ?_
  have hp := (P.B (t+d*s)).h_pos v
  change 0 < P.h (t+d*s) v at hp
  rw [RadiiFlow.speed_eq _ _ _ hp,RadiiFlow.speed_eq _ _ _ (mul_pos hc hp),rate_scale hc hp]
  rw [show 1+(n:ℝ)-Critical.index n = -exponent n by unfold exponent;ring]
  change c * (_ * d) = d * _ * _
  ring

end GaussFlow.Window
