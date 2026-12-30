import GaussFlow.Rescaling

/-! # Comparison with the expanding balls on a fixed time interval -/
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar
namespace GaussFlow.Window
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {D : Set ℝ} (P : Polar.Family n D) {t b c : ℝ} 

theorem continuous :
    ContinuousOn P.h.uncurry (D ×ˢ univ) ∧ ContinuousOn P.S.uncurry (D ×ˢ univ) := by
  have g : Motion.Geometry D P.F := by
    refine ⟨P.smooth,?_,?_⟩
    · intro t ht u
      rw [P.agrees _ ht]
      exact (P.B t).h_pos u
    intro t ht u
    rw [P.agrees _ ht]
    obtain ⟨r,h,_⟩ := (P.B t).density u
    exact ⟨r,h⟩
  obtain ⟨ch,cs⟩ := g.continuous n
  constructor
  · apply ch.congr
    rintro ⟨s,u⟩ ⟨hs,_⟩
    exact (congrFun (P.agrees s hs) u.val).symm
  apply cs.congr
  rintro ⟨s,u⟩ ⟨hs,_⟩
  have h := g.hasDensity hs n
  have e : (fun v : Directions n => P.F s v.val) = (P.B s).h := by
    rw [P.agrees _ hs]
    rfl
  rw [e] at h
  exact congrFun ((P.B s).density.unique h) u

def Escapes : Prop := ∀ M : ℝ, ∃ t ∈ D, ∃ u, M < P.h t u

variable {x y : ℝ}

theorem period (q : ℝ) (hq : q < 0) (h : 0 < x^q + b*q*1) {s : ℝ} (hs : s ≤ b) :
    0 < x^q + s*q*1 := by linarith [mul_le_mul_of_nonpos_right hs hq.le]

theorem rising {q : ℝ} (hq : q < 0) (hx : 0 < x)
    (h : 0 < x^q + b*q*1) :
    StrictMonoOn (radius q x 1) (Icc 0 b) := by
  have hd := fun t (ht : t ∈ Icc 0 b) => radius_deriv hx (period q hq h ht.2)
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 b) (radius_cont hx (fun _ ht => period q hq h ht.2))
  intro t ht
  have hs := interior_subset ht
  rw [(hd t hs).deriv,one_mul]
  exact Real.rpow_pos_of_pos (radius_pos hx (period q hq h hs.2)) _

theorem between (hD : Lifetime D) (he : Escapes P)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hi : ∀ u, P.h 0 u ∈ Icc x y)
    (hu : 0 < y^(exponent n) + b*exponent n*1) :
    Icc 0 b ⊆ D ∧ ∀ t ∈ Icc 0 b, ∀ u, P.h t u ∈
      Icc (radius (exponent n) x 1 t) (radius (exponent n) y 1 t) := by
  have hxy : x ≤ y := by
    obtain ⟨u⟩ := directions_nonempty n
    exact (hi u).1.trans (hi u).2
  obtain ⟨ch,cs⟩ := continuous P
  have hor (s : ℝ) (hs : s ∈ D) (ht : s ≤ b) : ∀ u, P.h s u ≤ radius (exponent n) y 1 s :=
    outer_ball (fun _ => le_rfl) (fun _ => zero_lt_one) continuous_const hy hf ch cs
      (fun u => (hi u).2) hD hs (fun _ hr => period _ negative hu (hr.2.trans ht)) rfl
  have hend : b ∈ D := by
    by_contra hb'
    obtain ⟨s,hs,u,h⟩ := he (radius (exponent n) y 1 b)
    obtain ⟨hp,hs'⟩ := hD.slab hs
    have hsb := le_of_not_ge (fun h => hb' (hs' ⟨hb.le,h⟩))
    exact h.not_ge ((hor _ hs hsb u).trans ((rising negative hy hu).monotoneOn
      ⟨hp,hsb⟩ ⟨hb.le,le_rfl⟩ hsb))
  have hs := (hD.slab hend).2
  refine ⟨hs,fun t ht u => ⟨?_,hor t (hs ht) ht.2 u⟩⟩
  have hx' : 0 < x^exponent n + b*exponent n*1 := hu.trans_le (add_le_add_left
    (Real.rpow_le_rpow_of_nonpos hx hxy negative.le) _)
  exact inner_ball (fun _ => le_rfl) zero_lt_one hx hf ch (fun v => (hi v).1)
    hD (hs ht) (fun _ hr => period _ negative hx' (hr.2.trans ht.2)) rfl u

end GaussFlow.Window
