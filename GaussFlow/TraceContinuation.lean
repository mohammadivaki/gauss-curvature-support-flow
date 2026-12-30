import GaussFlow.TracePhysical
import UnifiedFlow.FiniteDensity
import RadiiFlow.UniformBounds

/-! # Lemmas 4.1, 4.2 and 4.5 in the auxiliary normalization -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow
namespace GaussFlow.Critical
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 200000

open FiniteClock

variable {n : ℕ} {a b T : ℝ} {z : ℝ → Spherical.Space n}

theorem finite_radii (hn : 0 < n) (hT : 0 < T)
    (F : ∀ s ∈ Ioo 0 T, Slab n (index n) (fun _ => 1) s z) (ha : 0 < a)
    (hh : ∀ t ∈ Ico 0 T, ∀ u, supp z t u ∈ Icc a b) :
    UniformBounds (Ico 0 T) z := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hp : ∀ u : Sphere n, 0 < (fun _ : Ambient n => (1:ℝ)) u.val := one_pos n
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hr := hh 0 h₀ (Classical.arbitrary _)
  have hb := ha.trans_le (hr.1.trans hr.2)
  rcases Nat.eq_or_lt_of_le hn with h|h
  · subst n
    obtain ⟨A,M,hA,hσ⟩ := finite_density hn hφ hp hT F ha hh
    refine ⟨min a A,max b M,lt_min ha hA,
      fun t ht u => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hh t ht u),?_⟩
    intro t ht u r hr i
    obtain ⟨R,hR,he⟩ := ((Trajectory.finite F).eqn _ ht).1 u
    obtain ⟨δ,hδ⟩ := hr.permutation hR
    rw [hδ i,Subsingleton.elim (δ i) 0]
    have he' : R 0 = dens 1 z t u := by simpa [sigma,pk_top] using he
    rw [he']
    exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (hσ t ht u)
  obtain ⟨R,D,A,r,U⟩ := expander hn hφ hp hT F ha hb hh
  have hR : 0 < R := (U.pos U.window.start).trans_le (U.bound _ (U.maps U.window.start)).2
  obtain ⟨c,d,hc,hd⟩ := density_bounds hn hφ hp U.window U.bounded (U.expands F)
    (U.state_cont F) (fun _ => U.state_diff hφ F) (fun _ => U.smooth hφ F)
    ha (mul_pos hR hb) (fun _ => U.size ha hh)
  have hd' := hc.trans_le ((hd _ U.window.start (Classical.arbitrary _)).1.trans
    (hd _ U.window.start (Classical.arbitrary _)).2)
  obtain ⟨l,L,hl,hL,hk⟩ := Trace.physical h ha (mul_pos hR hb) hc hd' U.window (U.expands F)
    (fun _ => U.smooth hφ F) (fun _ => U.size ha hh) hd
  refine bounds_of_inverse ha hl (mul_pos hR hL) hh ?_
  intro s hs u ρ hρ i
  obtain ⟨t,ht,rfl⟩ : s ∈ r '' D := by rwa [U.range]
  have h' := hk t ht u
  rw [FiniteClock.support] at h'
  have hu := h' _ (hρ.scale (U.pos ht)) i
  have he : (ρ i)⁻¹ = A (r t) * (A (r t) * ρ i)⁻¹ := by
    rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (U.pos ht).ne',one_mul]
  rw [he]
  exact ⟨hu.1.trans (le_mul_of_one_le_left (hl.trans_le hu.1).le (U.bound _ hs).1),
    mul_le_mul (U.bound _ hs).2 hu.2 (hl.trans_le hu.1).le hR.le⟩

end GaussFlow.Critical
