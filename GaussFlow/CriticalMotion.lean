import GaussFlow.CriticalStart
import UnifiedFlow.Maximal

/-! # The initial hypersurface in Theorem 1.1 and the endpoint in Theorem A1 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic
open UnifiedFlow
namespace GaussFlow.Critical
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 200000


variable {n : ℕ} {hn : 0 < n} {Z : Surface n} {D : Set ℝ}
    {s : Ambient n → ℝ} {a r : ℝ → ℝ} {z : ℝ → Spherical.Space n}
    {C L : ℝ → ConvexBody (Ambient n)}

theorem outer_unbounded (P : Image.Family hn (index n) (one n) z C L)
    (F : Started hn (index n) (fun _ => 1) z)
    (U : Unscale n (index n) (fun _ => 1) s z D a r) :
    ∀ M : ℝ, ∃ t ∈ D, ∃ u, M < stretched a r (supp z) t u := by
  obtain ⟨x,hx,h⟩ := radius n (show (0:ℝ) < 1 from zero_lt_one)
  let y := min x 1
  have hy : 0 < y := lt_min hx zero_lt_one
  have hb (t) (ht : 0 ≤ t) : ∃ u, y ≤ supp z t u := by
    by_cases hh : ∀ u, supp z t u ≤ 1
    · have hC : (C t : Set (Ambient n)) ⊆ closedBall 0 1 := by
        apply (CurvatureImageIterations.subset_closedBall_iff_supportOnSphere_le zero_le_one).mpr
        exact fun u => (P.support _ ht u).trans_le (hh u)
      obtain ⟨u⟩ := directions_nonempty n
      exact ⟨u,(min_le_left x 1).trans ((h (P.image t ht) hC u).trans_eq (P.support _ ht u))⟩
    push Not at hh
    obtain ⟨u,hu⟩ := hh
    exact ⟨u,(min_le_right x 1).trans hu.le⟩
  obtain ⟨c,hc,h₁⟩ := Started.growth_lower U F
  intro M
  obtain ⟨τ,hτ,ht⟩ := exists_gt (max (0:ℝ) (M / y / c)) |>.imp fun τ h => max_lt_iff.mp h
  have hτ' : τ ∈ r '' D := by rw [U.range]; exact hτ.le
  obtain ⟨t,ht',rfl⟩ := hτ'
  obtain ⟨u,hu⟩ := hb _ hτ.le
  refine ⟨t,ht',u,?_⟩
  have hm := (div_lt_iff₀ hy).mp ((div_lt_iff₀ hc).mp ht)
  have he : r t*c ≤ a (r t) := by linarith [h₁ _ hτ.le,U.pos 0]
  exact hm.trans_le (mul_le_mul he hu hy.le (U.pos _).le)

theorem motion (hn : 0 < n) (hZ : InitialHypersurface Z)
    (h₀ : ∀ u : Sphere n, 0 < Embedding.support Z u)
    (hc : Centered (index n) (one n) (Embedding.support Z)) :
    ∃ D X ν s z a r C L, Nonextendible (index n) (one n) D X ν ∧ X 0 = Z ∧
      Started hn (index n) (fun _ => 1) z ∧ Unscale n (index n) (fun _ => 1) s z D a r ∧
      Image.Family hn (index n) (one n) z C L ∧
      ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  obtain ⟨s,z,hi,hs,hp,hinit,F,he⟩ := start hn hZ h₀ hc
  obtain ⟨C,L,P⟩ := Image.family F.evolution he
  obtain ⟨D,a,r,U⟩ := F.unscale hs hp
  have hinit' : stretched a r (supp z) 0 = Embedding.support Z := by
    have hr : 0 < RadiiFlow.factor (index n) (one n) (restrictSphere s) :=
      RadiiFlow.Entropy.scale_pos _ F.evolution.contφ F.evolution.posφ hs.cont hp _
    funext u
    rw [stretched,U.zero,U.start,hinit,← hi]
    exact inv_mul_cancel_left₀ hr.ne' _
  obtain ⟨X,ν,h₁,hX,hh⟩ := Motion.reparametrize U.domain.window le_rfl (Started.expands U F)
    (fun _ ht => Started.smooth U F hφ ht) hZ hinit'
  refine ⟨D,X,ν,s,z,a,r,C,L,⟨U.domain,hX,?_⟩,h₁,F,U,P,fun _ ht => hh ht⟩
  intro J Y μ hJ hY _ hxy _ t ht
  by_contra ht'
  have hinc : D ⊆ Icc 0 t := by
    intro b hb
    have hh := U.domain.slab hb
    exact ⟨hh.1,le_of_not_ge (fun htb => ht' (hh.2 ⟨(hJ.slab ht).1,htb⟩))⟩
  obtain ⟨_,_,ch,_⟩ := hY.support_flow hJ.window le_rfl
  have hcont := ch.mono (prod_mono (hJ.slab ht).2 (Subset.rfl : (univ : Set (Sphere n)) ⊆ univ))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont
  obtain ⟨b,hb,u,hu⟩ := outer_unbounded P F U M
  rw [← hh hb,Motion.support,hxy hb] at hu
  have h : ‖Embedding.support (Y b) u‖ ≤ M := hM (b,u) ⟨hinc hb,mem_univ _⟩
  exact hu.not_ge ((Real.le_norm_self _).trans h)

end GaussFlow.Critical
