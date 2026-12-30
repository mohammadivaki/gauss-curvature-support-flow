module

public import GaussFlow.PlanarLocal
public import RadiiFlow.Motion

/-! # The test function of Lemma 9.2 in the initial labels -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic

namespace GaussFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p γ : ℝ} {D : Set ℝ} {Y : ℝ → Surface n}
    {s : ℝ → Ambient n → ℝ} {ν : ℝ → Sphere n → Sphere n} {φ : Ambient n → ℝ}

private theorem position_support {g : Profile n} (hD : Window D)
    (F : Solves n p g D Y ν) :
    ∃ s, Geometry D s ∧ ∀ t ∈ D, s t = extend (Embedding.support (Y t)) := by
  obtain ⟨b,hb,he⟩ := F.geometry hD
  let s (t : ℝ) (x : Ambient n) := ‖x‖ * b t (Continuation.unit x)
  have he' (t) (v : Directions n) : s t v.val = b t v.val := by
    simp [s,Continuation.unit]
  refine ⟨s,⟨?_,?_,?_⟩,?_⟩
  · intro t ht u
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    have hc : ContDiffAt ℝ ∞ (fun w : ℝ × Ambient n => (w.1,Continuation.unit w.2)) (t,u.val) :=
      contDiffAt_fst.prodMk ((Continuation.unit_smooth hu).comp (f:=Prod.snd) (t,u.val) contDiffAt_snd)
    have hd := hb.smooth t ht ⟨_,Continuation.unit_mem hu⟩
    exact ((contDiffAt_norm ℝ hu).comp (f:=Prod.snd) (t,u.val) contDiffAt_snd).mul
      (hd.comp (g:=b.uncurry) (t,u.val) hc)
  · intro t ht v
    rw [he']
    exact hb.positive t ht v
  · intro t ht u
    simp only [he']
    exact hb.radii t ht u
  intro t ht
  funext x
  by_cases hx : x = 0
  · simp [hx,s,extend]
  let u : Directions n := ⟨_,Continuation.unit_mem hx⟩
  rw [extend,dite_eq_right hx]
  exact congrArg (‖x‖ * ·) (he t ht u)

/-- Lemma 9.2 for any local motion with the prescribed initial support.
The product in the denominator is the Gauss curvature in the initial labels. -/
theorem lemma_9_2_motion (hn : 0 < n) (hp : n = 1 ∨ p ≤ (n:ℝ)+1)
    (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (y : Spherical.Space n) :
    ∃ Λ > (0:ℝ), ∀ {D : Set ℝ} {Y : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n},
      Window D → Solves n p (restrictSphere φ) D Y ν →
      Embedding.support (Y 0) = Spherical.Space.S n y →
      ∀ t₀ ∈ D, (∀ t ∈ Icc 0 t₀, ∀ v : Sphere n, γ * ‖Y t v‖ ≤ ⟪Y t v,(ν t v).val⟫) →
      ∀ t ∈ Icc 0 t₀, ∀ v : Sphere n, ∀ κ : Fin n → ℝ,
        PrincipalRadii (Motion.support Y t) (ν t v) (fun i => (κ i)⁻¹) →
        ‖Y t v‖^(2+(n:ℝ)-p) -
          Λ * (φ (ν t v).val * ⟪Y t v,(ν t v).val⟫ ^ (2-p) / ∏ i, κ i) < 0 := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨Λ,hΛ,hχ⟩ := lemma_9_2_local hn hp hγ hγ₁ hφ hφ₀ y
  refine ⟨Λ,hΛ,?_⟩
  intro D Y ν hD F hy t₀ ht₀ hh
  obtain ⟨T,_,htT,hT⟩ := hD.later _ ht₀
  have hi : Ico 0 T ⊆ D := Ico_subset_Icc_self.trans hT
  obtain ⟨s,hg,hs⟩ := position_support hD F
  have he (t) (ht : t ∈ D) (v : Directions n) : s t v.val = Motion.support Y t v := by
    rw [hs t ht]
    exact extend_dir _ _
  let H := fun t => Embedding.support (Y t)
  obtain ⟨z,hz,hz'⟩ := Spherical.Space.lift_path (s:=H) (g:=s)
    (fun r hr => hs r (hi hr)) (fun r hr => hg.smooth r (hi hr))
  have hs' : Entropy.SmoothPath (Ico 0 T) (fun r => H r) :=
    ⟨z,fun r h => (hz r h).continuousAt.continuousWithinAt,
      fun r h => (hz r (interior_subset h)).differentiableWithinAt,
      fun r h => by rw [hz' r h]⟩
  have E : ExpandsOn n p (restrictSphere φ) (Ico 0 T) (fun r => H r) (Motion.density n s) := by
    intro r hr
    have h := F.expands hD le_rfl hg he r (hi hr)
    exact ⟨h.1,fun v => ⟨(h.2 v).1,(h.2 v).2.mono hi⟩⟩
  have hpos (t) (ht : t ∈ D) (v) : LabelFlow.inverseGauss (extend (H t)) (ν t v).val = Y t v := by
    rw [show extend (H t) = s t from (hs t ht).symm]
    exact (hg.gauss ht (F.outward t ht) (he t ht) v).symm
  have hval (t) (ht : t ∈ D) (v) : H t (ν t v) = ⟪Y t v,(ν t v).val⟫ :=
    Embedding.contact_value ((F.outward t ht).supporting v)
  have ha (t) (ht : t ∈ Icc 0 t₀) (u : Directions n) :
      γ * ‖LabelFlow.inverseGauss (extend (H t)) u.val‖ ≤ H t u := by
    have hdt := hD.slab ht₀ ht
    obtain ⟨v,rfl⟩ := F.surjective hdt u
    rw [hpos t hdt,hval t hdt]
    exact hh t ht v
  intro t ht v κ hr
  have hdt := hD.slab ht₀ ht
  have h := hχ ((hD.nonneg _ ht₀).trans_lt htT) hs' E hy t₀
    ⟨hD.nonneg _ ht₀,htT⟩ ha t ht (ν t v)
  have hr' : PrincipalRadii (fun u : Sphere n => s t u.val) (ν t v) (fun i => (κ i)⁻¹) := by
    simp only [he _ hdt]
    exact hr
  rw [hpos t hdt,hval t hdt,Motion.density,Newton.density_eq n (hg.spatial hdt) hr',
    pk_top,Nat.choose_self,Nat.cast_one,div_one,Finset.prod_inv_distrib,← div_eq_mul_inv] at h
  exact h

end GaussFlow
