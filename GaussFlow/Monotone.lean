import GaussFlow.MonotonePhysical
import GaussFlow.MonotoneTranslation
import GaussFlow.MonotoneStrict
import GaussFlow.MonotoneLog

/-!
# Monotonicity and the subsequence of Lemma 7.8

The proofs use (1.2) in the original time variable. In Lemma 5.3 we
center the initial body as in Lemma 5.1. In the even case this is
automatic. For p = 2 see `lemma_5_3_two`. For the logarithmic formula
of Definition 3.8 see `lemma_5_3_log_of_mass_le`.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {H S : ℝ → Profile n}

namespace Trajectory

/-- First part of Lemma 5.3 with the centering required by its proof. -/
theorem lemma_5_3_unweighted (F : Trajectory p (fun _ => 1) D K S)
    (hp : p ≠ 1) (hc : point p (fun _ => 1) (K 0) = 0) :
    MonotoneOn (fun s => A p (fun _ => 1) (K s)) D ∧
    MonotoneOn (fun s => Real.log (B p (fun _ => 1) (K s)) / (1-p)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => A p (fun _ => 1) (K s)) t ∧
        0 ≤ deriv (fun s => Real.log (B p (fun _ => 1) (K s)) / (1-p)) t := by
  have ha := Admissible.of_one hp (K 0)
  have h := LogNormalization.one p n
  obtain ⟨a,da⟩ := F.lemma_5_3_A ha hc h
  obtain ⟨b,db⟩ := F.lemma_5_3_logB ha hc h hp
  exact ⟨a,b,fun t ht => ⟨da t ht,db t ht⟩⟩

/-- Second part of Lemma 5.3 with the centering required by its proof. -/
theorem lemma_5_3_weighted (F : Trajectory p φ D K S)
    (hp : p ≤ -(n:ℝ)) (hc : point p φ (K 0) = 0) :
    MonotoneOn (fun s => A p φ (K s)) D ∧ MonotoneOn (fun s => B p φ (K s)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => A p φ (K s)) t ∧
        0 ≤ deriv (fun s => B p φ (K s)) t := by
  have ha := Admissible.of_weighted hp φ (K 0)
  have hp₀ := hp.trans_lt (neg_lt_zero.mpr (Nat.cast_pos.mpr F.dim))
  have h := LogNormalization.of_ne hp₀.ne φ
  obtain ⟨a,da⟩ := F.lemma_5_3_A ha hc h
  obtain ⟨b,db⟩ := F.lemma_5_3_B ha hc h (hp₀.le.trans zero_le_one)
  exact ⟨a,b,fun t ht => ⟨da t ht,db t ht⟩⟩

/-- Third part of Lemma 5.3. We normalize the reciprocal integral
of the weight at p = 0. No condition on that integral is needed. -/
theorem lemma_5_3_even (F : Trajectory p φ D K S)
    (hφ : ∀ u, φ (-u) = φ u) (h0 : ∀ u, profile (K 0) (-u) = profile (K 0) u) :
    MonotoneOn (fun s => invariantA p φ (K s)) D ∧
    (∀ t ∈ interior D, 0 ≤ deriv (fun s => invariantA p φ (K s)) t) ∧
    (p ≠ 1 → MonotoneOn (fun s => logB p φ (K s)) D ∧
      ∀ t ∈ interior D, 0 ≤ deriv (fun s => logB p φ (K s)) t) := by
  have ha := Admissible.of_even p hφ h0
  have hc := F.even_center hφ h0
  exact ⟨F.invariantA_monotone ha hc,fun _ ht => F.invariantA_nonneg ha hc ht,
    fun hp => ⟨F.logB_monotone ha hc hp,fun _ ht => F.logB_nonneg ha hc hp ht⟩⟩

/-- The two conclusions of Lemmas 7.7 and 7.8 from the initial body
alone. At the endpoint the weight is one. The second limit is the one
for the curvature image with the same weight as in (1.2). -/
theorem lemmas_7_7_8 (hn : 0 < n) (hp : -((n:ℝ)+1) ≤ p) (hp₁ : p ≠ 1)
    {ψ : Ambient n → ℝ} (hψ : Newton.Smooth ψ) (hψ₀ : ∀ u : Sphere n, 0 < ψ u.val)
    (hc' : p = -((n:ℝ)+1) → restrictSphere ψ = fun _ => 1)
    {J : ConvexBody (Ambient n)} (hJ : J.IsSmoothStrictlyConvex)
    (hi : (interior (J : Set (Ambient n))).Nonempty)
    (ha : Admissible p (restrictSphere ψ) J) (hc : point p (restrictSphere ψ) J = 0) :
    ∃ (D : Set ℝ) (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n),
      Lifetime D ∧ K 0 = J ∧ Trajectory p (restrictSphere ψ) D K S ∧
      Tendsto (fun s : D => logRoot p (restrictSphere ψ) (profile (K s.val))) atTop atTop ∧
      ∃ w : ℕ → D, Tendsto w atTop atTop ∧
        Tendsto (fun i => ratio p (restrictSphere ψ) (K (w i).val)) atTop (𝓝 1) := by
  rcases hp.eq_or_lt with he|hp
  · have he' : p = Critical.index n := by rw [← he,Critical.index,Nat.cast_succ]
    rw [hc' he.symm,he'] at hc ⊢
    obtain ⟨D,K,S,hD,h0,F,ho⟩ := launch_critical hn hJ hi hc
    have hc0 : point (Critical.index n) (Critical.one n) (K 0) = 0 := by rw [h0]; exact hc
    refine ⟨D,K,S,hD,h0,F,?_,F.lemma_7_8_critical hc0 ho⟩
    simpa only [logRoot,ite_eq_right (Critical.index_neg n).ne,M,Critical.one] using
      F.lemma_7_7_critical hc0 ho
  obtain ⟨D,K,S,hD,h0,F,ho⟩ := launch hn hp hψ hψ₀ hJ hi ha hc
  rw [← h0] at ha hc
  exact ⟨D,K,S,hD,h0,F,F.logRoot_tendsto hp ha hc ho,F.lemma_7_8 hp hp₁ ha hc ho⟩

end Trajectory
end GaussFlow.Entropy
