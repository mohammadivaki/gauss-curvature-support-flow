module

public import GaussFlow.PlanarContact
public import UnifiedFlow.Started

/-! # The test function of Lemma 9.2 in physical time -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Parabolic UnifiedFlow

namespace GaussFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {γ p : ℝ} {D : Set ℝ} {z : ℝ → Spherical.Space n}
    {φ s : Ambient n → ℝ} {a r : ℝ → ℝ}

theorem homogeneous_speed (n : ℕ) {h d : ℝ} (p φ σ : ℝ) (hh : 0 < h) (hd : 0 < d) :
    speed p φ (d*h) (d^n * σ) = d^(2+(n:ℝ)-p) * speed p φ h σ := by
  unfold RadiiFlow.speed
  rw [Real.mul_rpow hd.le hh.le,show 2+(n:ℝ)-p = (2-p)+n by ring,
    Real.rpow_add hd,Real.rpow_natCast]
  ring

/-- Lemma 9.2 on [0,T] in equation (1.2). The point of normal u on
the physical hypersurface has length a(r(t))ρ(r(t),u). -/
theorem lemma_9_2 (hn : 0 < n) (hp : n = 1 ∨ p ≤ (n:ℝ)+1)
    (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (y : Spherical.Space n) :
    ∃ Λ > (0:ℝ), ∀ {D : Set ℝ} {z : ℝ → Spherical.Space n} {s : Ambient n → ℝ}
      {a r : ℝ → ℝ}, Started hn p φ z → Unscale n p φ s z D a r → z 0 = y →
      ∀ T ∈ D, (∀ t ∈ Icc 0 T, ∀ u, γ * (a (r t) * radius z (r t) u) ≤
        stretched a r (supp z) t u) → ∀ t ∈ Icc 0 T, ∀ u,
      (a (r t) * radius z (r t) u)^(2+(n:ℝ)-p) -
        Λ * speedOn p (restrictSphere φ) (stretched a r (supp z))
          (stretched (fun τ => a τ ^ n) r (dens n z)) (t,u) < 0 := by
  obtain ⟨f,hf⟩ := datum_lift hφ
  have hfpos (u) : 0 < Spherical.Space.S n f u := by rw [hf]; exact hφ₀ u
  obtain ⟨M,hM⟩ := gradient_bounded hfpos
  have hl := gradient_to_log hfpos hM
  rw [hf] at hl
  obtain ⟨Λ,hΛ,hχ⟩ := lemma_9_2_normalized hn hp hγ hγ₁.le hφ.cont hφ₀ hl y
  refine ⟨Λ,hΛ,?_⟩
  intro D z s a r F U hy T hT hh t ht u
  have hdt := (U.domain.slab hT).2 ht
  have E := F.evolution
  have h₀ : 0 ≤ r t := U.maps hdt
  have hangle (τ) (hτ : τ ∈ Icc 0 (r t)) (v : Sphere n) :
      γ * radius z τ v ≤ supp z τ v := by
    have hm : τ ∈ r '' D := by rw [U.range]; exact hτ.1
    obtain ⟨w,hw,rfl⟩ := hm
    have hw' : w ≤ t := le_of_not_gt fun h => hτ.2.not_gt (U.mono hdt hw h)
    have hwT := hh w ⟨(U.domain.slab hw).1,hw'.trans ht.2⟩ v
    rw [mul_left_comm] at hwT
    exact le_of_mul_le_mul_left hwT (U.pos (r w))
  have H := hχ (convex_Ici _) le_rfl (fun t _ ht => by rwa [interior_Ici])
    E.cont E.diff hy E.motion (r t) h₀ h₀ hangle u
  have hh₀ : 0 < supp z (r t) u := ((E.motion _ h₀).2 u).1
  apply sub_neg.mpr
  rw [Real.mul_rpow (U.pos _).le (radius_pos hh₀).le]
  change _ < Λ * speed p (φ u.val) (a (r t) * supp z (r t) u)
    (a (r t)^n * dens n z (r t) u)
  rw [homogeneous_speed n p _ _ hh₀ (U.pos _),mul_left_comm Λ]
  exact mul_lt_mul_of_pos_left H (Real.rpow_pos_of_pos (U.pos _) _)

end GaussFlow
