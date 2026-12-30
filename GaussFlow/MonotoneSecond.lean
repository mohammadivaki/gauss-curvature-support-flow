import GaussFlow.Monotone

/-!
# Both limits in Lemma 7.8

Both denominators on p. 2154 are the volume of the weighted curvature
image. For Theorems A2 and A3, symmetry of mixed area and Remark 3.6
give V(K) for both numerators. In Theorems A1 and 1.1 the weight is one.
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

variable {n : ℕ} {p : ℝ} {D : Set ℝ} {K : ℝ → ConvexBody (Ambient n)}
    {φ : Profile n} {S : ℝ → Profile n}

theorem mixed_area_comm (J L : ConvexBody (Ambient 1)) : mix J L = mix L J := by
  rw [Image.mix_eq,Image.mix_eq,ConvexBody.mixedQuermassintegral_def,
    ConvexBody.mixedQuermassintegral_def,← ConvexBody.mixedVolume_comp_perm _ Fin.revPerm]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem planar_numerator {J : ConvexBody (Ambient 1)} {φ : Profile 1}
    (hi : (interior (J : Set (Ambient 1))).Nonempty)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (ha : Admissible p φ J) :
    mix J (image p φ J) = vol J := by
  rw [mixed_area_comm]
  exact (image_spec one_pos hi hφ hφ₀ ha).reversed one_pos hi hφ hφ₀ ha

namespace Trajectory

theorem numerator_eq (F : Trajectory p φ D K S)
    (hp₁ : p ≠ 1) (ha : Admissible p φ (K 0)) (hw : n = 1 ∨ φ = (fun _ => 1))
    (t : D) : mix (K t.val) (image p φ (K t.val)) =
      mix (K t.val) (image p (fun _ => 1) (K t.val)) := by
  rcases hw with rfl|rfl
  · rw [planar_numerator (F.full t.prop) F.weight F.pos (F.admissible ha t.prop),
      planar_numerator (F.full t.prop) continuous_const (fun _ => one_pos) (Admissible.of_one hp₁ _)]
  rfl

/-- Lemma 7.8, with both quotients on the same sequence of times. -/
theorem lemma_7_8_both (F : Trajectory p φ D K S) (hp : -((n:ℝ)+1) ≤ p) (hp₁ : p ≠ 1)
    (hw : n = 1 ∧ -((n:ℝ)+1) < p ∨ φ = (fun _ => 1))
    (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) (ho : Outer K D) :
    ∃ w : ℕ → D, Tendsto w atTop atTop ∧
      Tendsto (fun i => mix (K (w i).val) (image p φ (K (w i).val)) /
        vol (image p φ (K (w i).val))) atTop (𝓝 1) ∧
      Tendsto (fun i => mix (K (w i).val) (image p (fun _ => 1) (K (w i).val)) /
        vol (image p φ (K (w i).val))) atTop (𝓝 1) := by
  have h : ∃ w : ℕ → D, Tendsto w atTop atTop ∧
      Tendsto (fun i => ratio p φ (K (w i).val)) atTop (𝓝 1) := by
    rcases hp.eq_or_lt with he|hl
    · have hp' : p = Critical.index n := by rw [← he,Critical.index,Nat.cast_succ]
      have hφ := hw.resolve_left (fun ht => ht.2.ne he)
      rw [hp',show φ = Critical.one n from hφ] at F hc ⊢
      exact F.lemma_7_8_critical hc ho
    exact F.lemma_7_8 hl hp₁ ha hc ho
  obtain ⟨w,ht,hr⟩ := h
  refine ⟨w,ht,hr,hr.congr fun i => ?_⟩
  rw [ratio,F.numerator_eq hp₁ ha (hw.imp_left And.left) (w i)]

/-- Starting with the original body, both limits in Lemma 7.8 hold
along a single sequence tending to the end of the lifetime. -/
theorem lemma_7_8_initial (hn : 0 < n) (hp : -((n:ℝ)+1) ≤ p) (hp₁ : p ≠ 1)
    {ψ : Ambient n → ℝ} (hψ : Newton.Smooth ψ) (hψ₀ : ∀ u : Sphere n, 0 < ψ u.val)
    (hw : n = 1 ∧ -((n:ℝ)+1) < p ∨ restrictSphere ψ = (fun _ => 1))
    {J : ConvexBody (Ambient n)} (hJ : J.IsSmoothStrictlyConvex)
    (hi : (interior (J : Set (Ambient n))).Nonempty)
    (ha : Admissible p (restrictSphere ψ) J) (hc : point p (restrictSphere ψ) J = 0) :
    ∃ (D : Set ℝ) (K : ℝ → ConvexBody (Ambient n)) (S : ℝ → Profile n),
      Lifetime D ∧ K 0 = J ∧ Trajectory p (restrictSphere ψ) D K S ∧
      ∃ w : ℕ → D, Tendsto w atTop atTop ∧
        Tendsto (fun i => mix (K (w i).val) (image p (restrictSphere ψ) (K (w i).val)) /
          vol (image p (restrictSphere ψ) (K (w i).val))) atTop (𝓝 1) ∧
        Tendsto (fun i => mix (K (w i).val) (image p (fun _ => 1) (K (w i).val)) /
          vol (image p (restrictSphere ψ) (K (w i).val))) atTop (𝓝 1) := by
  have he (h : p = -((n:ℝ)+1)) := hw.resolve_left (fun ht => ht.2.ne h.symm)
  obtain ⟨D,K,S,hD,h0,F,_,w,ht,hr⟩ := lemmas_7_7_8 hn hp hp₁ hψ hψ₀ he hJ hi ha hc
  rw [← h0] at ha
  refine ⟨D,K,S,hD,h0,F,w,ht,hr,hr.congr fun i => ?_⟩
  rw [ratio,F.numerator_eq hp₁ ha (hw.imp_left And.left) (w i)]

end Trajectory
end GaussFlow.Entropy
