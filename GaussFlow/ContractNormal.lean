import GaussFlow.ContractSupport

/-! # The unique motion for (1.4) and the limiting assertion of Theorem 1.3 -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Motion UnifiedFlow

namespace GaussFlow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D J : Set ℝ} {K L : ℝ → Polar.Body n} {A : Polar.Body n}
    {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n} {Z : Surface n}

namespace Contract

theorem Solves.maximal (H : Solution A D K) (F : Solves D K X ν)
    (hJ : Lifetime J) (E : Solves J L Y μ) (hi : X 0 = Y 0) :
    J ⊆ D ∧ EqOn K L J ∧ EqOn X Y J ∧ EqOn ν μ J := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  have h₀ : height L 0 = A.h := by
    have hu := F.represents _ H.lifetime.initial
    rw [hi,E.represents _ hJ.initial,H.initial] at hu
    exact congrArg DFunLike.coe hu
  obtain ⟨G,h₁,h₂⟩ := E.support_flow hJ
  obtain ⟨hsub,h,_⟩ := H.unique hJ G h₁ h₂ h₀
  have heq : EqOn K L J := fun _ ht => body_eq (h ht)
  obtain ⟨s,hg,he⟩ := H.geometry
  have hg' : Geometry J s := ⟨fun _ ht => hg.smooth _ (hsub ht),
    fun _ ht => hg.positive _ (hsub ht),fun _ ht => hg.radii _ (hsub ht)⟩
  have he' (t) (ht : t ∈ J) : s t = (L t).K.innerSupportFun := by
    rw [he t (hsub ht),heq ht]
  have hν : ν 0 = μ 0 := by
    funext y
    apply (F.outward _ H.lifetime.initial).unique
    rw [hi]
    exact (E.outward _ hJ.initial).supporting y
  have hm : Follows J s ν := fun t ht y =>
    (F.follows H.lifetime.window hg he t (hsub ht) y).mono hsub
  have hv := Follows.unique hg' hJ.window hm (E.follows hJ.window hg' he') hν
  refine ⟨hsub,heq,fun t ht => ContinuousMap.ext fun y => ?_,hv⟩
  rw [hg.gauss (hsub ht) (F.outward t (hsub ht)) (by
        rw [F.represents _ (hsub ht),he _ (hsub ht)]; exact fun _ => rfl),
    hg'.gauss ht (E.outward t ht) (by rw [E.represents _ ht,he' _ ht]; exact fun _ => rfl),hv ht]

/-- Passing to the polar body preserves the conclusion about the
volume-normalized limit, in either direction. -/
theorem limit_iff (hd : ∃ T : ℝ, 0 < T ∧ D = Ico 0 T) (B : ℝ → Polar.Body n) :
    (∃ L : Polar.Body n, Ellipsoid L.K ∧ V (support L.K) = UnifiedFlow.ball n ∧
      UnifiedFlow.SmoothLimit atTop (fun t : D => normalized (support (B t.val).K))
        (support L.K)) ↔
    (∃ J : Polar.Body n, Ellipsoid J.K ∧ V (support J.K) = UnifiedFlow.ball n ∧
      UnifiedFlow.SmoothLimit atTop (fun t : D => normalized (support (B t.val).dual.K))
        (support J.K)) := by
  let : (atTop : Filter D).IsCountablyGenerated := countable_end hd
  constructor
  · rintro ⟨L,hL,_,h⟩
    exact ellipsoid_limit (B:=fun t : D => B t.val) hL h
  rintro ⟨J,hJ,_,h⟩
  simpa only [Polar.Body.dual_dual] using ellipsoid_limit (B:=fun t : D => (B t.val).dual) hJ h

end Contract

/-- The unique normal motion in (1.4) starting with the prescribed
embedding. It induces the unique solution of (1.5). -/
theorem eq_1_4 (hn : 0 < n) (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hc : UnifiedFlow.Image.center (Paper.bodyOf hZ) = 0) :
    ∃ (A : Polar.Body n) (D : Set ℝ) (K : ℝ → Polar.Body n) (X : ℝ → Surface n)
      (ν : ℝ → Sphere n → Sphere n),
      A.K = Paper.bodyOf hZ ∧ X 0 = Z ∧ Contract.Solution A D K ∧ Contract.Solves D K X ν ∧
      ∀ {J L Y μ}, Lifetime J → Contract.Solves J L Y μ → Y 0 = Z →
        J ⊆ D ∧ EqOn K L J ∧ EqOn X Y J ∧ EqOn ν μ J := by
  have hs := Hausdorff.body_of hZ h₀
  let A : Polar.Body n := ⟨Paper.bodyOf hZ,hn,hs.inside,hs.smooth⟩
  obtain ⟨D,K,H⟩ := Contract.existence (A:=A) hc
  obtain ⟨X,ν,hi,F,_⟩ := Contract.lift H hZ (WeakRescale.enclosed_sh hs).symm
  exact ⟨A,D,K,X,ν,rfl,hi,H,F,fun hJ E h => F.maximal H hJ E (hi.trans h.symm)⟩

/-- Apply the critical expanding result to the polar of the initial body,
as in the first sentence of §8.2. This also covers the planar endpoint. -/
theorem theorem_1_3_of_critical
    (expand : ∀ Z : Surface n, InitialHypersurface Z →
      (∀ u, 0 < Embedding.support Z u) →
      Centered (Critical.index n) (Critical.one n) (Embedding.support Z) →
      ∃ (D : Set ℝ) (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n) (L : Polar.Body n),
        Nonextendible (Critical.index n) (Critical.one n) D X ν ∧ X 0 = Z ∧
        Contract.Ellipsoid L.K ∧ FullLimit D X (Contract.support L.K))
    (hc : UnifiedFlow.Image.center A.K = 0) :
    ∃ (D : Set ℝ) (K : ℝ → Polar.Body n) (J : Polar.Body n), Contract.Solution A D K ∧
      Contract.Ellipsoid J.K ∧ V (Contract.support J.K) = UnifiedFlow.ball n ∧
      UnifiedFlow.SmoothLimit atTop (fun t : D => normalized (Contract.support (K t.val).K))
        (Contract.support J.K) := by
  obtain ⟨Z,hZ,_,hi⟩ := Contract.embedding A.dual
  have hp : ∀ u, 0 < Embedding.support Z u := by rw [hi]; exact A.dual.h_pos
  have he : Centered (Critical.index n) (Critical.one n) (Embedding.support Z) := by
    rw [hi]
    exact (Critical.centroid_iff A.inside).mp hc
  obtain ⟨D,X,ν,L,F,h₀,hL,hlim⟩ := expand Z hZ hp he
  exact ⟨D,Contract.transfer (A:=A) F (by rwa [h₀]) hL hlim⟩

end GaussFlow
