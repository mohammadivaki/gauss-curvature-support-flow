import GaussFlow.TraceEstimates
import GaussFlow.PolarRadii

/-!
# Lemma 4.5 in ambient dimension n+1

We apply the upper estimate of Theorem 2.1 to the polar body.
The determinant lower bound here is the given lower bound for
the Gauss curvature of the original body.
-/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow UnifiedFlow.Polar

namespace GaussFlow
open Radial
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {n : ℕ} {a b d M : ℝ} {D : Set ℝ} {T : ℝ}

def Curvatures (A : Body n) (l L : ℝ) :=
  ∀ u : Directions n,
    ∃ (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (k : Fin n → ℝ),
      Spectrum (A.metricMatrix e) (A.secondMatrix e) k ∧ ∀ i, k i ∈ Icc l L

theorem from_trace {A : Body n} {Z : ℝ} (hZ : 0 < Z)
    (ht : ∀ u, Trace.sumR A.dual u ≤ Z) (hS : ∀ u, A.S u ≤ M) :
    Curvatures A (M⁻¹ / Z^(n-1)) Z := by
  intro u
  obtain ⟨e,ρ,hρ,hm,_⟩ := A.dual.principal u
  have ht' : ∑ j, ρ j ≤ Z := by
    have hh := Trace.entries A.dual u e
    simpa [hm] using hh.trans_le (ht u)
  obtain ⟨k,hk,hk₀⟩ := curvature_frame (B:=A) hm hρ
  have hl : A.r u ≤ A.length u := by
    rw [Body.length]
    exact (Real.le_sqrt (A.r_pos u).le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hu (i) : k i ≤ Z := by
    have hg := hk
    rw [rank_one] at hg
    have hb (j) : ρ j ≤ (Z⁻¹)⁻¹ := by
      rw [inv_inv]
      exact (Finset.single_le_sum (f:=ρ) (fun l _ => (hρ l).le) (Finset.mem_univ _)).trans ht'
    simpa using hg.upper (A.r_pos u) hl (inv_pos.mpr hZ) (radius_matrix (B:=A) hm) hb i
  have hL : M⁻¹ ≤ ∏ i, k i := by
    rw [hk.product,← A.curvature_ratio e]
    have hs := hS (A.dual.dir u)
    simpa [Body.S] using (inv_le_inv₀ ((A.S_pos _).trans_le hs) (A.S_pos _)).mpr hs
  exact ⟨e,k,hk,fun i => ⟨lower hZ hk₀ hu hL i,hu i⟩⟩

open Trace in
theorem lemma_4_5 (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 0 < M) :
    ∃ L > 0, ∀ {D : Set ℝ} (P : Polar.Family n D),
      Motion.Window D → ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S →
      ∀ T ∈ D, 0 < T → (∀ t ∈ Icc 0 T, ∀ v, P.h t v ∈ Icc a b) →
      (∀ t ∈ Icc 0 T, ∀ v, P.S t v ∈ Icc d M) →
      let Z := L * (1 + T^(-(↑(n-1):ℝ)))
      Curvatures (P.B T) (M⁻¹ / Z^(n-1)) Z := by
  let c := C n a b M
  let k := Trace.K n a b d
  let r := expn n
  let l := cutoff c k r
  let w := weight k r
  have hl : 0 < l := cutoff_pos
  have hw : 0 < w := weight_pos (K_pos hn ha hb hd) (expn_pos hn)
  refine ⟨l+w,by positivity,?_⟩
  intro D P hD hf T hT ht hh hs
  dsimp only
  apply from_trace (by positivity) _ (fun u => (hs T (right_mem_Icc.mpr ht.le) u).2)
  intro u
  have hv : F P T u ≤ l + w * T^(-(↑(n-1):ℝ)) :=
    smoothing P u hn ha hb hd hM hD hf hT hh hs ht
  change F P T u ≤ _
  linarith only [hv,hw,mul_pos hl (Real.rpow_pos_of_pos ht (-(↑(n-1):ℝ)))]

end GaussFlow
