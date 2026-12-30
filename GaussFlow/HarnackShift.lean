import GaussFlow.TracePhysical
import RadiiFlow.MaximalMotion

/-!
# Lemma 4.5 on an interior interval

We start the trace estimate at b/4. The curvature bounds there
come from Harnack's inequality and Lemma 4.1.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


variable {n : ℕ} {D E : Set ℝ} {a b c d M r R t : ℝ} (P : Polar.Family n D)

def shift (c : ℝ) (h : ∀ s ∈ E, s + c ∈ interior D) : Polar.Family n E where
  B s := P.B (s+c)
  F s := P.F (s+c)
  agrees s hs := P.agrees _ (interior_subset (h s hs))
  smooth s hs u := (P.smooth _ (interior_subset (h s hs)) u).comp
    (f:=fun q : ℝ × Ambient n => (q.1+c,q.2)) (s,u.val)
    ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)

theorem shift_equation (h : ∀ s ∈ E, s + c ∈ interior D)
    (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S) :
    ExpandsOn n (Critical.index n) (Critical.one n) E (shift P c h).h (shift P c h).S := by
  intro s hs
  obtain ⟨hd,hv⟩ := hf _ (interior_subset (h s hs))
  refine ⟨hd,fun u => ⟨(hv u).1,?_⟩⟩
  have H := (hv u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp (h s hs))
  have hd' := H.comp s ((hasDerivAt_id' s).add_const c)
  rw [mul_one] at hd'
  exact hd'.hasDerivWithinAt

open Trace in
theorem late_trace (hn : 1 < n) (hr : 0 < r) (hR : 0 < R)
    (hd : 0 < d) (hM : 0 < M) (hb : 0 < b) :
    ∃ Z > 0, ∀ {D : Set ℝ} (P : Polar.Family n D),
      Lifetime D → ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S →
      Icc 0 b ⊆ D → (∀ t ∈ Icc 0 b, ∀ u, P.h t u ∈ Icc r R) →
      (∀ t ∈ Icc (b/4) b, ∀ u, P.S t u ∈ Icc d M) →
      ∀ t ∈ Icc (b/2) b, ∀ u, Trace.F P t u ≤ Z := by
  let c := Trace.C n r R M
  let k := Trace.K n r R d
  let l := cutoff c k (expn n)
  let w := weight k (expn n)
  let e := -(↑(n-1):ℝ)
  have hl : 0 < l := cutoff_pos
  have hw : 0 < w := weight_pos (K_pos hn hr hR hd) (expn_pos hn)
  have he : e ≤ 0 := by unfold e; simp
  have hb' : 0 < b/4 := by positivity
  refine ⟨l + w * (b/4)^e,by positivity,?_⟩
  intro D P hD hf hI hh hs t ht u
  obtain ⟨T,_,hbT,hT⟩ := hD.window.later b (hI (right_mem_Icc.mpr hb.le))
  have hi (s) (hz : s ∈ Ico 0 (T-b/4)) : s + b/4 ∈ interior D := by
    have hz' : 0 < s + b/4 := add_pos_of_nonneg_of_pos hz.1 hb'
    exact Polar.interior_time hD.window (hT ⟨hz'.le,(lt_sub_iff_add_lt.mp hz.2).le⟩) hz'
  have hu : b/4 ≤ t-b/4 := by linarith [ht.1]
  have hτ := hb'.trans_le hu
  have hτ' : t-b/4 ∈ Ico 0 (T-b/4) := ⟨hτ.le,sub_lt_sub_right (ht.2.trans_lt hbT) _⟩
  have hx (s) (h : s ∈ Icc 0 (t-b/4)) : s + b/4 ∈ Icc (b/4) b :=
    ⟨le_add_of_nonneg_left h.1,(le_sub_iff_add_le.mp h.2).trans ht.2⟩
  have hz : Trace.F (shift P (b/4) hi) (t-b/4) u ≤ l + w * (t-b/4)^e :=
    Trace.smoothing (shift P (b/4) hi) u hn hr hR hd hM
      (Motion.Window.finite (hτ.trans hτ'.2)) (shift_equation P hi hf) hτ'
      (fun s h => hh _ ⟨hb'.le.trans (hx s h).1,(hx s h).2⟩)
      (fun s h => hs _ (hx s h)) hτ
  change Trace.F P (t-b/4+b/4) u ≤ _ at hz
  rw [sub_add_cancel] at hz
  exact hz.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb' hu he) hw.le))

end GaussFlow.Harnack
