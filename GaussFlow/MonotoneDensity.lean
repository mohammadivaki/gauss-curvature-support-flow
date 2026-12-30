module
public import GaussFlow.MonotoneVolume

/-!
# Differentiating the area density in Lemma 5.2

In the time variable of (1.2) the derivative of h^(p-1)/φ is (p-1)S.
We first differentiate in the uniform norm, as in the proof of
`UnifiedFlow.Image.derivative_uniform`.
-/

@[expose] public section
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

private theorem uniform_derivative {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f v : ℝ → C(X,ℝ)} (ht : t ∈ interior D) (hc : ContinuousOn v D)
    (hd : ∀ s ∈ interior D, ∀ u, HasDerivAt (fun r => f r u) (v s u) s) :
    HasDerivAt f (v t) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hv := (hc.continuousAt (mem_interior_iff_mem_nhds.mp ht)).preimage_mem_nhds
    (Metric.ball_mem_nhds (v t) hε)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_interior.mem_nhds ht) hv)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro u
  let G := fun r => f r u - (r-t) * v t u
  have hG (r) (hr : r ∈ Metric.ball t δ) : HasDerivWithinAt G (v r u - v t u) (Metric.ball t δ) r := by
    have H := (hd r (hh hr).1 u).sub (((hasDerivAt_id' r).sub_const t).mul_const (v t u))
    simpa only [one_mul] using! H.hasDerivWithinAt (s:=Metric.ball t δ)
  have he (r) (hr : r ∈ Metric.ball t δ) : ‖v r u - v t u‖ ≤ ε := by
    have hi : dist (v r) (v t) < ε := (hh hr).2
    rw [dist_eq_norm] at hi
    exact ((v r - v t).norm_coe_le_norm u).trans hi.le
  have H := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun r => v r u - v t u) hG he (Metric.mem_ball_self hδ) hs
  simp only [G,sub_self,zero_mul,sub_zero] at H
  change ‖f s u - f t u - (s-t) * v t u‖ ≤ _
  rw [sub_right_comm]
  exact H

private theorem rate_identity {h q : ℝ} (hh : 0 < h) (hq : 0 < q) (w p : ℝ) :
    (q * h ^ (2-p) * w * (p-1) * h ^ (p-1-1)) / q = (p-1) * w := by
  have he : h ^ (2-p) * h ^ (p-1-1) = 1 := by
    rw [← Real.rpow_add hh,show 2-p+(p-1-1) = 0 by ring,Real.rpow_zero]
  calc
    _ = (q * (h ^ (2-p) * h ^ (p-1-1)) * (p-1) * w) / q := by ring
    _ = _ := by rw [he]; field_simp

variable (F : Trajectory p φ D K S)
include F

open Classical in
def power (t : ℝ) : C(Sphere n,ℝ) :=
  if ht : t ∈ D then
    ⟨fun u => profile (K t) u ^ (p-1) / φ u,
      RadiiFlow.Entropy.weight_cont F.weight F.pos (slice_cont F.flow.conth ht) (F.flow.posh t ht) _⟩
  else 0

open Classical in
def curvature (t : ℝ) : C(Sphere n,ℝ) :=
  if ht : t ∈ D then ⟨S t,slice_cont F.flow.contσ ht⟩ else 0

theorem power_apply (ht : t ∈ D) (u : Sphere n) :
    F.power t u = profile (K t) u ^ (p-1) / φ u := by
  rw [power,dite_eq_left ht]
  rfl

theorem curvature_apply (ht : t ∈ D) (u : Sphere n) :
    F.curvature t u = S t u := by
  rw [curvature,dite_eq_left ht]
  rfl

theorem power_deriv (ht : t ∈ interior D) :
    HasDerivAt F.power ((p-1) • F.curvature t) t := by
  have hc : ContinuousOn F.curvature D :=
    ContinuousMap.continuousOn_of_continuousOn_uncurry F.curvature
      (F.flow.contσ.congr fun x hx => F.curvature_apply hx.1 x.2)
  apply uniform_derivative ht ((continuousOn_const (c:=p-1)).smul hc)
  intro s hs u
  have hm := mem_interior_iff_mem_nhds.mp hs
  have hh := (F.expands s (interior_subset hs)).2 u
  have hd := ((hh.2.hasDerivAt hm).rpow_const (p:=p-1) (Or.inl hh.1.ne')).div_const (φ u)
  refine HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_) ?_
  · change _ = (p-1) * F.curvature s u
    rw [F.curvature_apply (interior_subset hs)]
    exact rate_identity hh.1 (F.pos u) (S s u) p
  · filter_upwards [hm] with r hr
    exact F.power_apply hr u

def area (t : ℝ) : C(Sphere n,ℝ) := multiplier p φ K t • F.power t

def rateArea (t : ℝ) : C(Sphere n,ℝ) :=
  (U p φ K S t / vol (K t) - p * multiplier p φ K t) • F.area t +
    ((p-1)*multiplier p φ K t) • F.curvature t

theorem area_deriv (ht : t ∈ interior D) :
    HasDerivAt F.area (F.rateArea t) t := by
  apply ((F.multiplier_deriv ht).smul (F.power_deriv ht)).congr_deriv
  ext u
  simp only [rateArea,area,add_apply,smul_apply,smul_eq_mul]
  ring

theorem rateArea_apply (ht : t ∈ D) (u : Sphere n) :
    F.rateArea t u = (U p φ K S t / vol (K t) - p * multiplier p φ K t) * F.area t u +
      (p-1)*multiplier p φ K t * S t u := by
  rw [← F.curvature_apply ht u]
  rfl

theorem area_eq (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0)
    (ht : t ∈ D) : ⇑(F.area t) = density p φ (K t) := by
  funext u
  rw [area,smul_apply,smul_eq_mul,F.power_apply ht u,
    density,coefficient,F.shifted_eq ha hc ht,← mul_div_assoc]
  rfl

theorem area_pos (ht : t ∈ D) (u : Sphere n) : 0 < F.area t u := by
  rw [area,smul_apply,smul_eq_mul,F.power_apply ht u]
  exact mul_pos (F.multiplier_pos ht)
    (div_pos (Real.rpow_pos_of_pos (F.flow.posh t ht u) _) (F.pos u))

theorem image_area (ha : Admissible p φ (K 0)) (hc : point p φ (K 0) = 0) (ht : t ∈ D) :
    ConvexBody.areaMeasure n (image p φ (K t)) =
      (dω n).withDensity (fun u => ENNReal.ofReal (F.area t u)) := by
  rw [F.area_eq ha hc ht]
  exact (image_spec F.dim (F.full ht) F.weight F.pos (F.admissible ha ht)).area

end Trajectory
end GaussFlow.Entropy
