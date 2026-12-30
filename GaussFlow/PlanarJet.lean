module

public import UnifiedFlow.IvakiGauss

/-! # The speed and squared distance in either time parameter

We use the principal-frame computation in RadiiFlow.EstimatesDiffusion
and RadiiFlow.EstimatesDistance with a scalar c(t). Taking c = 0 gives
equation (1.2). The area normalization changes only the terms in c.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Parabolic RadiiFlow.Estimates.Spatial

namespace GaussFlow.Contact

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

variable {n l : ℕ} {D : Set ℝ} {p t : ℝ} {φ : Profile n} {c : ℝ → ℝ}
    {z : ℝ → Spherical.Space n} {w : Spherical.Space n}

/-- Realize the profile by its homogeneous extension. -/
theorem frame (h : HasDensity n (supp z t) (dens n z t)) (hp : ∀ u, 0 < supp z t u) :
    ∃ B : Body n, B.Strict ∧ B.s = extSupport (z t) ∧
      ∀ u, sigma n (B.radii u) = dens n z t u := by
  choose r hr he using h
  let B : Body n := {
    s := extSupport (z t)
    smooth := Spherical.Space.smooth (z t)
    positive := fun u => (hp u).trans_eq (extend_dir _ _).symm
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => by
      simp only [extSupport,extend_dir]
      exact ((hr u).reorder (Tuple.sort _)).2 }
  refine ⟨B,fun u _ => (hr u).1 _,rfl,fun u => ?_⟩
  change sigma n (fun i => r u ((Tuple.sort (r u)) i)) = dens n z t u
  rw [← he u, sigma, sigma, pk_perm n (r u) (Tuple.sort (r u))]

variable (u : Directions n) (B : Body n)
    (F : Entropy.FlowOn D φ p (supp z) (dens (l+1) z) c)
    (ht : t ∈ interior D) (hz : HasDerivAt z w t)

private theorem eval_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] C(Directions n,ℝ)) {g : ℝ → E} {v : E} (h : HasDerivAt g v t) :
    HasDerivAt (fun s => L (g s) u) (L v u) t :=
  (ContinuousMap.evalCLM (M:=ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (L.hasFDerivAt.comp_hasDerivAt t h)

include F ht hz in
private theorem velocity : Spherical.Space.S n w u =
    speedOn p φ (supp z) (dens (l+1) z) (t,u) - supp z t u * c t := by
  have hd : HasDerivAt (fun s => supp z s u) (Spherical.Space.S n w u) t :=
    eval_time u (E:=Spherical.Space n) (Spherical.Space.S n) hz
  exact hd.unique (F.equation t ht u)

include F ht hz in
theorem speed_jet :
    let V := speedOn p φ (supp z) (dens (l+1) z)
    let y := extSupport (w + c t • z t)
    ∃ v, DirectionsAt (point u (Newton.basis B u)) u (fun x => V (t,x)) v
      (Newton.component B y u - V (t,u) • (1:Fin n → ℝ)) := by
  intro V y
  have he (x : Directions n) : y x.val = V (t,x) := by
    rw [show y x.val = _ from extend_dir _ _,map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul,velocity x F ht hz,mul_comm (c t)]
    exact sub_add_cancel _ _
  choose d hd hd' using fun i => Newton.component_radius B
    (Spherical.Space.smooth (w + c t • z t)) u i
  refine ⟨fun i => d i 0,fun i => ⟨point_zero u _ i,d i,rfl,?_,?_⟩⟩
  · simp_rw [← he]
    exact hd i
  · apply (hd' i).congr_deriv
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,← he]

variable (hk : l+1 ≤ n) (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)

include F ht hz hk hb hs hσ in
theorem speed_time :
    let V := speedOn p φ (supp z) (dens (l+1) z)
    let W := Newton.component B (extSupport (w + c t • z t)) u - V (t,u) • (1:Fin n → ℝ)
    Dt V t u (V (t,u)*linearRatio (l+1) (B.radii u) W + (2-p)*V (t,u)^2/supp z t u +
      V (t,u)^2*linearRatio (l+1) (B.radii u) 1 - (2+((l+1:ℕ):ℝ)-p)*c t*V (t,u)) := by
  intro V W
  have hd := density_time u B hk hb hs hσ hz (c t)
  have hh := F.posh t (interior_subset ht) u
  apply HasDerivAt.hasDerivWithinAt
  apply ((((F.equation t ht u).rpow_const (p:=2-p) (Or.inl hh.ne')).const_mul (φ u)).mul hd).congr_deriv
  have hl (a b) : linearRatio (l+1) (B.radii u) (a-b) =
      linearRatio (l+1) (B.radii u) a - linearRatio (l+1) (B.radii u) b := by
    simp only [linearRatio,map_sub,sub_div]
  unfold W
  rw [hl,linearRatio_mul,Real.rpow_sub_one hh.ne']
  unfold V speedOn RadiiFlow.speed Entropy.speed
  generalize dens (l+1) z t u = s₀
  field_simp
  ring

open Spherical.Newton Homotopy in
include F ht hz hk hb hs hσ in
theorem distance_time (e : Basis u) (hp : Principal u e B) {A : Fin n → ℝ}
    (hA : ∀ i, HasDerivAt (fun s => Real.log (φ (point u e i s))) (A i) 0) :
    let V := speedOn p φ (supp z) (dens (l+1) z) (t,u)
    HasDerivWithinAt (fun s => distanceSq z (s,u)/2)
      (V * linearRatio (l+1) (B.radii u) (fullHessian u B e) +
        (((l+1:ℕ):ℝ)+1)*supp z t u*V - c t*distanceSq z (t,u) + V*drift u B e p A -
        V * linearRatio (l+1) (B.radii u) (fun i => (B.radii u i)^2)) (Iio t) t := by
  intro V
  have hh : ∀ᶠ s in 𝓝 t, 0 < supp z s u := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s h
    exact F.posh s h u
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hx : distanceSq z (t,u) = (supp z t u)^2 + ∑ i, Spatial.component B.s u e i ^ 2 := by
    rw [hb]
    exact (div_left_inj₀ (show (2:ℝ) ≠ 0 by norm_num)).mp (half_square z t u e hh.self_of_nhds)
  have hv (i) : Spatial.component (extSupport w) u e i =
      V * (A i + (2-p)*(Spatial.component B.s u e i/B.s u.val) +
        linearRatio (l+1) (B.radii u) (Newton.diagonal (tensorPath B u e i))) -
      Spatial.component B.s u e i * c t := by
    have ha : Spatial.component B.s u e i = supp z t u * (Spatial.component B.s u e i/B.s u.val) := by
      rw [← he,mul_div_cancel₀ _ (B.positive _).ne']
    have hv := spatial_speed (p:=p) u B e i hk F.posφ hb hs hp hσ ha (hA i)
    have hd := support_first u e i 0 B
    rw [slope_zero] at hd
    have hw : HasDerivAt (fun s => extSupport w (point u e i s).val) (Spatial.component (extSupport w) u e i) 0 :=
      ((Spherical.Space.smooth w u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (point_deriv u e i) (by rw [point_zero])
    apply hw.unique
    apply (hv.sub (hd.mul_const (c t))).congr_of_eventuallyEq
    filter_upwards with a
    rw [extSupport,extend_dir,velocity _ F ht hz,Pi.sub_apply,hb,extSupport,extend_dir]
    rfl
  apply HasDerivAt.hasDerivWithinAt
  apply (distance_time_all u e hz hh).congr_deriv
  rw [← hb,velocity u F ht hz,full_contraction u B e hk hs,hx]
  change supp z t u * (V - supp z t u * c t) + _ = _
  have hsum (i) : Spatial.component B.s u e i * Spatial.component (extSupport w) u e i =
      V * (Spatial.component B.s u e i * (A i + (2-p) * (Spatial.component B.s u e i/B.s u.val))) +
      V * (Spatial.component B.s u e i * linearRatio (l+1) (B.radii u) (Newton.diagonal (tensorPath B u e i))) -
      c t * Spatial.component B.s u e i ^ 2 := by rw [hv]; ring
  simp only [hsum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,drift,he]
  ring

end GaussFlow.Contact
