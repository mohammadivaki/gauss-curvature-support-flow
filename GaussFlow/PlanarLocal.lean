module

public import GaussFlow.PlanarPhysical
public import RadiiFlow.Path

/-! # Lemma 9.2 for a local solution of (1.2)

The time interval can be arbitrarily short. The constant depends only on
the initial support function, the angle bound, the exponent and the weight.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Parabolic RadiiFlow.Estimates.Spatial

namespace GaussFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p γ t : ℝ} {z : ℝ → Spherical.Space n} {u : Directions n}

/-- The radius in Gauss map coordinates is the length of the position vector. -/
theorem radius_eq_norm (hh : 0 < supp z t u) :
    radius z t u = ‖LabelFlow.inverseGauss (extSupport (z t)) u.val‖ := by
  let v := Newton.grad (extSupport (z t)) u
  have he : (toDual ℝ (Ambient n)).symm (fderiv ℝ (extSupport (z t)) u.val) -
      fderiv ℝ (extSupport (z t)) u.val u.val • u.val = v.val := by
    apply (toDual ℝ (Ambient n)).injective
    rw [map_sub,LinearIsometryEquiv.apply_symm_apply,map_smul,Spatial.euler,
      show v = _ from rfl,embedded_grad,Spherical.Space.first_apply]
    rfl
  have hperp : ⟪u.val,v.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop
  apply (sq_eq_sq₀ (radius_pos hh).le (norm_nonneg _)).mp
  rw [radius_sq hh,LabelFlow.inverseGauss,he,norm_add_sq_real,real_inner_smul_left,hperp,
    norm_smul,norm_eq_of_mem_sphere,Real.norm_eq_abs,mul_one,sq_abs,
    distanceSq,gradients,norm_gradient]
  have hv : ‖v.val‖ = ‖v‖ := rfl
  rw [hv,show extSupport (z t) u.val = _ from extend_dir _ _]
  change supp z t u ^ 2 * (1 + (‖v‖ / supp z t u)^2) =
    (supp z t u)^2 + 2 * (supp z t u * 0) + ‖v‖^2
  field_simp
  ring

private theorem density_eq (hn : 0 < n) {S : Profile n}
    (h : HasDensity n (supp z t) S) : dens n z t = S := by
  let A := Spherical.Space.model n n hn
  have hp := Entropy.prescribed_density h le_rfl
  have he := A.prescribed (z t) _ hp
  have hb : 0 < (n.choose n : ℝ) := by simp
  funext u
  change A.P (z t) u / (n.choose n : ℝ) = S u
  rw [congrFun he u,mul_div_cancel_left₀ _ hb.ne']

/-- The first-contact estimate for every classical support-function solution
on [0,T), with no extension or long-time estimate assumed. -/
theorem lemma_9_2_local (hn : 0 < n) (hp : n = 1 ∨ p ≤ (n:ℝ)+1)
    (hγ : 0 < γ) (hγ₁ : γ < 1)
    {φ : Ambient n → ℝ} (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (y : Spherical.Space n) :
    ∃ Λ > (0:ℝ), ∀ {T : ℝ} {H : ℝ → C(Sphere n,ℝ)} {S : ℝ → Profile n}, 0 < T →
      Entropy.SmoothPath (Ico 0 T) (fun s => H s) →
      ExpandsOn n p (restrictSphere φ) (Ico 0 T) (fun s => H s) S →
      H 0 = Spherical.Space.S n y →
      ∀ t₀ ∈ Ico 0 T, (∀ t ∈ Icc 0 t₀, ∀ u : Directions n,
        γ * ‖LabelFlow.inverseGauss (extend (H t)) u.val‖ ≤ H t u) →
      ∀ t ∈ Icc 0 t₀, ∀ u : Directions n,
        ‖LabelFlow.inverseGauss (extend (H t)) u.val‖^(2+(n:ℝ)-p) -
          Λ * (φ u.val * H t u ^ (2-p) * S t u) < 0 := by
  obtain ⟨f,hf⟩ := datum_lift hφ
  have hfpos (u) : 0 < Spherical.Space.S n f u := by rw [hf]; exact hφ₀ u
  obtain ⟨M,hM⟩ := gradient_bounded hfpos
  have hl := gradient_to_log hfpos hM
  rw [hf] at hl
  obtain ⟨Λ,hΛ,hχ⟩ := lemma_9_2_equation hn hp hγ hγ₁.le hφ.cont hφ₀ hl y
  refine ⟨Λ,hΛ,?_⟩
  rintro T H S hT ⟨z,hc,hd,hz⟩ F hy t₀ ht₀ hh t ht u
  have hs (r) (hr : r ∈ Ico 0 T) : Spherical.Space.S n (z r) = H r :=
    ContinuousMap.ext (congrFun (hz r hr))
  have hσ (r) (hr : r ∈ Ico 0 T) : HasDensity n (supp z r) (S r) := by
    rw [supp,hs r hr]
    exact (F r hr).1
  have E : ExpandsOn n p (restrictSphere φ) (Ico 0 T) (supp z) (dens n z) := by
    intro r hr
    rw [density_eq hn (hσ r hr)]
    refine ⟨hσ r hr,?_⟩
    intro v
    have H' := (F r hr).2 v
    rw [supp,hs r hr]
    exact ⟨H'.1,H'.2.congr_of_mem (fun s h => congrFun (hz s h) v) hr⟩
  have ha : Entropy.SmoothPath (Ico 0 T) (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have he : z 0 = y := Spherical.Space.injective n ((hs _ h₀).trans hy)
  have he' (s) (h : s ∈ Icc 0 t₀) : s ∈ Ico 0 T := ⟨h.1,h.2.trans_lt ht₀.2⟩
  have hdt := he' t ht
  have hbar (s) (h : s ∈ Icc 0 t) (v : Sphere n) : γ * radius z s v ≤ supp z s v := by
    have h' : s ∈ Icc 0 t₀ := ⟨h.1,h.2.trans ht.2⟩
    rw [radius_eq_norm ((E s (he' s h')).2 v).1,extSupport,supp,hs _ (he' s h')]
    exact hh s h' v
  have h := hχ (convex_Ico _ _) h₀ (fun s hs h => by rw [interior_Ico]; exact ⟨h,hs.2⟩)
    hc hd he (Entropy.flow_of_expanding hn le_rfl hφ.cont hφ₀ ha E)
    (fun s hs => (E s hs).1) t hdt ht.1 hbar u
  rw [radius_eq_norm ((E t hdt).2 u).1,extSupport,speedOn,density_eq hn (hσ t hdt),
    supp,hs t hdt] at h
  exact sub_neg.mpr h

end GaussFlow
