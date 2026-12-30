module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # The restriction of a power of the distance to a hypersurface, Lemma 9.1 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace GaussFlow.DistancePower

set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X X' : ℝ → E} {t : ℝ} {D : Set ℝ} {v Y e ν : E} {κ : ℝ}

theorem derivative (a : ℝ) (hX : HasDerivWithinAt X v D t) (hx : 0 < ‖X t‖) :
    HasDerivWithinAt (fun r => ‖X r‖ ^ a)
      (a * ‖X t‖ ^ (a-2) * ⟪X t,v⟫) D t := by
  have he (r : ℝ) (b : ℝ) : (‖X r‖^2)^b = ‖X r‖^(2*b) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  have hd := hX.norm_sq.rpow_const (p:=a/2) (Or.inl (pow_pos hx _).ne')
  simp only [he,show 2*(a/2) = a by ring,show 2*(a/2-1) = a-2 by ring] at hd
  exact hd.congr_deriv (by ring)

theorem derivative_at (a : ℝ) (hX : HasDerivAt X v t) (hx : 0 < ‖X t‖) :
    HasDerivAt (fun r => ‖X r‖ ^ a) (a * ‖X t‖ ^ (a-2) * ⟪X t,v⟫) t :=
  hasDerivWithinAt_univ.mp (derivative a hX.hasDerivWithinAt hx)

/-- The principal component of the Hessian is the second derivative on
any curve with unit initial tangent e and initial acceleration −κν. -/
theorem hessian (a : ℝ) (hY : 0 < ‖Y‖) (he : ‖e‖ = 1)
    (hx : X 0 = Y) (hv : X' 0 = e) (hX : ∀ᶠ s in 𝓝 0, HasDerivAt X (X' s) s)
    (hd : HasDerivAt X' (-κ • ν) 0) :
    deriv (deriv (fun s => ‖X s‖ ^ a)) 0 =
      a * ‖Y‖ ^ (a-2) * (1 - κ * ⟪Y,ν⟫) +
      a * (a-2) * ‖Y‖ ^ (a-4) * ⟪Y,e⟫^2 := by
  have h₀ : 0 < ‖X 0‖ := hx.symm ▸ hY
  have h₁ := hX.self_of_nhds
  have H := ((derivative_at (a-2) h₁ h₀).const_mul a).mul (h₁.inner ℝ hd)
  have heq : deriv (fun s => ‖X s‖ ^ a) =ᶠ[𝓝 0] fun s =>
      a * ‖X s‖ ^ (a-2) * ⟪X s,X' s⟫ := by
    filter_upwards [hX,h₁.continuousAt.norm.eventually (lt_mem_nhds h₀)] with s h h'
    exact (derivative_at a h h').deriv
  rw [heq.deriv_eq]
  refine H.deriv.trans ?_
  rw [hx,hv,real_inner_smul_right,real_inner_self_eq_norm_sq,
    he,show a-2-2 = a-4 by ring]
  ring

/-- A curve with the prescribed second order data in the ambient space. -/
def jet (Y e ν : E) (κ s : ℝ) := Y + s • e - (s^2/2*κ) • ν

theorem jet_hessian (a : ℝ) (hY : 0 < ‖Y‖) (he : ‖e‖ = 1) (ν : E) (κ : ℝ) :
    deriv (deriv (fun s => ‖jet Y e ν κ s‖ ^ a)) 0 =
      a * ‖Y‖ ^ (a-2) * (1 - κ * ⟪Y,ν⟫) +
      a * (a-2) * ‖Y‖ ^ (a-4) * ⟪Y,e⟫^2 := by
  let v (s : ℝ) := e - (s*κ) • ν
  refine hessian (X':=v) a hY he (by simp [jet]) (by simp [v]) ?_ ?_
  · refine Eventually.of_forall fun s => ?_
    have ht := hasDerivAt_id' s
    have H := ((ht.smul_const e).const_add Y).sub ((((ht.pow 2).div_const 2).mul_const κ).smul_const ν)
    apply H.congr_deriv
    simp only [one_smul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,v]
    rw [show 2*s/2 = s by ring]
  · have H := (((hasDerivAt_id' (0:ℝ)).mul_const κ).smul_const ν).const_sub e
    simpa [v] using H

/-- Contraction of the position Hessian with the cofactor matrix. -/
theorem contracted {n : ℕ} {κ C J X₂ : Fin n → ℝ} {a b d Θ h K : ℝ}
    (hK : 0 < K) (hκ : ∀ i, 0 < κ i) (hC : ∀ i, C i = K/κ i)
    (hJ : ∀ i, J i = a*b*(1 - κ i*h) + a*(a-2)*d*X₂ i) :
    a*b*(Θ/K*h) =
      Θ/K^2 * (∑ i, C i*J i) +
      ((n:ℝ)+1)*a*b*h*Θ/K - a*b*Θ/K^2 * (∑ i, C i) -
      a*(a-2)*d*Θ/K^2 * (∑ i, C i*X₂ i) := by
  have he : (∑ i, C i*J i) = a*b*(∑ i, C i) - n*(a*b*K*h) +
      a*(a-2)*d*(∑ i, C i*X₂ i) := by
    have hu : (n:ℝ)*(a*b*K*h) = ∑ _i : Fin n, a*b*K*h := by simp
    rw [hu,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hκ i
    rw [hC,hJ]
    field_simp
  rw [he]
  field_simp
  ring

/-- Differentiate V = φ h^(2-p)/K along a fixed material label. -/
theorem speed {φ h K : ℝ → ℝ} {p A B H Q : ℝ}
    (hh : 0 < h t) (hk : 0 < K t)
    (dφ : HasDerivWithinAt φ (-A) D t)
    (dh : HasDerivWithinAt h (φ t * (h t)^(2-p) / K t - B) D t)
    (dK : HasDerivWithinAt K (-H - φ t * (h t)^(2-p) / K t * Q) D t) :
    HasDerivWithinAt (fun r => φ r * h r ^ (2-p) / K r)
      (φ t * h t ^ (2-p) / K t ^ 2 * H +
        (φ t * h t ^ (2-p))^2 / K t ^ 3 * Q +
        φ t ^ 2 * (2-p) * h t ^ (3-2*p) / K t ^ 2 -
        φ t * (2-p) * h t ^ (1-p) / K t * B - h t ^ (2-p) / K t * A) D t := by
  apply ((dφ.mul (dh.rpow_const (p:=2-p) (Or.inl hh.ne'))).div dK hk.ne').congr_deriv
  rw [Pi.mul_apply,show 2-p-1 = 1-p by ring,show 3-2*p = (2-p)+(1-p) by ring,Real.rpow_add hh]
  field_simp
  ring

end GaussFlow.DistancePower
