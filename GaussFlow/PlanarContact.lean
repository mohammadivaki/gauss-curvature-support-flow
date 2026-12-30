module

public import GaussFlow.PlanarTrace
public import GaussFlow.PlanarJet

/-! # Lemmas 9.1 and 9.2 in Gauss map coordinates

All quantities have the same meaning as in §9, with R = |F|² and V the
normal speed. At a first contact of |F|^(n+2-p) − λV with zero, the logarithm
of V / |F|^(n+2-p) has a minimum. Its evolution is unchanged by normalization.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Parabolic RadiiFlow.Estimates.Spatial

namespace GaussFlow.Planar

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

theorem single_radius (r : Fin 1 → ℝ) : sigma 1 r = r 0 := by
  have he : r = fun _ => r 0 := funext fun i => congrArg r (Subsingleton.elim i 0)
  exact (congrArg (sigma 1) he).trans ((sigma_const (le_refl 1) (r 0)).trans (pow_one _))

private theorem single_ratio {r : Fin 1 → ℝ} (hr : ∀ i, 0 < r i) (v : Fin 1 → ℝ) :
    linearRatio 1 r v = v 0 * (r 0)⁻¹ := by
  have he : v = (v 0 * (r 0)⁻¹) • r := by
    funext i
    rw [Subsingleton.elim i 0,Pi.smul_apply,smul_eq_mul,mul_assoc,inv_mul_cancel₀ (hr 0).ne',mul_one]
  conv_lhs => rw [he,linearRatio_mul,normalized_euler (k:=0) le_rfl hr]
  norm_num

def test {X : Type*} (p : ℝ) (V R : ℝ × X → ℝ) (q : ℝ × X) :=
  Real.log (V q) - (3-p)/2 * Real.log (R q/2)

/-- The first-contact calculation of pp. 2159–2161 in the Gauss map
parametrization. The terms involving the normalization η cancel. -/
theorem first_contact {X : Type*} {p t h η G γ ρ M L : ℝ} {x : X} {r : Fin 1 → ℝ}
    {V R : ℝ × X → ℝ} {c : Fin 1 → ℝ → X} {u g U W : Fin 1 → ℝ}
    (hr : ∀ i, 0 < r i) (hh : 0 < h) (hV₀ : 0 < V (t,x))
    (hγ : 0 < γ) (hρ : 0 < ρ) (hR₀ : ρ^2 = R (t,x))
    (hb : h/ρ ∈ Icc γ 1) (hg : |g 0| ≤ ρ) (hL : |L| ≤ M)
    (hG : G = g 0*(L+(2-p)*(g 0/h))) (hs : r 0/ρ ≤ (threshold γ M p)⁻¹)
    (hV : DirectionsAt c x (fun y => V (t,y)) u U)
    (hR : DirectionsAt c x (fun y => R (t,y)/2) (fun i => r i*g i) W)
    (hm : MinAt (test p V R) t x)
    (hdV : Dt V t x
      (V (t,x)*linearRatio 1 r U + (2-p)*V (t,x)^2/h +
        V (t,x)^2*linearRatio 1 r 1 - (2+((1:ℕ):ℝ)-p)*η*V (t,x)))
    (hdR : HasDerivWithinAt (fun s => R (s,x)/2)
      (V (t,x)*linearRatio 1 r W +
        (((1:ℕ):ℝ)+1)*h*V (t,x) - η*R (t,x) + V (t,x)*G -
        V (t,x)*linearRatio 1 r (fun i => (r i)^2)) (Iio t) t) :
    ∃ d, Dt (test p V R) t x d ∧ 0 ≤ d := by
  have hpos := (pow_pos hρ 2).trans_eq hR₀
  have hc (y) : 1*Real.log (V (t,x)) - ((3-p)/2)*Real.log (R (t,x)/2) ≤
      1*Real.log (V (t,y)) - ((3-p)/2)*Real.log (R (t,y)/2) := by
    simpa only [one_mul,test] using hm y
  obtain ⟨he,h₂⟩ := (hV.log hV₀).contact (hR.log (half_pos hpos)) hc 0
  rw [one_mul] at he h₂
  rw [he] at h₂
  have hcrit := reaction hγ hρ hb hg hL (hr 0) hs hR₀ hG
  unfold Dt at hdV
  have hd := (hdV.log hV₀.ne').sub ((hdR.log (half_pos hpos).ne').const_mul ((3-p)/2))
  refine ⟨_,hd,?_⟩
  simp only [single_ratio hr,Pi.one_apply,one_mul,Nat.cast_one,
    show (2:ℝ)+1=3 by norm_num,show (1:ℝ)+1=2 by norm_num]
  exact derivative_nonneg hV₀ hpos (hr 0) hh h₂ hcrit

end GaussFlow.Planar

namespace GaussFlow

open UnifiedFlow.Ivaki

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

/-- At first contact the highest order term has the correct sign in
higher dimensions. For a curve we retain the term with coefficient
(3-p)(1-p) and use the absolute value estimate on p. 2161. -/
private theorem contact {X : Type*} {l : ℕ} {p t h η G γ ρ M : ℝ} {x : X}
    {r L : Fin (l+1) → ℝ} {V R : ℝ × X → ℝ}
    {c : Fin (l+1) → ℝ → X} {u g U W : Fin (l+1) → ℝ}
    (hp : l+1 = 1 ∨ p ≤ ((l+1:ℕ):ℝ)+1)
    (hr : ∀ i, 0 < r i) (hh : 0 < h) (hV₀ : 0 < V (t,x))
    (hγ : 0 < γ) (hρ : 0 < ρ) (hR₀ : ρ^2 = R (t,x))
    (hb : h/ρ ∈ Icc γ 1) (hg : ∀ i, |g i| ≤ ρ) (hL : ∀ i, |L i| ≤ M)
    (hG : G = ∑ i, g i * (L i + (2-p)*(g i/h)))
    (hs : sigma (l+1) r / ρ^(l+1) < Contact.cut γ M p (l+1))
    (hV : DirectionsAt c x (fun y => V (t,y)) u U)
    (hR : DirectionsAt c x (fun y => R (t,y)/2) (fun i => r i*g i) W)
    (hm : MinAt (ivakiTest p (l+1:ℕ) V R) t x)
    (hdV : Dt V t x
      (V (t,x)*linearRatio (l+1) r U + (2-p)*V (t,x)^2/h +
        V (t,x)^2*linearRatio (l+1) r 1 - (2+((l+1:ℕ):ℝ)-p)*η*V (t,x)))
    (hdR : HasDerivWithinAt (fun s => R (s,x)/2)
      (V (t,x)*linearRatio (l+1) r W +
        (((l+1:ℕ):ℝ)+1)*h*V (t,x) - η*R (t,x) + V (t,x)*G -
        V (t,x)*linearRatio (l+1) r (fun i => (r i)^2)) (Iio t) t) :
    ∃ d, Dt (ivakiTest p (l+1:ℕ) V R) t x d ∧ 0 ≤ d := by
  rcases hp with he | hp
  · have hl : l = 0 := by omega
    subst l
    have hs' := hs.le.trans (min_le_left _ _)
    rw [Planar.single_radius,pow_one] at hs'
    rw [Fin.sum_univ_one] at hG
    have htest : ivakiTest p ((0+1:ℕ):ℝ) V R = Planar.test p V R := by
      funext y
      norm_num [ivakiTest,Planar.test]
    rw [htest] at hm ⊢
    exact Planar.first_contact hr hh hV₀ hγ hρ hR₀ hb (hg 0) (hL 0) hG hs' hV hR hm hdV hdR
  have hg' (i) : g i ^ 2 ≤ R (t,x) := by
    simpa only [sq_abs,hR₀] using pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
  obtain ⟨d,hd,hlo⟩ := first_contact le_rfl hr hh hp hV₀ ((pow_pos hρ 2).trans_eq hR₀)
    hg' hV hR hm hdV hdR
  refine ⟨d,hd,le_trans (mul_nonneg hV₀.le ?_) hlo⟩
  have hk : 0 < ((l+1 : ℕ):ℝ) := by positivity
  apply Contact.reaction hγ hρ hk hp hb hR₀ (Contact.drift_upper hγ hρ hb hg hL hG)
  by_contra! hsmall
  have ha := Contact.bound_pos hγ M p hk
  have hl := density_of_trace hr (div_pos ha hρ) hsmall
  exact (hs.trans_le (min_le_right _ _)).not_ge
    (Contact.density_large (Nat.succ_pos l) ha hρ hl)

variable {n : ℕ} {γ M p : ℝ} {D : Set ℝ} {z : ℝ → Spherical.Space n} {φ : Profile n}

/-- In Gauss map coordinates ρ = |F|. -/
def radius (z : ℝ → Spherical.Space n) (t : ℝ) (u : Sphere n) :=
  Real.sqrt (distanceSq z (t,u))

theorem radius_pos {t : ℝ} {u : Sphere n} (hh : 0 < supp z t u) : 0 < radius z t u := by
  apply Real.sqrt_pos.mpr
  unfold distanceSq
  positivity

theorem radius_sq {t : ℝ} {u : Sphere n} (hh : 0 < supp z t u) :
    radius z t u ^ 2 = distanceSq z (t,u) := by
  exact Real.sq_sqrt ((Real.sqrt_pos.mp (radius_pos hh)).le)

theorem support_le_radius {t : ℝ} {u : Sphere n} (hh : 0 < supp z t u) :
    supp z t u ≤ radius z t u := by
  apply le_of_sq_le_sq _ (radius_pos hh).le
  rw [radius_sq hh]
  unfold distanceSq
  exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

private def initial_test (p : ℝ) (φ : Profile n) (y : Spherical.Space n) (u : Sphere n) :=
  let Z : ℝ → Spherical.Space n := fun _ => y
  ivakiTest p n (speedOn p φ (supp Z) (dens n Z)) (distanceSq Z) (0,u)

/-- Lemma 9.2 for p ≤ n+1 and all p in the plane. We choose λ before the time interval
and the solution. Only γ, p, φ and the initial body enter the choice. -/
theorem lemma_9_2_equation (hn : 0 < n) (hp : n = 1 ∨ p ≤ (n:ℝ)+1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hφ : Continuous φ)
    (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ M) (y : Spherical.Space n) :
    ∃ Λ > (0:ℝ), ∀ {D : Set ℝ} {z : ℝ → Spherical.Space n},
      Convex ℝ D → 0 ∈ D → (∀ t ∈ D, 0 < t → t ∈ interior D) →
      ContinuousOn z D → DifferentiableOn ℝ z (interior D) → z 0 = y →
      ∀ {c : ℝ → ℝ}, Entropy.FlowOn D φ p (supp z) (dens n z) c →
      (∀ s ∈ D, HasDensity n (supp z s) (dens n z s)) →
      ∀ t ∈ D, 0 ≤ t → (∀ s ∈ Icc 0 t, ∀ u, γ * radius z s u ≤ supp z s u) → ∀ u,
        (radius z t u) ^ (2+(n:ℝ)-p) < Λ * speedOn p φ (supp z) (dens n z) (t,u) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let _ : Nonempty (Sphere (l+1:ℕ)) := directions_nonempty _
  obtain ⟨q,_,hq,_,hw⟩ := weight_bounds (2-p) hγ hγ₁ hφ hφ₀
  let J := Real.log (q * Contact.cut γ M p (l+1:ℕ)) + (2+((l+1:ℕ):ℝ)-p)/2 * Real.log 2
  let I := min (⨅ u, initial_test p φ y u) J
  refine ⟨Real.exp (1-I+(2+((l+1:ℕ):ℝ)-p)/2*Real.log 2), Real.exp_pos _, ?_⟩
  intro D z hD h₀ hi hc hd hy c HE hf
  subst y
  have hR := distance_continuous hc HE.posh
  let V := speedOn p φ (supp z) (dens (l+1:ℕ) z)
  have hv : ContinuousOn V (D ×ˢ univ) :=
    ((hφ.comp continuous_snd).continuousOn.mul (HE.conth.rpow_const
      (fun x hx => Or.inl (HE.posh _ hx.1 x.2).ne'))).mul HE.contσ
  have hv₀ (x) (hx : x ∈ D ×ˢ (univ : Set (Directions (l+1:ℕ)))) : 0 < V x :=
    mul_pos (mul_pos (hφ₀ _) (Real.rpow_pos_of_pos (HE.posh _ hx.1 x.2) _))
      ((hf _ hx.1).pos le_rfl _)
  let χ := ivakiTest p (l+1:ℕ) V (distanceSq z)
  have hχ : ContinuousOn χ (D ×ˢ univ) := by
    refine (hv.log (fun x hx => (hv₀ x hx).ne')).sub
      (continuousOn_const.mul ((hR.div_const 2).log ?_))
    intro x hx
    exact (half_pos (Real.sqrt_pos.mp (radius_pos (HE.posh _ hx.1 x.2)))).ne'
  have hχ₀ : Continuous (initial_test p φ (z 0)) :=
    hχ.comp_continuous (continuous_const.prodMk continuous_id) (fun u => ⟨h₀,mem_univ _⟩)
  have hb : ∀ u, I ≤ χ (0,u) := fun u =>
    (min_le_left _ _).trans (ciInf_le (isCompact_range hχ₀).bddBelow u)
  intro T hdt hT₀ hh w
  have hI := hD.ordConnected.out h₀ hdt
  have hpo := HE.posh T hdt w
  refine Contact.barrier_log (2+((l+1:ℕ):ℝ)-p) (hv₀ _ ⟨hdt,mem_univ w⟩) (radius_pos hpo) (radius_sq hpo) ?_
  change I ≤ χ (T,w)
  suffices hhχ : ∀ x ∈ slab (Sphere (l+1:ℕ)) T, I ≤ χ x from
    hhχ (T,w) ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  apply lower_barrier (hχ.mono (prod_mono_left hI)) hb
  intro t ht u hu hsml
  have hdt := hI (show t ∈ Icc 0 T from ⟨ht.1.le,ht.2⟩)
  have ht' := hi t hdt ht.1
  obtain ⟨B,hs',hb',hσ⟩ := Contact.frame (hf t hdt) (HE.posh t hdt)
  let e := Spherical.Newton.basis B u
  choose L hL hL' using fun i => hφ₁ u (axis u e i) (perp u e i)
  have hz := (hd.differentiableAt (isOpen_interior.mem_nhds ht')).hasDerivAt
  have hpos := HE.posh t hdt
  have hρ := radius_pos (hpos u)
  have hR' := radius_sq (hpos u)
  have hvt : 0 < V (t,u) := hv₀ _ ⟨hdt,mem_univ u⟩
  have hg (i) : |component B.s u e i| ≤ radius z t u := by
    apply le_of_sq_le_sq _ hρ.le
    rw [sq_abs,hR',distance_eq e hb' (hpos u)]
    exact (Finset.single_le_sum (f:=fun i => (component B.s u e i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hbar : supp z t u / radius z t u ∈ Icc γ 1 :=
    ⟨(le_div_iff₀ hρ).mpr (hh t ⟨ht.1.le,ht.2⟩ u),
     (div_le_one hρ).mpr (support_le_radius (hpos u))⟩
  have hr := Contact.density_small hn hγ hq (hpos u) ((hf t hdt).pos le_rfl u)
    hρ hR' hvt (φ:=φ u) (p:=p) rfl (hw u _ hbar).1 (M:=M) (hsml.trans_le (min_le_right _ _))
  rw [← hσ u] at hr
  have hG : drift u B e p L =
      ∑ i, component B.s u e i * (L i + (2-p)*(component B.s u e i/supp z t u)) := by
    have H : B.s u.val = supp z t u := by rw [hb']; exact extend_dir _ _
    rw [drift,H]
  have hpr := principal_basis u B
  obtain ⟨_,hV⟩ := Contact.speed_jet u B HE ht' hz
  exact contact hp (hs' u) (hpos u) hvt hγ hρ hR' hbar hg hL' hG hr hV
    (full_distance_jet u B e hb' hpos hpr) hu
    (Contact.speed_time u B HE ht' hz le_rfl hb' hs' hσ)
    (Contact.distance_time u B HE ht' hz le_rfl hb' hs' hσ e hpr hL)

/-- Lemma 9.2 for p ≤ n+1 and all p in the plane. We choose λ before the time interval
and the solution. Only γ, p, φ and the initial body enter the choice. -/
theorem lemma_9_2_normalized (hn : 0 < n) (hp : n = 1 ∨ p ≤ (n:ℝ)+1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hφ : Continuous φ)
    (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ M) (y : Spherical.Space n) :
    ∃ Λ > (0:ℝ), ∀ {D : Set ℝ} {z : ℝ → Spherical.Space n},
      Convex ℝ D → 0 ∈ D → (∀ t ∈ D, 0 < t → t ∈ interior D) →
      ContinuousOn z D → DifferentiableOn ℝ z (interior D) → z 0 = y →
      NormalizedOn n p φ D (supp z) (dens n z) →
      ∀ t ∈ D, 0 ≤ t → (∀ s ∈ Icc 0 t, ∀ u, γ * radius z s u ≤ supp z s u) → ∀ u,
        (radius z t u) ^ (2+(n:ℝ)-p) < Λ * speedOn p φ (supp z) (dens n z) (t,u) := by
  obtain ⟨Λ,hΛ,h⟩ := lemma_9_2_equation hn hp hγ hγ₁ hφ hφ₀ hφ₁ y
  refine ⟨Λ,hΛ,?_⟩
  intro D z hD h₀ hi hc hd hy hf
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  exact h hD h₀ hi hc hd hy (Entropy.flow_of_normalized hn le_rfl hφ hφ₀ hs hf)
    (fun s ht => (hf s ht).1)

end GaussFlow
