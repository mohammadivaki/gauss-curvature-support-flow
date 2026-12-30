import GaussFlow.Harnack
import GaussFlow.TracePhysical
import GaussFlow.TsoPolar
import RadiiFlow.MaximalMotion

/-!
# Uniform curvature bounds after a prescribed support increase

We apply the integrated Harnack estimate between b/8 and b/4 and
the monotonicity of the weighted speed on [b/4,b]. The polar
curvature identity then yields the lower bound for the determinant.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


variable {n : ℕ} {D : Set ℝ} {a A b r R t : ℝ} (P : Polar.Family n D)

theorem speed_eq (t : ℝ) (u : Directions n) :
    speed P t ((P.B t).dir u) =
      P.h t u ^ (n + 2) * P.star t ((P.B t).dir u) * P.S t u := by
  let v := (P.B t).dir u
  have he : (P.density t v)⁻¹ =
      P.h t u ^ (n + 2) * P.star t v ^ (n + 2) * P.S t u := by
    have hu := (P.B t).inverse_density v
    rw [show (P.B t).dual.dir v = u from (P.B t).dir_dual u] at hu
    exact hu
  have hh : 0 < P.star t v := (P.B t).dual.h_pos v
  change (P.star t v ^ (n + 1) * P.density t v)⁻¹ = _
  rw [mul_inv,he,pow_succ (P.star t v) (n+1)]
  unfold v at *
  field_simp

theorem support_loss (ha : 0 < a) (hlt : a < A)
    (hu : ∀ u, P.h (b/8) u ≤ a) (hl : ∀ u, A ≤ P.h (b/4) u) (u : Directions n) :
    a⁻¹ - A⁻¹ ≤ P.star (b/8) u - P.star (b/4) u := by
  apply sub_le_sub
  · rw [Polar.Family.star,Polar.Body.h_dual]
    exact inv_anti₀ ((P.B (b/8)).r_pos u)
      ((Radial.radius_le_support _ u).trans (hu u))
  · have he := hl ((P.B (b/4)).dual.dir u)
    change A ≤ (P.B (b/4)).h _ at he
    rw [Polar.Body.h_dir'] at he
    have hh := inv_anti₀ (ha.trans hlt) he
    rw [inv_inv] at hh
    exact ((P.B (b/4)).dual.h_le_X u).trans hh

theorem persistent_speed (ha : 0 < a) (hlt : a < A) (hb : 0 < b)
    (hD : Lifetime D) (hf : ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S)
    (hI : Icc 0 b ⊆ D) (hu : ∀ u, P.h (b/8) u ≤ a)
    (hl : ∀ u, A ≤ P.h (b/4) u) (ht : t ∈ Icc (b/4) b) (u : Directions n) :
    (a⁻¹ - A⁻¹) / b ≤ speed P t u := by
  have hb' : 0 < b/4 := by positivity
  have hint : Ioc 0 b ⊆ interior D :=
    fun s hs => Polar.interior_time hD.window (hI (Ioc_subset_Icc_self hs)) hs.1
  have hd := integrated P hf hb' ((Ioc_subset_Ioc_right (show b/4 ≤ b by linarith)).trans hint) u
  rw [show b/4/2 = b/8 by ring] at hd
  have he := (div_le_iff₀ hb').mp
    ((div_le_div_of_nonneg_right (support_loss P ha hlt hu hl u) hb'.le).trans hd)
  have he' := monotonicity P hf hint u ⟨hb',ht.1.trans ht.2⟩
    ⟨hb'.trans_le ht.1,ht.2⟩ ht.1
  have hp : t ^ alpha n ≤ (b/4)^alpha n * 4 := by
    have hg := Real.rpow_le_rpow (hb'.trans_le ht.1).le
      (show t ≤ (b/4)*4 by linarith [ht.2]) (alpha_nonneg n)
    rw [Real.mul_rpow hb'.le (by norm_num)] at hg
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hb'.le _))
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (alpha_lt_one n).le).trans_eq (Real.rpow_one _)
  have h : speed P (b/4) u ≤ 4 * speed P t u := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hb' (alpha n))
    rw [← mul_assoc]
    exact he'.trans (mul_le_mul_of_nonneg_right hp (speed_pos P t u).le)
  rw [div_le_iff₀ hb]
  change a⁻¹ - A⁻¹ ≤ speed P (b/4) u * (b/4) at he
  linarith only [he,mul_le_mul_of_nonneg_right h hb.le]

theorem density_bounds (hn : 0 < n) (hr : 0 < r) (hR : 0 < R)
    (hb : 0 < b) (ha : 0 < a) (hlt : a < A) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ {D : Set ℝ} (P : Polar.Family n D),
      Lifetime D → ExpandsOn n (Critical.index n) (Critical.one n) D P.h P.S →
      Icc 0 b ⊆ D → (∀ t ∈ Icc 0 b, ∀ u, P.h t u ∈ Icc r R) →
      (∀ u, P.h (b/8) u ≤ a) → (∀ u, A ≤ P.h (b/4) u) →
      ∀ t ∈ Icc (b/4) b, ∀ u, P.S t u ∈ Icc d M := by
  let f := fun _ : Ambient n => (1:ℝ)
  have hs : Newton.Smooth f := fun _ => contDiffAt_const
  have hp : ∀ u : Sphere n, 0 < f u.val := fun _ => zero_lt_one
  obtain ⟨Y,hY,Z,hZ,h⟩ := Polar.density_estimates hn (Critical.index n) hs hp hr hR
  let d := ((a⁻¹ - A⁻¹) / b) / (R^(n+2) * r⁻¹)
  have hd : 0 < d := by
    have := sub_pos.mpr (inv_strictAnti₀ ha hlt)
    unfold d
    positivity
  let e := -(n:ℝ)/(n+1)
  have h₀ : 0 < b/4 := by positivity
  refine ⟨d,Y + Z * (b/4)^e,hd,by positivity,?_⟩
  intro D P hD hf hI hh hu hl t ht u
  have ht' := h₀.trans_le ht.1
  have htD := hI (show t ∈ Icc 0 b from ⟨ht'.le,ht.2⟩)
  constructor
  · have hq := persistent_speed P ha hlt hb hD hf hI hu hl ht ((P.B t).dir u)
    rw [speed_eq] at hq
    have ht₀ := hh t ⟨ht'.le,ht.2⟩
    have hv := ((P.B t).polar_bounds hr ht₀ ((P.B t).dir u)).2
    have h₁ := pow_le_pow_left₀ (hr.trans_le (ht₀ u).1).le (ht₀ u).2 (n+2)
    unfold d
    rw [div_le_iff₀ (by positivity : 0 < R^(n+2)*r⁻¹),mul_comm]
    exact hq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ (hv.1.trans hv.2) ((P.B t).dual.h_pos _).le (by positivity))
      ((P.B t).S_pos u).le)
  · obtain ⟨V,_,hV⟩ := P.initial_bound hD.window hs hp hf
    obtain ⟨_,_,hh'⟩ := h V
    have hh'' := (hh' P hD.window hf hV t htD
      (fun s hst => hh s ⟨hst.1,hst.2.trans ht.2⟩) u).2 ht'
    refine hh''.trans ?_
    have he : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h₀ ht.1 he) hZ.le)

end GaussFlow.Harnack

