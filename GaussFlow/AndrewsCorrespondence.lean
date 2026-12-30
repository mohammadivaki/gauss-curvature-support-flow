module

public import GaussFlow.AndrewsCorrespondenceMinkowski
public import GaussFlow.AndrewsCorrespondenceIntegral

/-!
# Andrews' planar equations and (1.2)

The sign of the curvature speed changes at `p = 1`. Its angular radius,
multiplied by the signed constant, gives the time derivative of the
radius of the evolving curve. The initial first moment is precisely
the compatibility condition for reversing this calculation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped ContDiff

namespace GaussFlow.AndrewsCorrespondence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000


variable {T t p a : ℝ} {φ : ℝ → ℝ} {H V : ℝ → ℝ → ℝ}

def reconstructed (v₀ : ℝ → ℝ) (a : ℝ) (H : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  v₀ θ + a * ∫ s in (0:ℝ)..t, H s θ

theorem reconstructed_smooth (h : Smooth T H) (ht : t ∈ Ico 0 T)
    {v₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v₀) :
    ContDiff ℝ ∞ (reconstructed v₀ a H t) :=
  hv.add (contDiff_const.mul (h.accumulated_space ht))

theorem reconstructed_periodic (hp : ∀ t ∈ Ico 0 T, Function.Periodic (H t) (2 * π))
    (ht : t ∈ Ico 0 T) {v₀ : ℝ → ℝ} (hv : Function.Periodic v₀ (2 * π)) :
    Function.Periodic (reconstructed v₀ a H t) (2 * π) := by
  intro θ
  rw [reconstructed, reconstructed, hv θ]
  congr 2
  exact intervalIntegral.integral_congr (fun s hs =>
    hp s ⟨(uIcc_of_le ht.1 ▸ hs : s ∈ Icc 0 t).1,
          (uIcc_of_le ht.1 ▸ hs : s ∈ Icc 0 t).2.trans_lt ht.2⟩ θ)

theorem reconstructed_deriv (h : Smooth T H) (ht : t ∈ Ico 0 T)
    (v₀ : ℝ → ℝ) (a θ : ℝ) :
    HasDerivWithinAt (fun s => reconstructed v₀ a H s θ) (a * H t θ) (Ico 0 T) t :=
  ((h.accumulated_time ht θ).const_mul a).const_add _

theorem reconstructed_radius (h : Smooth T H) (ht : t ∈ Ico 0 T)
    {v₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v₀) (a θ : ℝ) :
    radius (reconstructed v₀ a H t) θ =
      radius v₀ θ + a * accumulated (fun s => radius (H s)) t θ := by
  have hc := h.accumulated_space ht
  have hd : deriv (reconstructed v₀ a H t) =
      fun x => deriv v₀ x + a * deriv (accumulated H t) x := by
    funext x
    exact (((hv.differentiable (by simp) x).hasDerivAt).add
      (((hc.differentiable (by simp) x).hasDerivAt).const_mul a)).deriv
  have hdd : deriv (deriv (reconstructed v₀ a H t)) θ =
      deriv (deriv v₀) θ + a * deriv (deriv (accumulated H t)) θ := by
    rw [hd]
    exact ((((contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp) θ).hasDerivAt).add
      ((((contDiff_infty_iff_deriv.mp hc).2.differentiable (by simp) θ).hasDerivAt).const_mul a)).deriv
  rw [← h.accumulated_radius ht θ, radius, hdd]
  change _ + (v₀ θ + a * accumulated H t θ) = _
  unfold radius
  ring

/-- Differentiating the radius in time can be justified by integrating the
speed first. This also applies at the initial time. -/
theorem radius_deriv (h : Smooth T H) (hV₀ : ContDiff ℝ ∞ (V 0))
    (hV : ∀ s ∈ Ico 0 T, ∀ θ,
      HasDerivWithinAt (fun τ => V τ θ) (a * H s θ) (Ico 0 T) s)
    (ht : t ∈ Ico 0 T) (θ : ℝ) :
    HasDerivWithinAt (fun τ => radius (V τ) θ) (a * radius (H t) θ) (Ico 0 T) t := by
  refine (((h.radii.accumulated_time ht θ).const_mul a).const_add (radius (V 0) θ)).congr_of_mem ?_ ht
  intro s hs
  have he : V s = reconstructed (V 0) a H s := funext fun x =>
    accumulated_difference h x (fun y hy => hV y hy x) hs
  rw [he]
  exact reconstructed_radius h hs hV₀ a θ

def transformed (p : ℝ) (φ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  speed p (φ θ) (radius (V t) θ)

theorem transformed_smooth (hφ : ∀ θ, 0 < φ θ) (hφs : ContDiff ℝ ∞ φ)
    (hV : Smooth T V) (hr : ∀ s ∈ Ico 0 T, ∀ θ, 0 < radius (V s) θ) :
    Smooth T (transformed p φ V) := by
  have hψ := hφs.rpow_const_of_ne (p := 1 / (p - 1)) (fun θ => (hφ θ).ne')
  have hrad := hV.radii
  unfold Smooth at *
  have hi := hrad.inv (fun z hz => (hr z.2 hz.2 z.1).ne')
  simp only [transformed, speed, ψ, one_div (radius _ _)]
  exact (hψ.comp contDiff_fst).contDiffOn.mul
    (hi.rpow_const_of_ne (fun z hz => inv_ne_zero (hr z.2 hz.2 z.1).ne'))

/-- For the shrinking and expanding equations the factor `a/(p-1)` is
positive. Taking `a = p-1` makes it equal to one. -/
theorem forward (hp : p ≠ 1) (hφ : ∀ θ, 0 < φ θ) (hφs : ContDiff ℝ ∞ φ)
    (hV : Smooth T V) (hr : ∀ s ∈ Ico 0 T, ∀ θ, 0 < radius (V s) θ)
    (hv : ∀ s ∈ Ico 0 T, ∀ θ, HasDerivWithinAt (fun τ => V τ θ)
      (a * transformed p φ V s θ) (Ico 0 T) s) (ht : t ∈ Ico 0 T) (θ : ℝ) :
    let H := transformed p φ V
    HasDerivWithinAt (fun s => H s θ)
      (a / (p - 1) * φ θ * H t θ ^ (2 - p) * radius (H t) θ) (Ico 0 T) t := by
  intro H
  have hh : ∀ s ∈ Ico 0 T, 0 < H s θ := by
    intro s hs
    exact mul_pos (Real.rpow_pos_of_pos (hφ θ) _)
      (Real.rpow_pos_of_pos (one_div_pos.mpr (hr s hs θ)) _)
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  apply (derivative_iff (H := fun s => H s θ) ht hp (hφ θ) hh).mp
  have he := radius_deriv (transformed_smooth hφ hφs hV hr) (hV.space h₀) hv ht θ
  exact he.congr_of_mem (fun s hs => R_speed hp (hφ θ) (hr s hs θ)) ht

theorem clock_pos (hp : p ≠ 1) :
    0 < (if p < 1 then (-1 : ℝ) else 1) / (p - 1) := by
  split_ifs with h
  · exact div_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr h)
  · exact div_pos one_pos (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hp.symm))

/-- The inverse construction starts with the planar Minkowski equation and
evolves its solution by the time integral of the speed. -/
theorem reversal (hp : p ≠ 1) (hφ : ∀ θ, 0 < φ θ) (hφs : ContDiff ℝ ∞ φ)
    (hφp : Function.Periodic φ (2 * π)) (hT : 0 < T)
    (h : Smooth T H) (hh : ∀ s ∈ Ico 0 T, ∀ θ, 0 < H s θ)
    (hper : ∀ s ∈ Ico 0 T, Function.Periodic (H s) (2 * π))
    (hflow : ∀ s ∈ Ico 0 T, ∀ θ, HasDerivWithinAt (fun τ => H τ θ)
      (φ θ * H s θ ^ (2 - p) * radius (H s) θ) (Ico 0 T) s)
    (hm : Moment (fun θ => R p (φ θ) (H 0 θ))) :
    let v₀ := initial (fun θ => R p (φ θ) (H 0 θ))
    let v := reconstructed v₀ (p - 1) H
    v 0 = v₀ ∧ ∀ s ∈ Ico 0 T,
      ContDiff ℝ ∞ (v s) ∧ Function.Periodic (v s) (2 * π) ∧
      ∀ θ, radius (v s) θ = R p (φ θ) (H s θ) ∧ 0 < radius (v s) θ ∧
        transformed p φ v s θ = H s θ ∧
        HasDerivWithinAt (fun τ => v τ θ) ((p - 1) * transformed p φ v s θ) (Ico 0 T) s := by
  intro v₀ v
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  let f (θ) := R p (φ θ) (H 0 θ)
  have hf : ContDiff ℝ ∞ f :=
    ((h.space h₀).rpow_const_of_ne fun θ => (hh _ h₀ θ).ne').div hφs (fun θ => (hφ θ).ne')
  have hfp : Function.Periodic f (2 * π) := by
    intro θ
    dsimp only [f]
    rw [hφp θ, hper _ h₀ θ]
  have hv : ContDiff ℝ ∞ v₀ := initial_smooth hf
  have hvp : Function.Periodic v₀ (2 * π) := initial_periodic hf.continuous hfp hm
  refine ⟨?_, fun s hs => ⟨reconstructed_smooth h hs hv,
    reconstructed_periodic hper hs hvp, fun θ => ?_⟩⟩
  · funext θ
    simp [v, reconstructed]
  · have hd (τ) (hτ : τ ∈ Ico 0 T) :=
      (flow_iff (H := H) hτ hp (hφ θ) (fun u hu => hh u hu θ)).mpr (hflow τ hτ θ)
    have he : radius (v s) θ = R p (φ θ) (H s θ) := by
      rw [show v s = reconstructed v₀ (p - 1) H s from rfl, reconstructed_radius h hs hv,
        show radius v₀ = f from initial_radius hf.continuous]
      exact (accumulated_difference h.radii θ hd hs).symm
    have hspeed : transformed p φ v s θ = H s θ := by
      rw [transformed, he]
      exact speed_R hp (hφ θ) (hh s hs θ)
    refine ⟨he, he.symm ▸ R_pos (hφ θ) (hh s hs θ), hspeed, ?_⟩
    rw [hspeed]
    exact reconstructed_deriv h hs v₀ (p - 1) θ

end GaussFlow.AndrewsCorrespondence
