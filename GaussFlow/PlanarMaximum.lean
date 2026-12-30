module

public import GaussFlow.PlanarDisk
public import RadiiFlow.EntropyCriticalCore
public import RadiiFlow.Normalization
public import UnifiedFlow.ImageMixed
public import UnifiedFlow.MomentMinimum

/-! # The unweighted functional at a disk

Minkowski's and Young's inequalities give the maximum of the functional
with p = 3 at a disk. We record the equality case for the shifted support.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Introduction
open RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Bounds UnifiedFlow.Image

namespace GaussFlow.Planar.Disk

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

def unit : ConvexBody (Ambient 1) := supportBody (unitSupport 1)
def weight : Profile 1 := fun _ => 1

theorem unit_profile : profile unit = weight :=
  funext (supportBody_sphere _ (unitSupport_strict 1))

theorem translated_profile :
    profile (offset +ᵥ unit) = fun u => initial u.val := by
  funext u
  change (offset +ᵥ unit : ConvexBody (Ambient 1)).innerSupportFun u.val = _
  rw [ConvexBody.innerSupportFun_vadd]
  change ⟪offset,u.val⟫ + profile unit u = _
  rw [unit_profile,initial,add_comm]
  rfl

private theorem scale_volume {v w m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (h : v * m ^ (-2 / 3 : ℝ) ≤ w * r ^ (-2 / 3 : ℝ)) :
    v ≤ ((m / r) ^ (3 : ℝ)⁻¹) ^ 2 * w := by
  rw [← Real.rpow_mul_natCast (div_pos hm hr).le,
    show (3:ℝ)⁻¹ * ((2:ℕ):ℝ) = 2/3 by norm_num,
    Real.div_rpow hm.le hr.le]
  have hv := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hm (2/3)).le
  rw [mul_assoc,← Real.rpow_add hm,show (-2:ℝ)/3+2/3 = 0 by ring,Real.rpow_zero,
    mul_one,show (-2:ℝ)/3 = -(2/3) by ring,Real.rpow_neg hr.le] at hv
  rw [div_eq_mul_inv]
  convert hv using 1
  ring

private theorem mean_width (K : ConvexBody (Ambient 1)) :
    mixed (dω 1) (profile K) weight = 2 * mix unit K := by
  rw [mix,unit,integral_areaMeasure _ (unitSupport_strict 1) le_rfl]
  change _ = 2 * (mixed (dω 1) (profile K) (bodyS 1 (unitSupport 1)) / ((1:ℕ)+1:ℝ))
  rw [unitSupport_density le_rfl]
  unfold weight
  norm_num
  ring

theorem weight_moment : moment (dω 1) weight 3 weight = mass (dω 1) weight := by
  simp [moment,mass,weight]

theorem maximum {K : ConvexBody (Ambient 1)}
    (hp : ∀ u, 0 < profile K u)
    (h : vol unit * mass (dω 1) weight ^ (-2 / 3 : ℝ) ≤
      vol K * moment (dω 1) weight 3 (profile K) ^ (-2 / 3 : ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ u, a * profile K u = 1 := by
  let _ : Nonempty (Sphere 1) := directions_nonempty _
  have hw : Continuous weight := continuous_const
  have hw₀ : ∀ u, 0 < weight u := fun _ => one_pos
  let a := scale (dω 1) weight 3 (profile K)
  have hc := profile_cont K
  have ha : 0 < a := scale_pos (dω 1) hw hw₀ hc hp _
  have hv : vol unit ≤ a ^ 2 * vol K := by
    unfold a scale
    rw [ite_eq_right (by norm_num : (3:ℝ) ≠ 0)]
    exact scale_volume (mass_pos _ hw hw₀) (moment_pos _ hw hw₀ hc hp _) h
  have hM : vol unit ≤ a * mix unit K := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
      (mul_nonneg ha.le (mix_nonneg unit K))
    rw [mul_pow]
    calc
      vol unit ^ 2 ≤ vol unit * (a ^ 2 * vol K) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hv (measureReal_nonneg)
      _ = a ^ 2 * (vol unit ^ 1 * vol K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (minkowski one_pos _ _) (sq_nonneg _)
  have hm : moment (dω 1) weight 3 weight =
      moment (dω 1) weight 3 (fun u => a * profile K u) :=
    weight_moment.trans (normalized_moment hw hw₀ hc hp (by norm_num : (3:ℝ) ≠ 0)).symm
  have hy := young_comparison (g := fun u => a * profile K u) hw hw₀ hw hw₀
    (continuous_const.mul hc)
    (fun u => mul_pos ha (hp u)) hw (by norm_num : (1:ℝ)<3) one_pos
    (by intro u; simp [weight]) hm
  have h₀ := mean_width unit
  rw [unit_profile,mix_self] at h₀
  have h₁ : mixed (dω 1) (fun u => a * profile K u) weight =
      a * mixed (dω 1) (profile K) weight := by
    unfold mixed
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  rw [mean_width] at h₁
  have he := hy.2 inferInstance (by rw [h₀,h₁]; linarith)
  exact ⟨a,ha,fun u => congrFun he.symm u⟩

end GaussFlow.Planar.Disk
