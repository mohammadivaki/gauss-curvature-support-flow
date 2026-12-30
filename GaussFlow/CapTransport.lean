module

public import GaussFlow.CapScale
public import GaussFlow.EntropyImage

/-! # The unweighted entropy under translations and dilations

The area measures in Definition 3.5 determine the image up to translation.
For the volume ratios in §10 this suffices.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy (moment logMoment mass)
open UnifiedFlow.Center (gap gap_cont)
open UnifiedFlow.Bounds (profile)
open UnifiedFlow.Image (vol vol_pos interior_translate)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p r : ℝ} {K J : ConvexBody (Ambient n)}

theorem one_mass (n : ℕ) : mass (dω n) (fun _ => 1) = ((n:ℝ)+1) * omega n := by
  simp only [mass,div_one,integral_const,smul_eq_mul,mul_one]
  change (CurvatureImageIterations.sphereMeasure (n+1)).real univ = _
  rw [CurvatureImageIterations.sphereMeasure_real_univ (Nat.succ_pos n), Nat.cast_succ]
  rfl

theorem one_point (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    IsPoint p (fun _ => 1) K (point p (fun _ => 1) K) :=
  point_spec hn hi continuous_const (fun _ => one_pos) (Admissible.of_one hp K)

theorem one_image (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    IsImage p (fun _ => 1) K (image p (fun _ => 1) K) :=
  image_spec hn hi continuous_const (fun _ => one_pos) (Admissible.of_one hp K)

theorem point_vadd (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (x : Ambient n) :
    point p (fun _ => 1) (x +ᵥ K) = x + point p (fun _ => 1) K := by
  have H := one_point hn hp hi
  have hg : gap (x +ᵥ K) (x + point p (fun _ => 1) K) = gap K (point p (fun _ => 1) K) := by
    funext u
    rw [gap,profile,ConvexBody.innerSupportFun_vadd,inner_add_left,gap,profile]
    ring
  apply point_eq hp continuous_const (fun _ => one_pos)
  exact ⟨interior_of_gap (by rw [hg]; exact H.pos), by rw [hg]; exact H.2⟩

theorem shifted_vadd (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (x : Ambient n) : shifted p (fun _ => 1) (x +ᵥ K) = shifted p (fun _ => 1) K := by
  rw [shifted, point_vadd hn hp hi,shifted]
  funext u
  rw [gap,profile,ConvexBody.innerSupportFun_vadd,inner_add_left,gap,profile]
  ring

theorem B_vadd (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (x : Ambient n) : B p (fun _ => 1) (x +ᵥ K) = B p (fun _ => 1) K := by
  have I := one_image hn hp hi
  have I' := one_image hn hp (interior_translate hi x)
  have he : vol (image p (fun _ => 1) (x +ᵥ K)) = vol (image p (fun _ => 1) K) := by
    apply vol_eq_of_area hn I.full I'.full
    rw [I.area,I'.area]
    simp only [density,coefficient,shifted_vadd hn hp hi,cap_vol_vadd]
  simp only [B,A,shifted_vadd hn hp hi,cap_vol_vadd,he]

theorem point_smul (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hr : 0 < r) : point p (fun _ => 1) (r • K) = r • point p (fun _ => 1) K := by
  have H := one_point hn hp hi
  let f := gap K (point p (fun _ => 1) K)
  have hg : gap (r • K) (r • point p (fun _ => 1) K) = fun u => r * f u := by
    funext u
    simp only [f,gap,profile,ConvexBody.innerSupportFun_smul hr.le,real_inner_smul_left,mul_sub]
  apply point_eq hp continuous_const (fun _ => one_pos)
  refine ⟨interior_of_gap (by rw [hg]; exact fun u => mul_pos hr (H.pos u)), ?_⟩
  rw [hg]
  intro v
  have he (u : Sphere n) : ⟪u.val,v⟫ * ((r*f u) ^ (p-1) / 1) =
      r ^ (p-1) * (⟪u.val,v⟫ * (f u ^ (p-1) / 1)) := by
    rw [Real.mul_rpow hr.le (H.pos u).le]; ring
  simp_rw [he,integral_const_mul]
  exact mul_eq_zero_of_right _ (H.2 v)

theorem shifted_smul (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hr : 0 < r) :
    shifted p (fun _ => 1) (r • K) = fun u => r * shifted p (fun _ => 1) K u := by
  funext u
  simp only [shifted, point_smul hn hp hi hr,gap,profile,
    ConvexBody.innerSupportFun_smul hr.le,real_inner_smul_left,mul_sub]

theorem A_smul (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hr : 0 < r) : A p (fun _ => 1) (r • K) = A p (fun _ => 1) K := by
  have hpos : ∀ u, 0 < shifted p (fun _ => 1) K u := (one_point hn hp hi).pos
  simp only [A,cap_vol_smul hr,shifted_smul hn hp hi hr]
  split_ifs with h
  · rw [RadiiFlow.Entropy.logMoment_mul continuous_const (fun _ => one_pos)
      (shifted_cont _ _ _) hpos hr,one_mass]
    exact scale_log n (omega_pos n) _ _ hr
  rw [RadiiFlow.Entropy.moment_mul hpos p hr]
  exact scale_power n (shifted_moment_pos hn hi continuous_const (fun _ => one_pos)
    (Admissible.of_one hp K)) _ h hr

theorem density_smul (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hr : 0 < r) (u : Sphere n) :
    density p (fun _ => 1) (r • K) u = r ^ n * density p (fun _ => 1) K u := by
  have hpos : ∀ u, 0 < shifted p (fun _ => 1) K u := (one_point hn hp hi).pos
  simp only [density,coefficient,cap_vol_smul hr,shifted_smul hn hp hi hr,
    RadiiFlow.Entropy.moment_mul hpos p hr,div_one]
  exact density_scale_factor n (shifted_moment_pos hn hi continuous_const (fun _ => one_pos)
    (Admissible.of_one hp K)) (hpos u) _ p hr

theorem image_volume_smul (hn : 0 < n) (hp : p ≠ 1)
    (hi : (interior (K : Set (Ambient n))).Nonempty) (hr : 0 < r) :
    vol (image p (fun _ => 1) (r • K)) = r^(n+1)*vol (image p (fun _ => 1) K) := by
  have I := one_image hn hp hi
  have I' := one_image hn hp (cap_interior_smul hi hr)
  rw [← cap_vol_smul hr]
  apply vol_eq_of_area hn (cap_interior_smul I.full hr) I'.full
  rw [I'.area, area_dilate hr I.area]
  simp only [density_smul hn hp hi hr]

theorem B_smul (hn : 0 < n) (hp : p ≠ 1) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hr : 0 < r) : B p (fun _ => 1) (r • K) = B p (fun _ => 1) K := by
  rw [B,B,A_smul hn hp hi hr,cap_vol_smul hr,image_volume_smul hn hp hi hr,
    mul_div_mul_left _ _ (pow_pos hr _).ne']

end GaussFlow.Entropy
