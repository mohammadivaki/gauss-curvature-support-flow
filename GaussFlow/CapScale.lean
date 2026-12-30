module

public import UnifiedFlow.ImagePassage
public import UnifiedFlow.ImageExistence
public import RadiiFlow.Entropy

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Image (vol)

namespace GaussFlow.Entropy

variable {n : ℕ} {K J : ConvexBody (Ambient n)} {r p : ℝ}

theorem cap_vol_vadd (x : Ambient n) (K : ConvexBody (Ambient n)) :
    vol (x +ᵥ K) = vol K := by
  rw [← CurvatureImageIterations.translate_eq_vadd]
  exact CurvatureImageIterations.vol_translate K x

theorem cap_vol_smul (hr : 0 < r) (K : ConvexBody (Ambient n)) :
    vol (r • K) = r ^ (n + 1) * vol K :=
  CurvatureImageIterations.vol_smul_of_nonneg hr.le K

theorem cap_interior_smul (hi : (interior (K : Set (Ambient n))).Nonempty) (hr : 0 < r) :
    (interior ((r • K : ConvexBody (Ambient n)) : Set (Ambient n))).Nonempty := by
  rw [ConvexBody.coe_smul,interior_smul₀ hr.ne']
  exact hi.image _

theorem vol_eq_of_area (hn : 0 < n) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (hj : (interior (J : Set (Ambient n))).Nonempty)
    (he : ConvexBody.areaMeasure n K = ConvexBody.areaMeasure n J) : vol J = vol K := by
  obtain ⟨x,hx⟩ := ConvexBody.exists_vadd_eq_of_areaMeasure_eq
    (by omega : 2 ≤ n + 1) hi hj he
  rw [← hx,cap_vol_vadd]

theorem area_dilate {f : Profile n} (hr : 0 < r)
    (h : ConvexBody.areaMeasure n K = (dω n).withDensity (fun u => ENNReal.ofReal (f u))) :
    ConvexBody.areaMeasure n (r • K) =
      (dω n).withDensity (fun u => ENNReal.ofReal (r ^ n * f u)) := by
  have he : ConvexBody.areaMeasure n (r • K) =
      ENNReal.ofReal (r ^ n) • ConvexBody.areaMeasure n K :=
    UnifiedFlow.Image.areaMeasure_top_smul (Nat.succ_pos n) hr.le K
  rw [he,h,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext u
  exact (ENNReal.ofReal_mul (pow_nonneg hr.le n) (q := f u)).symm

theorem density_scale_factor (n : ℕ) {M h : ℝ} (hM : 0 < M) (hh : 0 < h) (V p : ℝ) (hr : 0 < r) :
    ((n:ℝ)+1) * (r^(n+1)*V) / (r^p*M) * (r*h)^(p-1) =
      r^n * (((n:ℝ)+1) * V / M * h^(p-1)) := by
  rw [Real.mul_rpow hr.le hh.le,Real.rpow_sub_one hr.ne',pow_succ]
  have := Real.rpow_pos_of_pos hr p
  field_simp

theorem scale_power (n : ℕ) {M : ℝ} (hM : 0 < M) (V : ℝ) (hp : p ≠ 0) (hr : 0 < r) :
    r^(n+1)*V * (r^p*M)^(-((n:ℝ)+1)/p) = V * M^(-((n:ℝ)+1)/p) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hM.le,← Real.rpow_mul hr.le,
    show p*(-((n:ℝ)+1)/p) = -((n:ℝ)+1) by field_simp,
    Real.rpow_neg hr.le,← Nat.cast_one (R:=ℝ),← Nat.cast_add,Real.rpow_natCast]
  field_simp

theorem scale_log (n : ℕ) {w : ℝ} (hw : 0 < w) (V L : ℝ) (hr : 0 < r) :
    r^(n+1)*V * Real.exp (-(Real.log r * (((n:ℝ)+1)*w) + L) / w) =
      V * Real.exp (-L/w) := by
  have he : -(Real.log r * (((n:ℝ)+1)*w) + L) / w = -((n:ℝ)+1)*Real.log r + -L/w := by
    field_simp
    ring
  rw [he, Real.exp_add,neg_mul,Real.exp_neg,mul_comm _ (log r),← Real.rpow_def_of_pos hr,
    ← Nat.cast_one (R:=ℝ),← Nat.cast_add,Real.rpow_natCast]
  field_simp

end GaussFlow.Entropy
