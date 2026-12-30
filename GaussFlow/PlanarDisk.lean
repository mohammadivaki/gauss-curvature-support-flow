module

public import ChristoffelMinkowski.FamilyEstimates
public import ChristoffelMinkowski.NewtonCodazzi
public import RadiiFlow.Basic

/-!
# An off-center disk in Lemma 5.3

For the unweighted flow with p = 3 the speed at a translated unit disk is
1 / h. The derivatives of the widths in the two coordinate directions are
therefore different as soon as the center is displaced along the first axis.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace GaussFlow.Planar.Disk

def axis (i : Fin 2) : Sphere 1 :=
  ⟨EuclideanSpace.single i (1 : ℝ),by simp⟩

def offset : Ambient 1 := (1 / 2 : ℝ) • (axis 0).val

def initial (x : Ambient 1) := 1 + ⟪offset,x⟫

theorem positive (u : Sphere 1) : 0 < initial u.val := by
  have hd := real_inner_le_norm (-offset) u.val
  rw [inner_neg_left,norm_neg,offset,norm_smul,norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere,Real.norm_eq_abs,abs_of_pos (by norm_num)] at hd
  unfold initial offset
  linarith

theorem smooth : Newton.Smooth initial :=
  fun _ => contDiffAt_const.add (innerSL ℝ offset).contDiff.contDiffAt

theorem strict (u v : Sphere 1) (_ : ⟪u.val,v.val⟫ = 0) :
    0 < Newton.form initial u.val v.val v.val := by
  have hd : fderiv ℝ initial = fun _ => innerSL ℝ offset :=
    funext fun _ => ((innerSL ℝ offset).hasFDerivAt.const_add 1).fderiv
  rw [Newton.form,hd,fderiv_const_apply,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  change 0 < (0 : Ambient 1 →L[ℝ] Ambient 1 →L[ℝ] ℝ) v.val v.val +
    ((1 + ⟪offset,u.val⟫) - ⟪offset,u.val⟫) * 1 ^ 2
  simp

theorem density : HasDensity 1 (fun u : Sphere 1 => initial u.val) (fun _ => 1) := by
  have hi : (fun u : Sphere 1 => initial u.val) = (fun u => 1 - ⟪-offset,u.val⟫) := by
    funext u
    rw [initial,inner_neg_left,sub_neg_eq_add]
  rw [hi]
  intro u
  exact ⟨_,(principal_constant u (one_pos : (0:ℝ) < 1)).translate (-offset),
    by rw [sigma_const le_rfl,one_pow]⟩

def width (f : Profile 1) (u : Sphere 1) := f u + f (-u)

theorem unequal_widths {T : ℝ} (hT : 0 < T) {H S : ℝ → Profile 1}
    (hi : H 0 = fun u => initial u.val)
    (F : ExpandsOn 1 3 (fun _ => 1) (Icc 0 T) H S) :
    ∃ t ∈ Icc 0 T, width (H t) (axis 0) ≠ width (H t) (axis 1) := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have h := F 0 ht
  have hσ := h.1
  rw [hi] at hσ
  have he := hσ.unique density
  have hd (u : Sphere 1) : HasDerivWithinAt (fun t => H t u)
      (initial u.val)⁻¹ (Icc 0 T) 0 := by
    have d := (h.2 u).2
    rwa [RadiiFlow.speed,hi,he,one_mul,mul_one,show (2:ℝ)-3 = -1 by norm_num,
      Real.rpow_neg_one] at d
  have hw (u : Sphere 1) : HasDerivWithinAt (fun t => width (H t) u)
      ((1 + ⟪offset,u.val⟫)⁻¹ + (1 - ⟪offset,u.val⟫)⁻¹) (Icc 0 T) 0 := by
    have d := (hd u).add (hd (-u))
    have hu : initial (-u).val = 1 - ⟪offset,u.val⟫ := by
      change 1 + ⟪offset,-u.val⟫ = _
      rw [inner_neg_right,sub_eq_add_neg]
    rw [hu] at d
    exact d
  by_contra! h
  have hd' := (uniqueDiffOn_Icc hT 0 ht).eq_deriv _ (hw (axis 0))
    ((hw (axis 1)).congr_of_mem (fun t ht => h t ht) ht)
  have h₀ : ⟪offset,(axis 0).val⟫ = 1 / 2 := by
    rw [offset,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    ring
  have h₁ : ⟪offset,(axis 1).val⟫ = 0 := by
    rw [offset,real_inner_smul_left]
    simp [axis,EuclideanSpace.inner_single_left]
  rw [h₀,h₁] at hd'
  norm_num at hd'

end GaussFlow.Planar.Disk
