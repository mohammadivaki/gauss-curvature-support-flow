module
public import GaussFlow.EntropyImage
public import UnifiedFlow.Vendor.PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
public import UnifiedFlow.WeakRegularity

/-!
# Remark 3.7

We apply the smooth Minkowski regularity theorem to the prescribed
density (3.2). The image is translated to put an interior point at
the origin for the gnomonic charts.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Entropy
open UnifiedFlow UnifiedFlow.Center UnifiedFlow.Bounds
open UnifiedFlow.Image (vol mix center)

namespace GaussFlow.Entropy

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {p a b δ r : ℝ} {K J : ConvexBody (Ambient n)}
    {φ : Profile n} {x y z : Ambient n}


open CurvatureImageIterations (PosContSphere mixedVolumeContext hasCurvatureFn_of_areaMeasure_eq)

/-- The regularity assertion in Remark 3.7 for both (3.1) and (3.2). -/
theorem remark_3_7 (hn : 0 < n) (hK : K.IsSmoothStrictlyConvex)
    {ψ : Ambient n → ℝ} (hψ : Newton.Smooth ψ) (hp : ∀ u : Sphere n, 0 < ψ u.val)
    (ha : Admissible p (fun u => ψ u.val) K) :
    (image p (fun u => ψ u.val) K).IsSmoothStrictlyConvex := by
  have hi := hK.isC2Plus.interior_nonempty (by rw [finrank_euclideanSpace_fin]; omega)
  let g : Profile n := fun u => ψ u.val
  let L := image p g K
  let M : ConvexBody (Ambient n) := (-point p g K) +ᵥ K
  have I : IsImage p g K L := image_spec hn hi hψ.cont hp ha
  have he (u : Sphere n) : M.innerSupportFun u.val = shifted p g K u := by
    rw [shifted,gap_eq]
    rfl
  have hm := hK.vadd (-point p g K)
  let c := coefficient p g K
  let w := fun x => c * M.innerSupportFun x ^ (p-1) / ψ x
  have hw (u : Sphere n) : w u.val = density p g K u := by
    simp only [w,he,density,c,g]
  have hw₀ (u : Sphere n) : 0 < w u.val := (hw u).symm ▸ density_pos hn hi hψ.cont hp ha u
  have hs (u : Sphere n) : ContDiffAt ℝ ∞ w u.val := by
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_eq_of_mem_sphere])
    have hd : ContDiffAt ℝ ∞ M.innerSupportFun u.val :=
      hm.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hu)
    have hpos : 0 < M.innerSupportFun u.val :=
      (shifted_pos hn hi hψ.cont hp ha u).trans_eq (he u).symm
    exact (contDiffAt_const.mul (hd.rpow_const_of_ne hpos.ne')).div (hψ u) (hp u).ne'
  obtain ⟨x,hx⟩ := I.full
  let T : ConvexBody (Ambient n) := (-x) +ᵥ L
  have ht : (0 : Ambient n) ∈ interior (T : Set (Ambient n)) := by
    unfold T
    rw [← CurvatureImageIterations.translate_eq_vadd]
    exact CurvatureImageIterations.hasOriginInInterior_translate_neg hx
  let f : PosContSphere (n+1) :=
    ⟨density p g K,density_cont hn hi hψ.cont hp ha,density_pos hn hi hψ.cont hp ha⟩
  have hf : (mixedVolumeContext (by omega : 2 ≤ n+1)).HasCurvatureFn T f := by
    apply hasCurvatureFn_of_areaMeasure_eq
    unfold T
    rw [ConvexBody.areaMeasure_vadd]
    exact I.area
  have hj : T.IsSmoothStrictlyConvex :=
    (WeakRegularity.weighted_regular (by omega : 2 ≤ n+1) (L := T) (p := 1) (w := w) ht hw₀ hs hf
      (fun u => by rw [sub_self,Real.rpow_zero,mul_one]; exact (hw u).symm)).1
  simpa only [T,← add_vadd,add_neg_cancel,zero_vadd] using hj.vadd x

end GaussFlow.Entropy
