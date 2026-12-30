module

public import GaussFlow.ContractCharts
public import UnifiedFlow.WeakRescaleBody
public import CurvatureImageIterations.ConvexGeometry.VolumeAndBlaschke
public import CurvatureImageIterations.ConvexGeometry.SupportFunction

/-! # Dilation, polarity and the volume normalization -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology ConvexBody InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open UnifiedFlow.Polar UnifiedFlow

namespace GaussFlow.Contract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} (A : Polar.Body n) {a : ℝ} (ha : 0 < a)

def scaled : Polar.Body n where
  K := a • A.K
  dim := A.dim
  inside := CurvatureImageIterations.hasOriginInInterior_smul ha A.inside
  smooth := A.smooth.smul ha

theorem scaled_value (z : Ambient n) :
    (scaled A ha).K.innerSupportFun z = a * A.K.innerSupportFun z := by
  change (a • A.K).innerSupportFun z = _
  rw [innerSupportFun_eq_supportFun_toDual,supportFun_smul_eq_mul_of_nonneg ha.le,
    ← innerSupportFun_eq_supportFun_toDual]

theorem scaled_support :
    support (scaled A ha).K = a • support A.K := by
  ext u
  exact scaled_value A ha u.val

theorem scaled_dual :
    (scaled A ha).dual.K = (scaled A.dual (inv_pos.mpr ha)).K := by
  ext x
  change x ∈ (scaled A ha).K.polarBody _ ↔ x ∈ a⁻¹ • A.dual.K
  have he : x ∈ a⁻¹ • A.dual.K ↔ a • x ∈ A.dual.K := by
    rw [← SetLike.mem_coe,ConvexBody.coe_smul]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [smul_inv_smul₀ ha.ne']
    · exact fun h => ⟨a • x,h,inv_smul_smul₀ ha.ne' _⟩
  rw [he]
  change x ∈ (scaled A ha).K.polarBody _ ↔ a • x ∈ A.K.polarBody _
  rw [mem_polarBody,mem_polarBody,← innerSupportFun_le_iff,← innerSupportFun_le_iff,
    scaled_value A ha,innerSupportFun_smul_of_nonneg _ _ ha.le]

theorem volume_pos : 0 < V (support A.K) := WeakRescale.volume_pos A.inside

theorem scaled_volume :
    V (support (scaled A ha).K) = a^(n+1)*V (support A.K) := by
  change V (WeakRescale.sh _) = a^(n+1)*V (WeakRescale.sh _)
  rw [WeakRescale.volume_eq,WeakRescale.volume_eq]
  exact CurvatureImageIterations.vol_smul_of_nonneg ha.le A.K

theorem scaled_normalized :
    normalized (support (scaled A ha).K) = normalized (support A.K) := by
  have hd : dilation (support (scaled A ha).K) * a = dilation (support A.K) := by
    refine pow_left_inj₀ (mul_nonneg (dilation_pos (volume_pos _)).le ha.le)
      (dilation_pos (volume_pos _)).le (Nat.succ_ne_zero n) |>.mp ?_
    apply mul_right_cancel₀ (volume_pos A).ne'
    rw [mul_pow,mul_assoc,← scaled_volume A ha,dilation_pow (volume_pos _),dilation_pow (volume_pos _)]
  rw [normalized,normalized,scaled_support,smul_smul]
  rw [scaled_support] at hd
  rw [hd]

def normed : Polar.Body n := scaled A (dilation_pos (volume_pos A))

theorem normed_support : support (normed A).K = normalized (support A.K) :=
  scaled_support A _

theorem normed_volume : V (support (normed A).K) = UnifiedFlow.ball n :=
  (scaled_volume A _).trans (dilation_pow (volume_pos A))

theorem normed_dual :
    normalized (support (normed A).dual.K) = normalized (support A.dual.K) := by
  rw [normed,scaled_dual,scaled_normalized]

end GaussFlow.Contract
