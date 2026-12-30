import GaussFlow.HarnackScalar

/-!
# The second time variation of the speed at a contact point

We fix a frame that diagonalizes the matrix of principal radii
at contact. By Hadamard's inequality, the logarithm of the product
of the diagonal entries minus the logarithm of the determinant
has a local minimum at contact. We differentiate twice in time
with the frame fixed.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow UnifiedFlow
namespace GaussFlow.Harnack

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


open Real
variable {n : ℕ} {t : ℝ} {h w y : ℝ → ℝ} {a b : Fin n → ℝ → ℝ}

def variation (h w : ℝ → ℝ) (a : Fin n → ℝ → ℝ) (s : ℝ) :=
  log (w s) + ((n:ℝ)+1) * log (h s) + ∑ i, log (a i s)

theorem at_minimum
    (hm : IsLocalMin (variation h w a) t) (hQ : y t / w t < 0)
    (ht : ∀ᶠ s in 𝓝 t, 0 < h s ∧ w s < 0 ∧ HasDerivAt h (w s) s ∧
      HasDerivAt w (y s) s ∧ ∀ i, 0 < a i s ∧ HasDerivAt (a i) (b i s) s)
    (hy : DifferentiableAt ℝ y t)
    (hu : ∀ i, ∃ d : ℝ, HasDerivAt (b i) d t ∧ d ≤ (y t / w t) * b i t) :
    ∃ V, HasDerivAt (fun s => y s / w s) V t ∧ (y t / w t)^2 ≤ alpha n * V := by
  let Q := y t / w t
  let X := w t / h t
  let Y (i) := b i t / a i t
  let d (s : ℝ) := y s / w s + ((n:ℝ)+1)*(w s / h s) + ∑ i, b i s / a i s
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt (variation h w a) (d s) s := by
    filter_upwards [ht] with s hs
    obtain ⟨hp,hw,hh,hy,hb⟩ := hs
    exact ((hy.log hw.ne).add ((hh.log hp.ne').const_mul _)).add
      (HasDerivAt.fun_sum fun i _ => (hb i).2.log (hb i).1.ne')
  obtain ⟨hp,hw,hh,hy',hb⟩ := ht.self_of_nhds
  have hq : ∃ V : ℝ, HasDerivAt (fun s => y s / w s) V t :=
    ⟨_,hy.hasDerivAt.div hy' hw.ne⟩
  obtain ⟨V,hV⟩ := hq
  obtain ⟨c,hc,hx⟩ := log_derivative hh hy'
    hp ((div_mul_cancel₀ (y t) hw.ne).symm.le) (show X = _ from rfl)
  have he (i) : ∃ z, HasDerivAt (fun s => b i s / a i s) z t ∧ z ≤ Q * Y i - (Y i)^2 := by
    obtain ⟨v,hv,hv'⟩ := hu i
    exact log_derivative (hb i).2 hv (hb i).1 hv' rfl
  choose z hz hz' using he
  have hdd : HasDerivAt d (V + ((n:ℝ)+1)*c + ∑ i, z i) t :=
    (hV.add (hc.const_mul _)).add (HasDerivAt.fun_sum fun i _ => hz i)
  obtain ⟨h₁,h₂⟩ := second_nonneg hm hd hdd
  change Q + ((n:ℝ)+1)*X + ∑ i, Y i = 0 at h₁
  refine ⟨V,hV,reaction hQ (div_neg_of_neg_of_pos hw hp) h₁ ?_⟩
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz' i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hx (show 0 ≤ (n:ℝ)+1 by positivity)
  have h₅ := congrArg (fun r : ℝ => Q * r) h₁
  change c ≤ Q * X - X^2 at hx
  change ((n:ℝ)+1)*c ≤ ((n:ℝ)+1)*(Q * X - X^2) at h₄
  linarith only [h₂,h₃,h₄,h₅]

end GaussFlow.Harnack

