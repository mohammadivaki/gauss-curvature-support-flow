module

public import GaussFlow.HolderIterate
public import GaussFlow.HolderTaylor

/-! # The quadratic estimate with the prescribed Hölder exponent -/

@[expose] public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal Real RealInnerProductSpace
open PaperLib.MongeAmpere
namespace GaussFlow.Holder

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private theorem rescale {F : ChartSpace m → ℝ} {M t ρ α c l U : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (h : Near F c l U ρ M α (2/ρ*t)) :
    ∃ (a : ℝ) (b : E) (A : E →L[ℝ] E),
      (∀ v w : E, ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ) ∧ ∀ y : E, ‖y‖ ≤ t →
        |F y - (a + ⟪b,y⟫_ℝ + (1/2:ℝ)*⟪A y,y⟫_ℝ)| ≤
          M*(2/ρ)^(2+α)*t^(2+α) := by
  let r := 2/ρ*t
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨a,b,A,hA,hq⟩ := h
  refine ⟨r^2*a,r • b,A,hA.symm,?_⟩
  intro y hy
  let z := r⁻¹ • y
  have hz : z ∈ Metric.ball (0:E) ρ := by
    rw [mem_ball_zero_iff,show z = r⁻¹ • y from rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_lt_iff₀ hr]
    rw [show r * ρ = 2*t by unfold r; field_simp]
    linarith
  have he : F y - (r^2*a + ⟪r • b,y⟫_ℝ + (1/2:ℝ)*⟪A y,y⟫_ℝ) =
      r^2*(F (r • z) / r^2 - (a + ⟪b,z⟫_ℝ + (1/2:ℝ)*⟪A z,z⟫_ℝ)) := by
    rw [show r • z = y by unfold z; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]]
    simp only [z,map_smul,real_inner_smul_left,real_inner_smul_right]
    field_simp
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg r)]
  apply (mul_le_mul_of_nonneg_left (hq z hz) (sq_nonneg r)).trans_eq
  rw [mul_assoc M,← Real.mul_rpow (by positivity) ht.le,Real.rpow_add hr,Real.rpow_two]
  change r^2*(M*r^α) = M*(r^2*r^α)
  ring

/-- The comparison solutions have the same determinant at all scales
about x. Taylor expansion relative to the preceding quadratic gives
the error of order 2 + α required in the interior regularity theorem. -/
theorem approximation {u f : E → ℝ} {x₀ : E} {R L lam₀ Λ₀ c₀ : ℝ} {α Kf : ℝ≥0}
    (ha : 0 < α) (ha1 : α < 1) (hR : 0 < R) (hL : 0 < L)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hMA : TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    (hf_lip4 : HolderOnWith Kf α f (Metric.closedBall x₀ (4*R)))
    (hf_bounds : ∀ z ∈ Metric.closedBall x₀ (4 * R), lam₀ ≤ f z ∧ f z ≤ Λ₀)
    (hquad_low' : ∀ x ∈ Metric.ball x₀ (2 * R), ∀ z ∈ Metric.ball x (2 * R),
      c₀ * ‖z - x‖ ^ 2 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ)
    (hquad_up : ∀ x z : E, u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ (L/2)*‖z-x‖^2) :
    ∃ t_star C_q : ℝ, 0 < t_star ∧ 0 < C_q ∧
      ∀ x ∈ Metric.ball x₀ R, ∀ t : ℝ, 0 < t → t ≤ t_star →
      ∃ (a : ℝ) (b : E) (A : E →L[ℝ] E),
        (∀ v w : E, ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ) ∧ ∀ y : E, ‖y‖ ≤ t →
        |(u (x+y) - u x - ⟪∇ u x,y⟫_ℝ) -
          (a + ⟪b,y⟫_ℝ + (1/2:ℝ)*⟪A y,y⟫_ℝ)| ≤ C_q * t^(2+(α:ℝ)) := by
  obtain ⟨ρ,l,U,C₃,C,r₀,hρ,hρ',hl,hU,hC₃,hC,hr₀,hmodel⟩ :=
    compare_at_radii ha hR hL hlam₀ hc₀ hu_conv hu_cd hMA hf_lip4 hf_bounds hquad_low' hquad_up
  obtain ⟨β,hαβ,hβ⟩ := exists_between ha1
  obtain ⟨H,hH,hT⟩ := schauder_taylor m hρ hρ' hl hU hC₃ (ha.trans hαβ) hβ
  have htaylor : Taylor m ρ l U C₃ H (β:ℝ) := by
    intro w a b A D c hD hw hA hnear
    exact hT hD hw.smooth hA.symm hA.pos (fun z hz => (hw.det z hz).trans hA.det.symm)
      hw.bounds hw.third hnear
  have ha' : 0 < (α:ℝ) := by exact_mod_cast ha
  have hβ' : (α:ℝ) < β := by exact_mod_cast hαβ
  obtain ⟨s,hs,hs',hsq⟩ := small_power (sub_pos.mpr hβ') (by norm_num : (0:ℝ) < 1/2)
    (show 0 < 1/(4*H) by positivity)
  let M := max C (max (2*C/s^(2+(α:ℝ))) ((L+U)/(s*r₀)^(α:ℝ)))
  have hM : C ≤ M := le_max_left _ _
  have hM' := hC.trans_le hM
  refine ⟨r₀/(2/ρ),M*(2/ρ)^(2+(α:ℝ)),by positivity,by positivity,?_⟩
  intro x hx t ht ht'
  let F : E → ℝ := fun y => u (x+y)-u x-⟪∇ u x,y⟫_ℝ
  have hF : ∀ y, 0 ≤ F y ∧ F y ≤ L/2*‖y‖^2 := by
    intro y
    have hh := inner_grad_le_sub_of_convex hu_conv (hu_cd.differentiable one_ne_zero x)
      (y := x+y)
    simp only [add_sub_cancel_left] at hh
    exact ⟨sub_nonneg.mpr hh,by simpa only [add_sub_cancel_left] using hquad_up x (x+y)⟩
  have hr : 2/ρ*t ≤ r₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ht'
  exact rescale (F:=F) ht hρ (all_scales hρ hρ' hl hU ha' (ha'.trans hβ')
    hC hH hM hs hs' hr₀ hL hsq ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) htaylor hF (hmodel x hx)
    _ (by positivity) hr)

end GaussFlow.Holder
