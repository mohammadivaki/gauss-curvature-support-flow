module

public import RadiiFlow.RegularitySchauder

/-!
# Interior regularity for the expanding equation (1.2)

Adapted from M. N. Ivaki's principal-radii-flow,
commit 25ea6b2d6869943f7e200769886fa7480110c152, in particular
RegularityCoordinates, RegularityAnnulus, RegularityTime,
RegularitySpatial, RegularityJet, RegularitySetting and RegularitySchauder.
We use the original time variable. In the equation for the homogeneous
support the drift coefficient is zero. The same interior estimates
then apply with constants independent of the initial derivatives.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.SpatialSchauder
open ChristoffelMinkowski.Spherical.Newton

namespace RadiiFlow.Regularity.Expanding

variable {n k : ℕ} {p t s r b τ d α A D L : ℝ} {φ : Ambient n → ℝ} {x y : Ambient n}
    {I J : Set ℝ} {B : ℝ → Body n}

set_option maxHeartbeats 1300000

def drift : ℝ → ℝ := fun _ => 0

def Equation (I : Set ℝ) (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (B : ℝ → Body n) : Prop :=
  ExpandsOn k p (profile φ) I (fun t => Entropy.bodyH (B t)) (fun t => Entropy.bodyS k (B t))

theorem Equation.evolves (H : Equation I k p φ B) (hI : IsOpen I) (hkn : k ≤ n)
    (ht : t ∈ I) (hB : (B t).Strict) (hx : x ≠ 0) :
    deriv (cone B x) t = F k p (datum k p φ) (cone B) x t - drift t * cone B x t := by
  let u : Directions n := ⟨_,unit_mem hx⟩
  have hd := (((H t ht).2 u).2.hasDerivAt (hI.mem_nhds ht)).const_mul ‖x‖
  have he : cone B x = fun s => ‖x‖ * Entropy.bodyH (B s) u := rfl
  rw [he,hd.deriv,speed_eq hkn hB hx u rfl]
  simp [drift,profile]

structure Family (I : Set ℝ) (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (r b : ℝ)
    (B : ℝ → Body n) : Prop where
  domain : IsOpen I
  smooth : ∀ z ∈ tube n ×ˢ I, ContDiffAt ℝ ∞ (uncurry (cone B)) z
  bounds : ∀ t ∈ I, Pinched (B t) r b
  expanding : Equation I k p φ B

theorem coordinates (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) :
    ∃ m M₀ : ℝ, 0 < m ∧ m ≤ M₀ ∧ ∀ {I B}, Family I k p φ r b B →
      Solution (tube n ×ˢ I) k p (datum k p φ) (drift) (cone B) m M₀
        (matrixSet n k r b) ∧ FirstBounds (tube n ×ˢ I) (cone B) (datum k p φ) M₀ := by
  obtain ⟨a,A,ha,hA⟩ := datum_bounds hkn p hφ hφ₀
  let M₀ := max A (2*b)
  have h₁ : A ≤ M₀ := le_max_left _ _
  have h₃ : 2*b ≤ M₀ := le_max_right _ _
  have h₄ : b ≤ M₀ := (show b ≤ 2*b by linarith).trans h₃
  refine ⟨min a (r/2),M₀,lt_min ha (half_pos hr),
    (min_le_right _ _).trans ((show r/2 ≤ b by linarith).trans h₄),?_⟩
  intro I B H
  refine ⟨⟨(tube_open n).prod H.domain,H.smooth,fun z hz =>
    datum_smooth hkn p hφ (tube_ne hz.1),?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro z hz
    exact Icc_subset_Icc (min_le_left _ _) h₁ (hA z.1 hz.1).1
  · intro z hz
    exact Icc_subset_Icc (min_le_right _ _) h₃ ((H.bounds _ hz.2).cone_bounds hr hz.1)
  · exact fun z hz => (H.bounds _ hz.2).member hr k hz.1
  · exact fun _ _ => by simpa [drift] using (hr.trans_le (hb.trans h₄)).le
  · exact fun z hz => H.expanding.evolves H.domain hkn hz.2 ((H.bounds _ hz.2).strict hr)
      (tube_ne hz.1)
  · exact fun z hz => (hA z.1 hz.1).2.trans h₁
  · exact fun z hz => ((H.bounds _ hz.2).gradient hr hz.1).trans h₄

theorem time_lip (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) :
    ∃ A ≥ 0, ∀ {I B}, Family I k p φ r b B → ∀ {t s : ℝ}, uIcc t s ⊆ I → ∀ x ∈ collar n,
      ‖Cone.support (B t) x - Cone.support (B s) x‖ ≤ A * |t-s| := by
  obtain ⟨m,M₀,hm,hM,hc⟩ := coordinates hkn p hφ hφ₀ hr hb
  obtain ⟨_,_,a,b',_,_,ha,hb',h⟩ := parabolic_equation hk (Nat.le_succ_of_le hkn)
    (matrixSet_compact n k r b) (matrixSet_strict hkn hr) hm M₀ p
  have hp := hm.trans_le hM
  have hp' := ha.trans_le hb'
  refine ⟨b'+M₀*M₀,by positivity,?_⟩
  intro I B H t s ht x hx
  have hu := (hc H).1
  have hi (z) (hz : z ∈ uIcc t s) : (x,z) ∈ tube n ×ˢ I := ⟨collar_tube n hx,ht hz⟩
  rw [Real.norm_eq_abs]
  refine abs_val_sub_time_le (f := cone B x) (fun z hz =>
    (smooth_line (H.smooth _ (hi z hz))).differentiableAt (by simp)) ?_
  intro z hz
  have hd := hu.evolves (x,z) (hi z hz)
  have he := (h hu).2.bounded _ (hi z hz)
  have h₁ := hu.supports _ (hi z hz)
  rw [hd]
  refine (abs_sub _ _).trans (add_le_add he ?_)
  rw [abs_mul,abs_of_pos (hm.trans_le h₁.1)]
  exact mul_le_mul (hu.drift _ (hi z hz)) h₁.2 (hm.le.trans h₁.1) hp.le

theorem spatial_holder (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧ ∃ C ≥ 0, ∃ D ≥ 0,
    ∀ {I J B}, Family I k p φ r b B → (∀ t ∈ J, Icc (t-τ) t ⊆ I) →
      ChristoffelMinkowski.Parabolic.Holder (strip n ×ˢ J) β C (F k p (datum k p φ) (cone B)) ∧
      ∀ t ∈ J, ∀ x ∈ collar n, ∀ y ∈ collar n,
        dist (iteratedFDeriv ℝ 2 (Cone.support (B t)) y)
          (iteratedFDeriv ℝ 2 (Cone.support (B t)) x) ≤ D * dist y x ^ α := by
  obtain ⟨m,M₀,hm,hM,hc⟩ := coordinates hkn p hφ hφ₀ hr hb
  obtain ⟨L,hL,h⟩ := interior_estimate hk (Nat.le_succ_of_le hkn)
    (matrixSet_compact n k r b) (matrixSet_strict hkn hr) hm hM p
  obtain ⟨ρ,hρ,hroom⟩ := strip_room n hL hτ
  obtain ⟨β,hβ,α,hα,hαβ,h'⟩ := h ρ hρ
  obtain ⟨C,hC,D,hD,he⟩ := h' (1/8) (by constructor <;> norm_num)
  let A := (n:ℝ) * (2*b)
  refine ⟨β,hβ,α,hα,hαβ,C,hC,max D ((A+A) / ((1/8:ℝ) ^ α)),
    hD.trans (le_max_left _ _),?_⟩
  intro I J B H hi
  have hj : J ⊆ I := fun t ht => hi t ht (right_mem_Icc.mpr (sub_le_self _ hτ.le))
  obtain ⟨h₁,h₂⟩ := hc H
  obtain ⟨hF,hspace⟩ := he h₁ h₂ (prod_mono (strip_sub n) hj) (hroom hi)
  refine ⟨hF,fun t ht x hx y hy => ?_⟩
  have hnon := Real.rpow_nonneg (dist_nonneg (x := y) (y := x)) α
  rcases le_total (dist y x) (1/8:ℝ) with hsmall | hlarge
  · have hs := hspace x t (fun z hz => ⟨ball_strip hx hz,ht⟩) y (mem_closedBall.mpr hsmall)
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnon)
  have he' (v) (hv : v ∈ collar n) : ‖iteratedFDeriv ℝ 2 (Cone.support (B t)) v‖ ≤ A :=
    (H.bounds t (hj ht)).hessian_bound hr hb (strip_sub n (collar_sub n hv))
  have hp := hr.trans_le hb
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ A + A := (dist_le_norm_add_norm _ _).trans (add_le_add (he' _ hy) (he' _ hx))
    _ = (A+A) / ((1/8:ℝ) ^ α) * ((1/8:ℝ) ^ α) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow (by norm_num) hlarge hα.1.le) (by positivity)
      (hD.trans (le_max_left _ _))

theorem local_jet (hr : 0 < r) (hb : r ≤ b) (hα : α ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ A) (hD : 0 ≤ D)
    (ht : Pinched (B t) r b) (hs : Pinched (B s) r b)
    (ht' : secondHolder B t α D) (hs' : secondHolder B s α D)
    (he : ∀ z ∈ collar n, ‖Cone.support (B t) z - Cone.support (B s) z‖ ≤ A * |t-s|)
    (hx : x ∈ neighborhood n) (hy : y ∈ neighborhood n)
    (hd : parabolicDist (x,t) (y,s) ∈ Ioc (0:ℝ) (1/32)) :
    ‖variableJet (drift) (cone B) (x,t) - variableJet (drift) (cone B) (y,s)‖ ≤
      partBound n b A D 0 * parabolicDist (x,t) (y,s) ^ (α/2) := by
  let d := parabolicDist (x,t) (y,s)
  let C := partsConstant n b A D
  let N := partBound n b A D 0
  have hd' : d ∈ Ioc (0:ℝ) (1/32) := hd
  have hxy : dist x y ≤ d := by
    rw [dist_eq_norm]
    unfold d
    rw [parabolicDist_def]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have ht₀ : √|t-s| ≤ d := by
    unfold d
    rw [parabolicDist_def]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hts : |t-s| ≤ d^2 := by
    simpa only [Real.sq_sqrt (abs_nonneg _)] using pow_le_pow_left₀ (Real.sqrt_nonneg _) ht₀ 2
  have hv := parts hr hb hα ha hD ht hs ht' hs' he hx hy hd hxy hts
  have h₀ : 0 ≤ d ^ (α/2) := Real.rpow_nonneg hd.1.le _
  have hx' : ‖x - y‖ ≤ N * d ^ (α/2) := by
    rw [← dist_eq_norm]
    exact hxy.trans ((Real.self_le_rpow_of_le_one hd'.1.le (hd'.2.trans (by norm_num))
      (show α/2 ≤ 1 by linarith [hα.2])).trans (le_mul_of_one_le_left h₀ (le_max_left _ _)))
  have hμ' : ‖drift t - drift s‖ ≤ N * d ^ (α/2) := by
    have hN : 0 ≤ N := zero_le_one.trans (le_max_left ..)
    simpa [drift] using mul_nonneg hN h₀
  have hC : C * d ^ (α/2) ≤ N * d ^ (α/2) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h₀
  rw [variable_eq,variable_eq,Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  exact max_le hx' (max_le hμ' (max_le (hv.value.trans hC)
    (max_le (hv.gradient.trans hC) (hv.hessian.trans hC))))

/-- The Hölder estimate on the complete spatial jet, is uniform
for all intervals with a fixed amount of preceding time. -/
theorem jet_control (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ) (K : Set (Jets (n+1))) (hc : IsCompact K) :
    ∃ γ ∈ Ioo (0:ℝ) 1, ∃ D ≥ 0, ∀ {I J B}, Family I k p φ r b B →
      Convex ℝ J → (∀ t ∈ J, Icc (t-τ) t ⊆ I) →
      (∀ z ∈ neighborhood n ×ˢ J, variableJet (drift) (cone B) z ∈ K) →
      JetControl K γ D (neighborhood n ×ˢ J) (cone B) (drift) := by
  obtain ⟨_,_,α,hα,_,_,_,D,hD,h⟩ := spatial_holder hk hkn p hφ hφ₀ hr hb hτ
  obtain ⟨A,hA,hv⟩ := time_lip hk hkn p hφ hφ₀ hr hb
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (continuousOn_id' K)
  let N := partBound n b A D 0
  let γ := α/2
  have hγ : γ ∈ Ioo (0:ℝ) 1 := ⟨half_pos hα.1,by unfold γ; linarith [hα.2]⟩
  let U := (|R| + |R|) / ((1/32:ℝ)^γ)
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨γ,hγ,max N U,hu.trans (le_max_right _ _),?_⟩
  intro I J B H hJ hi hh
  have hj : J ⊆ I := fun t ht => hi t ht (right_mem_Icc.mpr (sub_le_self _ hτ.le))
  have hs (t) (ht : t ∈ J) : secondHolder B t α D := by
    intro x hx y hy
    have hg := (h H hi).2 t ht y hy x hx
    rw [Cabre.iterated_dist] at hg
    exact hg
  refine ⟨hh,?_⟩
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs'⟩
  let d := parabolicDist (x,t) (y,s)
  have h₀ : 0 ≤ d := parabolicDist_nonneg _ _
  have hpow : 0 ≤ d ^ γ := Real.rpow_nonneg h₀ _
  rcases h₀.eq_or_lt with hz | hz
  · have eq := Parabolic.dist_zero (z := (x,t)) (y := (y,s)) hz.symm
    rw [eq,sub_self,norm_zero]
    exact mul_nonneg (hu.trans (le_max_right _ _)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  rcases le_total d (1/32 : ℝ) with hsmall|hlarge
  · have hu' := (hJ.ordConnected.uIcc_subset ht hs').trans hj
    have hp := H.bounds _ (hj ht)
    have hq := H.bounds _ (hj hs')
    exact (local_jet hr hb hα hA hD hp hq (hs t ht) (hs s hs') (hv H hu')
      hx hy ⟨hz,hsmall⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  have he (z) (hz : z ∈ neighborhood n ×ˢ J) :
      ‖variableJet (drift) (cone B) z‖ ≤ |R| := (hR _ (hh z hz)).trans (le_abs_self _)
  calc
    _ ≤ |R| + |R| := (norm_sub_le _ _).trans (add_le_add (he _ ⟨hx,ht⟩) (he _ ⟨hy,hs'⟩))
    _ = U * (1/32:ℝ)^γ := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (by norm_num) hlarge hγ.1.le)
      (by positivity) (hu.trans (le_max_right _ _))

theorem solves {P : ℝ → Body n} {m B : ℝ}
    (H : Solution (tube n ×ˢ I) k p (datum k p φ) drift (cone P) m B
      (matrixSet n k r b)) (H₁ : FirstBounds (tube n ×ˢ I) (cone P) (datum k p φ) B)
    (hi : Ioc s t ⊆ I) :
    Solves (neighborhood n) (jetSet n k r b m B) (operator k p φ) s t (cone P)
      drift := by
  have hsub : neighborhood n ×ˢ Ioc s t ⊆ tube n ×ˢ I :=
    prod_mono (((neighborhood_sub n).trans (middle_sub n)).trans (collar_tube n)) hi
  refine ⟨fun z hz => H.smooth z (hsub hz),?_,?_⟩
  · intro z hz
    rw [variable_eq]
    refine ⟨middle_sub n (neighborhood_sub n hz.1),abs_le.mp (H.drift _ (hsub hz)),
      H.supports _ (hsub hz),?_,H.matrices _ (hsub hz)⟩
    rw [mem_closedBall_zero_iff,grad_norm]
    exact H₁.support _ (hsub hz)
  · intro z hz
    rw [variable_eq]
    exact H.evolves _ (hsub hz)

theorem all_orders (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ)
    {A : Set (Ambient n)} (hA : IsCompact A) (hi : A ⊆ neighborhood n) (j : ℕ) :
    ∃ C ≥ 0, ∀ {I B}, Family I k p φ r b B → ∀ t, Icc (t-τ) t ⊆ I → ∀ x ∈ A,
      ‖iteratedFDeriv ℝ j (Cone.support (B t)) x‖ ≤ C := by
  obtain ⟨m,M₀,hm,hM,hc⟩ := coordinates hkn p hφ hφ₀ hr hb
  obtain ⟨α,hα,D,_,hD⟩ := jet_control hk hkn p hφ hφ₀ hr hb (half_pos hτ)
    (jetSet n k r b m M₀) (jetSet_compact _ _ _ _ _ _)
  obtain ⟨_,_,hs⟩ := setting hk hkn p hφ hφ₀ hr b hm hM hα
  obtain ⟨C,hC,h⟩ := hs.estimates D hA hi (half_pos hτ) j
  refine ⟨C,hC,?_⟩
  intro I B H t ht
  have hj : Ioc (t - τ/2) t ⊆ I :=
    fun s hs => ht ⟨by linarith [hs.1],hs.2⟩
  have hτ' (s) (hs : s ∈ Ioc (t-τ/2) t) : Icc (s-τ/2) s ⊆ I :=
    fun z hz => ht ⟨by linarith [hs.1,hz.1],hz.2.trans hs.2⟩
  obtain ⟨hF,h₁⟩ := hc H
  have he := solves hF h₁ hj
  have hj' := hD H (convex_Ioc _ _) hτ' he.range
  exact h (by linarith) he hj'

theorem sphere_estimates (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ) (j : ℕ) :
    ∃ C ≥ 0, ∀ {I B}, Family I k p φ r b B → ∀ t, Icc (t-τ) t ⊆ I → ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (Cone.support (B t)) u.val‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := all_orders hk hkn p hφ hφ₀ hr hb hτ
    (isCompact_sphere _ _) (sphere_sub n) j
  exact ⟨C,hC,fun {_ _} H t ht u => h H t ht _ u.prop⟩

end RadiiFlow.Regularity.Expanding
