module

public import GaussFlow.PlanarLocal
public import GaussFlow.PlanarSupport
public import UnifiedFlow.WeakStart
public import UnifiedFlow.Estimates

/-! # Corollary 9.3 and the higher order estimates in §9

In the plane the single principal radius is the reciprocal of the
Gauss curvature. Lemma 9.2 and the lower bound for K in Lemma 4.1
therefore give the two bounds needed for regularity.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Parabolic RadiiFlow.Estimates.Spatial
open RadiiFlow.Motion UnifiedFlow

namespace GaussFlow.Planar

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {p a b : ℝ} {D : Set ℝ} {z : ℝ → Spherical.Space 1}
    {φ s : Ambient 1 → ℝ} {Z : Surface 1} {g : Profile 1}

/-- The two support bounds in Corollary 7.5 give the angle bound of
Lemma 9.2. Dividing by ρ^(3-p) gives the estimate for the single radius. -/
theorem density_lower (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere 1, 0 < φ u.val)
    (F : Started one_pos p φ z) (ha : 0 < a)
    (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c > (0:ℝ), ∀ t, 0 ≤ t → ∀ u, c ≤ dens 1 z t u := by
  obtain ⟨v⟩ := directions_nonempty 1
  have hab := (hh 0 le_rfl v).1.trans (hh 0 le_rfl v).2
  have hb := ha.trans_le hab
  have hγ := div_pos ha hb
  have hγ₁ := (div_le_one hb).mpr hab
  obtain ⟨f,hf⟩ := datum_lift hφ
  have hfpos (u) : 0 < Spherical.Space.S 1 f u := by rw [hf]; exact hφ₀ u
  obtain ⟨M,hM⟩ := gradient_bounded hfpos
  have hl := gradient_to_log hfpos hM
  rw [hf] at hl
  obtain ⟨Λ,hΛ,hχ⟩ := lemma_9_2_normalized one_pos (p:=p) (Or.inl rfl) hγ hγ₁ hφ.cont hφ₀ hl (z 0)
  have G := Trajectory.global F.flow
  obtain ⟨B,hB⟩ := supports_on G.eqn
  have hr (t) (ht : 0 ≤ t) (u : Directions 1) : radius z t u ∈ Icc a b := by
    have H := distance_bounds (hB t ht).2.1 (hB t ht).1 ha (hh t ht) u
    exact ⟨(hh t ht u).1.trans (support_le_radius (ha.trans_le (hh t ht u).1)),
      le_of_sq_le_sq (by rw [radius_sq (ha.trans_le (hh t ht u).1)]; exact H.2) hb.le⟩
  have hangle (t) (ht : 0 ≤ t) (u : Directions 1) : a/b * radius z t u ≤ supp z t u :=
    (mul_le_mul_of_nonneg_left (hr t ht u).2 hγ.le).trans
      ((div_mul_cancel₀ _ hb.ne').le.trans (hh t ht u).1)
  have H := hχ (convex_Ici _) le_rfl (fun t _ ht => by rwa [interior_Ici])
    G.cont (G.diff hφ) rfl G.eqn
  obtain ⟨_,Q,_,hQ,hw⟩ := weight_bounds (2-p) hγ hγ₁ hφ.cont hφ₀
  refine ⟨a/(Λ*Q),by positivity,fun t ht u => ?_⟩
  have hhu := ha.trans_le (hh t ht u).1
  have hρ := ha.trans_le (hr t ht u).1
  have hv := (G.eqn t ht).1.pos le_rfl u
  have hbar : supp z t u / radius z t u ∈ Icc (a/b) 1 :=
    ⟨(le_div_iff₀ hρ).mpr (hangle t ht u),
      (div_le_one hρ).mpr (support_le_radius hhu)⟩
  have hV : 1 < Λ * (φ u.val * (supp z t u / radius z t u)^(2-p) *
      (dens 1 z t u / radius z t u)) := by
    rw [← speed_ratio hhu hρ,← mul_div_assoc]
    apply (one_lt_div (by positivity)).mpr
    have H₀ := H t ht ht (fun s hs => hangle s hs.1) u
    rw [Nat.cast_one,show (2:ℝ)+1=3 by norm_num] at H₀
    exact H₀
  have h := hV.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hw u _ hbar).2 (div_pos hv hρ).le) hΛ.le)
  rw [← mul_assoc,← mul_div_assoc,one_lt_div hρ] at h
  rw [div_le_iff₀ (mul_pos hΛ hQ),mul_comm]
  exact (hr t ht u).1.trans h.le

/-- After normalization by area the curvature is bounded uniformly in
time. Dilation by a factor d multiplies the radius by d. -/
theorem corollary_9_3 (F : Start one_pos p φ s Z z)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere 1, 0 < φ u.val) :
    ∃ C > (0:ℝ), ∀ t, 0 ≤ t → ∀ u, (dilation (supp z t) * dens 1 z t u)⁻¹ ≤ C := by
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  obtain ⟨A,hA,hlo⟩ := density_lower hφ hφ₀ F.started hl hh
  obtain ⟨c,_,hc,hd⟩ := F.started.dilation_bounds hl hh
  exact ⟨(c*A)⁻¹,by positivity,fun t ht u => inv_anti₀ (mul_pos hc hA)
    (mul_le_mul (hd t ht).1 (hlo t ht u) hA.le (hc.le.trans (hd t ht).1))⟩

private theorem eq_density {h H : Profile 1} {r : Fin 1 → ℝ} {u : Sphere 1}
    (hs : HasDensity 1 h H) (hr : PrincipalRadii h u r) (i : Fin 1) :
    r i = H u := by
  obtain ⟨R,hR,he⟩ := hs u
  obtain ⟨σ,hσ⟩ := hr.permutation hR
  rw [hσ i,Subsingleton.elim (σ i) 0,← single_radius R,he]

/-- §9. The estimates for the curvature and its reciprocal, followed by
the higher derivative estimates. -/
theorem regular (F : Start one_pos p φ s Z z)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere 1, 0 < φ u.val) :
    NormalizedSolution one_pos p φ s z := by
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  obtain ⟨A,hA,hlo⟩ := density_lower hφ hφ₀ F.started hl hh
  obtain ⟨d,_,hhi⟩ := F.started.density_upper hφ F.smooth F.positive hl hh
  have E := F.started.evolution
  have h : UniformBounds (Ici 0) z := by
    refine ⟨min l A,max R d,lt_min hl hA,
      fun t ht u => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hh t ht u),?_⟩
    intro t ht u r hr i
    rw [eq_density (E.motion _ ht).1 hr i]
    exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) ⟨hlo _ ht u,hhi _ ht u⟩
  obtain ⟨x,y,hx,hr,hR⟩ := h
  obtain ⟨u⟩ := directions_nonempty 1
  have hu := hr 0 le_rfl u
  exact ⟨F.initial,F.started.flow,E,E.bounds_of_radii
    (Regularity.smooth_datum φ (fun _ => rfl) hφ)
    (Regularity.smooth_of_slabs hφ F.started.flow) hx (hu.1.trans hu.2) hr hR⟩

end GaussFlow.Planar

namespace GaussFlow

/-- Corollary 9.3 in physical time. The coefficient is the square root
of the ratio of the two areas. The curvature is the inverse density. -/
theorem corollary_9_3 {p : ℝ} {D : Set ℝ} {z : ℝ → Spherical.Space 1}
    {φ s : Ambient 1 → ℝ} {Z : Surface 1} {a r : ℝ → ℝ}
    (F : Start one_pos p φ s Z z)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere 1, 0 < φ u.val)
    (U : Unscale 1 p φ s z D a r) :
    ∃ S, ExpandsOn 1 p (restrictSphere φ) D (stretched a r (supp z)) S ∧
      ∃ C > (0:ℝ), ∀ t ∈ D, ∀ u,
        Real.sqrt (V (stretched a r (supp z) t) / UnifiedFlow.ball 1) * (S t u)⁻¹ ≤ C := by
  obtain ⟨C,hC,h⟩ := Planar.corollary_9_3 F hφ hφ₀
  refine ⟨_,Started.expands U F.started,C,hC,?_⟩
  intro t ht u
  let H := stretched a r (supp z) t
  have E := F.started.evolution
  have ht' := U.maps ht
  have hp (v) : 0 < Spherical.Space.S 1 (z (r t)) v := ((E.motion _ ht').2 v).1
  have hs : HasDensity 1 (Spherical.Space.S 1 (z (r t))) (dens 1 z (r t)) :=
    (E.motion _ ht').1
  have hv := F.started.volume_positive ht'
  have hv' : 0 < V H := by
    change 0 < V (fun u => a (r t) * Spherical.Space.S 1 (z (r t)) u)
    rw [V_scale hp hs (U.pos _)]
    exact mul_pos (pow_pos (U.pos _) _) hv
  have he : Real.sqrt (V H / UnifiedFlow.ball 1) = (dilation H)⁻¹ := by
    rw [Real.sqrt_eq_rpow,dilation,← Real.inv_rpow (div_pos (ball_pos _) hv').le,inv_div]
    norm_num
  have hd : dilation H * a (r t) = dilation (supp z (r t)) :=
    dilation_scale hp hs hv (U.pos _)
  change Real.sqrt (V H / UnifiedFlow.ball 1) * (a (r t)^1 * dens 1 z (r t) u)⁻¹ ≤ C
  rw [he,pow_one,← mul_inv,← mul_assoc,hd]
  exact h _ ht' u

end GaussFlow
