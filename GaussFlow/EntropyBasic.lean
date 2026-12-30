module
public import UnifiedFlow.MomentTranslation
public import UnifiedFlow.ImagePassage

/-!
# Entropy points, curvature images and entropy functionals

The ambient dimension in the article is `n+1` here. We use `Center.gap K e` for
the support function of K − e and `φ` for the denominator in (3.2).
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


/-- The volume of the Euclidean unit ball. -/
def omega (n : ℕ) := volume.real (closedBall (0 : Ambient n) 1)

theorem omega_pos (n : ℕ) : 0 < omega n :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

/-- The three cases in Definition 3.3, with Remark 3.2 understood. -/
def Admissible (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) : Prop :=
  (φ = (fun _ => 1) ∧ p ≠ 1) ∨ p ≤ -(n:ℝ) ∨
    ((∀ u, φ (-u) = φ u) ∧ (∀ u, profile K (-u) = profile K u))

/-- The moment condition of Definition 3.3. -/
def IsPoint (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) (x : Ambient n) : Prop :=
  x ∈ interior (K : Set (Ambient n)) ∧ Centered p φ (Center.gap K x)

open Classical in
def point (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) : Ambient n :=
  if p = 1 then 0 else
    if h : ∃ x, IsPoint p φ K x then h.choose else 0

def shifted (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) :=
  Center.gap K (point p φ K)

def coefficient (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) : ℝ :=
  ((n:ℝ)+1) * vol K / moment (dω n) φ p (shifted p φ K)

/-- The density of the surface area measure in (3.1) and (3.2). -/
def density (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) : Profile n :=
  fun u => coefficient p φ K * shifted p φ K u ^ (p-1) / φ u

/-- Definition 3.5 with the choice of translation on p. 2142. -/
structure IsImage (p : ℝ) (φ : Profile n) (K J : ConvexBody (Ambient n)) : Prop where
  full : (interior (J : Set (Ambient n))).Nonempty
  cent : center J = center K
  area : ConvexBody.areaMeasure n J = (dω n).withDensity
    (fun u => ENNReal.ofReal (density p φ K u))

open Classical in
def image (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) :=
  if h : ∃ J, IsImage p φ K J then h.choose else K

/-- Definition 3.8, including the printed denominator in the logarithmic case. -/
def A (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) :=
  if p = 0 then vol K * Real.exp (-logMoment (dω n) φ (shifted p φ K) / omega n)
  else vol K * moment (dω n) φ p (shifted p φ K) ^ (-((n:ℝ)+1) / p)

/-- Definition 3.9. -/
def B (p : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) :=
  A p φ K * (vol K / vol (image p φ K)) ^ n

theorem gap_zero (K : ConvexBody (Ambient n)) : Center.gap K 0 = profile K := by
  rw [gap_eq,neg_zero,zero_vadd]

theorem gap_pos (hx : x ∈ interior (K : Set (Ambient n))) (u : Sphere n) :
    0 < Center.gap K x u := by
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx)
  have he : x + r • u.val ∈ K := hB (by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_eq_abs,abs_of_pos hr,mul_one])
  have h := (profile_support K).inner_le he u
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at h
  unfold Center.gap
  linarith

theorem interior_of_gap (h : ∀ u, 0 < Center.gap K x u) : x ∈ interior (K : Set (Ambient n)) := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty (gap_cont K x).continuousOn
  have hx : x ∈ core K (Center.gap K x u) := fun v => hm (mem_univ v)
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (core_nhds (h u) hx) (core_subset le_rfl))

theorem IsPoint.pos (he : IsPoint p φ K x) (u : Sphere n) : 0 < Center.gap K x u := gap_pos he.1 u

theorem IsPoint.integral (he : IsPoint p φ K x) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    (∫ u : Sphere n, (1 / (φ u * Center.gap K x u ^ (1-p))) • u.val ∂dω n) = 0 :=
  (centered_iff hφ hφ₀ (gap_cont K x) he.pos).mp he.2

theorem Admissible.of_one (hp : p ≠ 1) (K : ConvexBody (Ambient n)) :
    Admissible p (fun _ => 1) K := Or.inl ⟨rfl,hp⟩

theorem Admissible.of_weighted (hp : p ≤ -(n:ℝ)) (φ : Profile n) (K : ConvexBody (Ambient n)) :
    Admissible p φ K := Or.inr (Or.inl hp)

theorem Admissible.of_even (p : ℝ) (hφ : ∀ u, φ (-u) = φ u)
    (hK : ∀ u, profile K (-u) = profile K u) : Admissible p φ K :=
  Or.inr (Or.inr ⟨hφ,hK⟩)

end GaussFlow.Entropy
