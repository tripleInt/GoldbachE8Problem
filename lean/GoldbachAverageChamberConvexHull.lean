import GoldbachAveragePolytopeVertices
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Compact chamber closures are convex hulls of their extreme points.
In coefficient dimension three, four extreme points suffice per point. -/

namespace GoldbachAveragePolytopeVertices

open scoped RealInnerProductSpace BigOperators
open Set

variable {ι : Type*}

noncomputable def signedScore (n : CoeffSpace) (b : ℝ) (x : CoeffSpace) : ℝ :=
  ⟪n, x⟫ - b

theorem continuous_signedScore (n : CoeffSpace) (b : ℝ) :
    Continuous (signedScore n b) := by
  unfold signedScore
  exact (continuous_inner.comp (continuous_const.prodMk continuous_id)).sub continuous_const

theorem signedScore_convexCombination {κ : Type*} [Fintype κ]
    (n : CoeffSpace) (b : ℝ) (z : κ → CoeffSpace) (w : κ → ℝ)
    (hw : ∑ i, w i = 1) :
    signedScore n b (∑ i, w i • z i) = ∑ i, w i * signedScore n b (z i) := by
  change ⟪n, ∑ i, w i • z i⟫ - b = _
  rw [inner_sum]
  simp only [signedScore, real_inner_smul_right, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hw, one_mul]

theorem convex_halfspaceIntersection (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ) :
    Convex ℝ (halfspaceIntersection S n b) := by
  intro x hx y hy a d ha hd had i hi
  change ⟪n i, a • x + d • y⟫ ≤ b i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    _ ≤ a * b i + d * b i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i hi) ha) (mul_le_mul_of_nonneg_left (hy i hi) hd)
    _ = _ := by rw [← add_mul, had, one_mul]

theorem isClosed_halfspaceIntersection (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ) :
    IsClosed (halfspaceIntersection S n b) := by
  have heq : halfspaceIntersection S n b =
      ⋂ i ∈ (S : Set ι), signedScore (n i) (b i) ⁻¹' Set.Iic 0 := by
    ext x
    simp [halfspaceIntersection, signedScore]
  rw [heq]
  exact isClosed_iInter (fun i => isClosed_iInter
    (fun _ => isClosed_Iic.preimage (continuous_signedScore (n i) (b i))))

theorem convexHull_extremePoints_eq_of_compact (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ)
    (hcomp : IsCompact (halfspaceIntersection S n b)) :
    convexHull ℝ ((halfspaceIntersection S n b).extremePoints ℝ) = halfspaceIntersection S n b := by
  have hfinite : ((halfspaceIntersection S n b).extremePoints ℝ).Finite :=
    (vertexCandidates S n b).finite_toSet.subset (extremePoints_subset_vertexCandidates S n b)
  have hkm := closure_convexHull_extremePoints hcomp (convex_halfspaceIntersection S n b)
  rwa [(hfinite.isClosed_convexHull ℝ).closure_eq] at hkm

/-- Every point of the compact polyhedron is a strictly positive convex
combination of an affinely independent family of at most four actual extreme
points. These lie in the triples-based candidate set. -/
theorem convexCombination_extremeCandidates
    {S : Finset ι} {n : ι → CoeffSpace} {b : ι → ℝ}
    (hcomp : IsCompact (halfspaceIntersection S n b)) {x : CoeffSpace}
    (hx : x ∈ halfspaceIntersection S n b) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → CoeffSpace) (w : κ → ℝ),
      Fintype.card κ ≤ 4 ∧
      (∀ i, z i ∈ (halfspaceIntersection S n b).extremePoints ℝ ∧ z i ∈ vertexCandidates S n b) ∧
      AffineIndependent ℝ z ∧ (∀ i, 0 < w i) ∧
      (∑ i, w i = 1) ∧ (∑ i, w i • z i = x) := by
  have hxHull : x ∈ convexHull ℝ ((halfspaceIntersection S n b).extremePoints ℝ) := by
    rwa [convexHull_extremePoints_eq_of_compact S n b hcomp]
  obtain ⟨κ, hκ, z, w, hzr, hzi, hwpos, hwsum, hxeq⟩ := eq_pos_convex_span_of_mem_convexHull hxHull
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 3 := by
    simpa only [finrank_euclideanSpace_fin] using (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
  have hcard : Fintype.card κ ≤ 4 :=
    hzi.card_le_finrank_succ.trans (Nat.add_le_add_right hdim 1)
  refine ⟨κ, hκ, z, w, hcard, ?_, hzi, hwpos, hwsum, hxeq⟩
  intro i
  have hi := hzr (Set.mem_range_self i)
  exact ⟨hi, extremePoints_subset_vertexCandidates S n b hi⟩


theorem signedScore_segment (n : CoeffSpace) (b a d : ℝ) (x y : CoeffSpace)
    (had : a + d = 1) :
    signedScore n b (a • x + d • y) = a * signedScore n b x + d * signedScore n b y := by
  simp only [signedScore, inner_add_right, real_inner_smul_right]
  nlinarith only [congrArg (fun r : ℝ => r * b) had]

/-- The zero-score part of a set lying in the corresponding closed halfspace. -/
noncomputable def supportingFace (A : Set CoeffSpace) (n : CoeffSpace) (b : ℝ) : Set CoeffSpace :=
  A ∩ signedScore n b ⁻¹' {0}

theorem isExtreme_supportingFace {A : Set CoeffSpace} {n : CoeffSpace} {b : ℝ}
    (hs : ∀ x ∈ A, signedScore n b x ≤ 0) : IsExtreme ℝ A (supportingFace A n b) := by
  refine ⟨inter_subset_left, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a, d, ha, hd, had, hzd⟩ := hseg
  have hz₀ : signedScore n b z = 0 := hz.2
  have he := signedScore_segment n b a d x y had
  rw [hzd, hz₀] at he
  refine ⟨hx, ?_⟩
  change signedScore n b x = 0
  by_contra hne
  have hneg := mul_neg_of_pos_of_neg ha (lt_of_le_of_ne (hs x hx) hne)
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hd.le (hs y hy)
  linarith only [he, hneg, hnonpos]

theorem extremePoints_supportingFace_subset {A : Set CoeffSpace} {n : CoeffSpace} {b : ℝ}
    (hs : ∀ x ∈ A, signedScore n b x ≤ 0) :
    (supportingFace A n b).extremePoints ℝ ⊆ A.extremePoints ℝ :=
  (isExtreme_supportingFace hs).extremePoints_subset_extremePoints

/-- A nonempty supporting face of a compact chamber contains an extreme point
of the full chamber, hence a candidate coming from an original triple. -/
theorem exists_supportingFace_candidate
    {S : Finset ι} {n : ι → CoeffSpace} {b : ι → ℝ}
    (hcomp : IsCompact (halfspaceIntersection S n b))
    {m : CoeffSpace} {c : ℝ}
    (hs : ∀ x ∈ halfspaceIntersection S n b, signedScore m c x ≤ 0)
    (hne : (supportingFace (halfspaceIntersection S n b) m c).Nonempty) :
    ∃ x ∈ vertexCandidates S n b,
      x ∈ (supportingFace (halfspaceIntersection S n b) m c).extremePoints ℝ ∧
      x ∈ (halfspaceIntersection S n b).extremePoints ℝ := by
  have hclosed : IsClosed (signedScore m c ⁻¹' ({0} : Set ℝ)) :=
    isClosed_singleton.preimage (continuous_signedScore m c)
  have hface : IsCompact (supportingFace (halfspaceIntersection S n b) m c) :=
    hcomp.inter_right hclosed
  obtain ⟨x, hx⟩ := hface.extremePoints_nonempty hne
  have hy := extremePoints_supportingFace_subset hs hx
  exact ⟨x, extremePoints_subset_vertexCandidates S n b hy, hx, hy⟩

end GoldbachAveragePolytopeVertices
