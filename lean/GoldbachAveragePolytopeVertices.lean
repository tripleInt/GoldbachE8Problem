import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Extreme points of finite intersections of closed affine halfspaces. -/

namespace GoldbachAveragePolytopeVertices

open scoped RealInnerProductSpace
open Set Submodule

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def halfspaceIntersection (S : Finset ι) (n : ι → E) (b : ι → ℝ) : Set E :=
  {x | ∀ i ∈ S, ⟪n i, x⟫ ≤ b i}

def activeNormals (S : Finset ι) (n : ι → E) (b : ι → ℝ) (x : E) : Set E :=
  {v | ∃ i ∈ S, ⟪n i, x⟫ = b i ∧ n i = v}

private theorem exists_positive_le_finite {d : ι → ℝ} (S : Finset ι)
    (hd : ∀ i ∈ S, 0 < d i) : ∃ e : ℝ, 0 < e ∧ ∀ i ∈ S, e ≤ d i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨e, he, hle⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    refine ⟨min e (d i), lt_min he (hd i (Finset.mem_insert_self i S)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle _ hj)

theorem activeNormals_span_eq_top [FiniteDimensional ℝ E]
    {S : Finset ι} {n : ι → E} {b : ι → ℝ} {x : E}
    (hx : x ∈ (halfspaceIntersection S n b).extremePoints ℝ) :
    span ℝ (activeNormals S n b x) = ⊤ := by
  classical
  let K : Submodule ℝ E := span ℝ (activeNormals S n b x)
  change K = ⊤
  by_contra hK
  obtain ⟨v, hvK, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hK ((Submodule.orthogonal_eq_bot_iff (K := K)).mp h))
  have hxS : x ∈ halfspaceIntersection S n b := extremePoints_subset hx
  let d : ι → ℝ := fun i =>
    if ⟪n i, x⟫ = b i then 1
    else (b i - ⟪n i, x⟫) / (|⟪n i, v⟫| + 1)
  obtain ⟨e, he, hle⟩ := exists_positive_le_finite S (d := d) (by
    intro i hi
    have hxi := hxS i hi
    by_cases ht : ⟪n i, x⟫ = b i
    · simp [d, ht]
    · simpa only [d, ite_eq_right ht] using
        (div_pos (sub_pos.mpr (lt_of_le_of_ne hxi ht))
          (by positivity : 0 < |⟪n i, v⟫| + 1)))
  have hbound (i : ι) (hi : i ∈ S) :
      e * |⟪n i, v⟫| ≤ b i - ⟪n i, x⟫ := by
    by_cases ht : ⟪n i, x⟫ = b i
    · have hn : n i ∈ K := subset_span ⟨i, hi, ht, rfl⟩
      rw [Submodule.inner_right_of_mem_orthogonal hn hvK, ht]
      simp
    · have hb := hle i hi
      change (e ≤ if _ then _ else _) at hb
      rw [ite_eq_right ht] at hb
      have hm := (le_div_iff₀ (by positivity : 0 < |⟪n i, v⟫| + 1)).mp hb
      linarith only [hm, he]
  have hplus : x + e • v ∈ halfspaceIntersection S n b := by
    intro i hi
    rw [inner_add_right, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (le_abs_self ⟪n i, v⟫) he.le
    linarith only [hmul, hbound i hi]
  have hminus : x - e • v ∈ halfspaceIntersection S n b := by
    intro i hi
    rw [inner_sub_right, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_abs ⟪n i, v⟫) he.le
    linarith only [hmul, hbound i hi]
  have hmid : x ∈ openSegment ℝ (x + e • v) (x - e • v) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have hxe := (mem_extremePoints_iff_left.mp hx).2 _ hplus _ hminus hmid
  have hzero : e • v = 0 := add_left_cancel (hxe.trans (add_zero x).symm)
  exact hv ((smul_eq_zero.mp hzero).resolve_left he.ne')

abbrev CoeffSpace := EuclideanSpace ℝ (Fin 3)

/-- Every extreme point has three actual active indices with independent normals.
Their normals span the entire coefficient space. -/
theorem exists_active_triple {S : Finset ι} {n : ι → CoeffSpace} {b : ι → ℝ}
    {x : CoeffSpace} (hx : x ∈ (halfspaceIntersection S n b).extremePoints ℝ) :
    ∃ j : Fin 3 → ι, (∀ k, j k ∈ S ∧ ⟪n (j k), x⟫ = b (j k)) ∧
      LinearIndependent ℝ (n ∘ j) ∧ span ℝ (Set.range (n ∘ j)) = ⊤ := by
  classical
  have hspan := activeNormals_span_eq_top hx
  obtain ⟨f, hf, hfs, hfi⟩ := exists_fun_fin_finrank_span_eq ℝ (activeNormals S n b x)
  have hdim : Module.finrank ℝ (span ℝ (activeNormals S n b x)) = 3 := by
    rw [hspan, finrank_top, finrank_euclideanSpace_fin]
  let e := finCongr hdim.symm
  have hchoose (k : Fin 3) : ∃ i ∈ S, ⟪n i, x⟫ = b i ∧ n i = f (e k) := hf (e k)
  choose j hjS hjx hjf using hchoose
  have hcomp : n ∘ j = f ∘ e := funext hjf
  refine ⟨j, fun k => ⟨hjS k, hjx k⟩, ?_, ?_⟩
  · rw [hcomp]
    exact hfi.comp _ e.injective
  · have hr : Set.range (f ∘ e) = Set.range f := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨e k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨e.symm k, by simp⟩
    rw [hcomp, hr, hfs, hspan]

/-- A spanning collection of normal equations fixes at most one point. -/
theorem eq_of_spanning_equalities {κ : Type*} {f : κ → E} {x y : E}
    (hspan : span ℝ (Set.range f) = ⊤) (heq : ∀ k, ⟪f k, x⟫ = ⟪f k, y⟫) :
    x = y := by
  have hsub : ∀ w ∈ span ℝ (Set.range f), ⟪w, x - y⟫ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, hk⟩ := hu
      rw [← hk, inner_sub_right, heq k, sub_self]
    | zero => simp
    | add a b _ _ ha hb => simp [inner_add_left, ha, hb]
    | smul c a _ ha => simp [real_inner_smul_left, ha]
  have hz := hsub (x - y) (by rw [hspan]; trivial)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- The triple identifies the extreme point uniquely as an intersection of
three of the original supporting planes. -/
theorem extremePoint_unique_active_triple {S : Finset ι} {n : ι → CoeffSpace} {b : ι → ℝ}
    {x : CoeffSpace} (hx : x ∈ (halfspaceIntersection S n b).extremePoints ℝ) :
    ∃ j : Fin 3 → ι, (∀ k, j k ∈ S) ∧ LinearIndependent ℝ (n ∘ j) ∧
      ∀ y : CoeffSpace, (∀ k, ⟪n (j k), y⟫ = b (j k)) ↔ y = x := by
  obtain ⟨j, hj, hli, hspan⟩ := exists_active_triple hx
  refine ⟨j, fun k => (hj k).1, hli, fun y => ⟨?_, ?_⟩⟩
  · exact fun h => eq_of_spanning_equalities hspan (fun k => (h k).trans (hj k).2.symm)
  · rintro rfl k
    exact (hj k).2


/-- A finite set containing every vertex. Non-spanning triples may contribute a
default point, which does not affect the bound. -/
noncomputable def vertexCandidates (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ) :
    Finset CoeffSpace := by
  classical
  exact (Finset.univ : Finset (Fin 3 → ↥S)).image fun j =>
    if h : ∃! x : CoeffSpace, ∀ k, ⟪n (j k : ι), x⟫ = b (j k : ι) then
      Classical.choose h else 0

theorem extremePoints_subset_vertexCandidates (S : Finset ι) (n : ι → CoeffSpace)
    (b : ι → ℝ) :
    (halfspaceIntersection S n b).extremePoints ℝ ⊆ (vertexCandidates S n b : Set CoeffSpace) := by
  classical
  intro x hx
  obtain ⟨j, hj, _, huniq⟩ := extremePoint_unique_active_triple hx
  have h : ∃! y : CoeffSpace, ∀ k, ⟪n (j k), y⟫ = b (j k) :=
    ⟨x, (huniq x).mpr rfl, fun y hy => (huniq y).mp hy⟩
  change x ∈ vertexCandidates S n b
  unfold vertexCandidates
  apply Finset.mem_image.mpr
  refine ⟨fun k => ⟨j k, hj k⟩, Finset.mem_univ _, ?_⟩
  dsimp only
  rw [dite_eq_left h]
  exact (huniq _).mp (Classical.choose_spec h).1

theorem card_vertexCandidates_le (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ) :
    (vertexCandidates S n b).card ≤ S.card ^ 3 := by
  classical
  unfold vertexCandidates
  exact Finset.card_image_le.trans (by simp)

end GoldbachAveragePolytopeVertices
