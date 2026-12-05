import GoldbachAverageCone
import GoldbachAverageChamberConvexHull
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Two ray steps from extreme candidates in a compact three-dimensional chamber. -/

namespace GoldbachAverageConingCover

open GoldbachAverageCone GoldbachAveragePolytopeVertices
open GoldbachAveragePullingRay (region)
open scoped RealInnerProductSpace

variable {ι E : Type*}

/-- A nonconstant ray eventually escapes any bounded set. -/
theorem ray_escapes_bounded [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : Bornology.IsBounded A) {p x : E} (hx : x ≠ p) :
    ∃ t : ℝ, 0 ≤ t ∧ (1-t) • p+t • x ∉ A := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall p
  have hnorm : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let t := (|R| + 1) / ‖x - p‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hnorm.le
  refine ⟨t, ht, fun hm => ?_⟩
  have hd : dist ((1-t) • p+t • x) p ≤ R := hR hm
  have hvec : (1-t) • p+t • x - p = t • (x-p) := by module
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hd
  have hmul : t * ‖x-p‖ = |R|+1 := (div_mul_cancel₀ _ hnorm.ne')
  linarith only [hd, hmul, le_abs_self R]

/-- For a bounded chamber, the ray can be taken to hit an indispensable wall
of a minimal description relative to the affine domain. -/
theorem bounded_relative_ray_to_wall [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (hD : AffineDomain D) (S : Finset ι)
    (score : ι → E → ℝ) (haff : IsAffineScore score)
    (hbounded : Bornology.IsBounded (D ∩ region S score))
    {p x : E} (hp : p ∈ D ∩ region S score) (hx : x ∈ D ∩ region S score) (hne : x ≠ p) :
    ∃ (U : Finset ι), U ⊆ S ∧ D ∩ region U score = D ∩ region S score ∧
      ∃ (a : ι) (y : E) (t : ℝ), a ∈ U ∧ y ∈ D ∩ region S score ∧
        (∃ w ∈ D ∩ region (U.erase a) score, 0 < score a w) ∧
        score a p < 0 ∧ score a y = 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t) • p+t • y := by
  obtain ⟨U, hsub, heq, hbad⟩ := exists_relative_support D S score
  obtain ⟨a, y, t, ha, hy, hpa, hya, ht₀, ht₁, hxy⟩ :=
    ray_to_wall D hD U score haff
      (by rwa [heq]) (by rwa [heq])
      (ray_escapes_bounded (by rwa [heq]) hne)
  exact ⟨U, hsub, heq, a, y, t, ha, heq ▸ hy, hbad a ha, hpa, hya, ht₀, ht₁, hxy⟩

theorem signedScores_are_affine (n : ι → CoeffSpace) (b : ι → ℝ) :
    IsAffineScore (fun i => signedScore (n i) (b i)) :=
  fun i t x y => signedScore_segment (n i) (b i) (1-t) t x y (by ring)

theorem affineDomain_signedScore_zero (n : CoeffSpace) (b : ℝ) :
    AffineDomain {x | signedScore n b x = 0} := by
  intro x hx y hy t
  change signedScore n b ((1-t) • x + t • y) = 0
  rw [signedScore_segment _ _ _ _ _ _ (by ring), show signedScore n b x = 0 from hx,
    show signedScore n b y = 0 from hy]
  simp

theorem region_signedScore_eq (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ) :
    region S (fun i => signedScore (n i) (b i)) = halfspaceIntersection S n b := by
  ext x
  simp [region, signedScore, halfspaceIntersection]

/-- Cone from a chosen apex in the chamber. If the given point
is not the apex, the terminal ray lies on an original supporting plane. -/
theorem chamber_first_cone_from [DecidableEq ι]
    (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ)
    (hC : IsCompact (halfspaceIntersection S n b)) {p x : CoeffSpace}
    (hp : p ∈ halfspaceIntersection S n b) (hx : x ∈ halfspaceIntersection S n b) :
    x = p ∨ ∃ (i : ι) (y : CoeffSpace) (t : ℝ), i ∈ S ∧
      y ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i) ∧
      signedScore (n i) (b i) p < 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t) • p+t • y := by
  by_cases hpx : x = p
  · exact Or.inl hpx
  · right
    let score := fun i => signedScore (n i) (b i)
    have heq : Set.univ ∩ region S score = halfspaceIntersection S n b := by
      rw [Set.univ_inter, region_signedScore_eq]
    obtain ⟨U, hsub, _, i, y, t, hi, hy, _, hstrict, hzero, ht₀, ht₁, hxt⟩ :=
      bounded_relative_ray_to_wall Set.univ (by simp [AffineDomain]) S score
        (signedScores_are_affine n b) (by rw [heq]; exact hC.isBounded)
        (by rwa [heq]) (by rwa [heq]) hpx
    refine ⟨i, y, t, hsub hi, ⟨?_, hzero⟩, hstrict, ht₀, ht₁, hxt⟩
    rwa [heq] at hy

/-- The cone inside a supporting face either stops at its extreme candidate
or reaches a second original supporting plane. -/
theorem facet_second_cone_from [DecidableEq ι]
    (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ)
    (hC : IsCompact (halfspaceIntersection S n b)) (i : ι)
    {q y : CoeffSpace} (hq : q ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i))
    (hy : y ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i)) :
    y = q ∨ ∃ (j : ι) (z : CoeffSpace) (s : ℝ), j ∈ S ∧ j ≠ i ∧
      z ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i) ∧
      signedScore (n j) (b j) z = 0 ∧ signedScore (n j) (b j) q < 0 ∧
      0 ≤ s ∧ s ≤ 1 ∧ y = (1-s) • q+s • z := by
  let C := halfspaceIntersection S n b
  let score := fun i => signedScore (n i) (b i)
  let D : Set CoeffSpace := {x | score i x = 0}
  have hD : AffineDomain D := affineDomain_signedScore_zero (n i) (b i)
  by_cases hyq : y = q
  · exact Or.inl hyq
  · right
    have hreg : region S score = C := region_signedScore_eq S n b
    have heq : D ∩ region S score = supportingFace C (n i) (b i) := by
      rw [hreg, Set.inter_comm]
      rfl
    have hbounded : Bornology.IsBounded (D ∩ region S score) := by
      apply hC.isBounded.subset
      rw [hreg]
      exact Set.inter_subset_right
    obtain ⟨U, hsub, _, j, z, s, hj, hz, _, hstrict, hwall, hs₀, hs₁, hys⟩ :=
      bounded_relative_ray_to_wall D hD S score (signedScores_are_affine n b) hbounded
        (by rwa [heq]) (by rwa [heq]) hyq
    have hne : j ≠ i := by
      intro hji
      have hqzero : score i q = 0 := hq.2
      rw [hji] at hstrict
      exact hstrict.ne hqzero
    exact ⟨j, z, s, hsub hj, hne, heq ▸ hz, hwall, hstrict, hs₀, hs₁, hys⟩

/-- One chamber vertex can be chosen for all points of the chamber. -/
theorem chamber_first_cone [DecidableEq ι] (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ)
    (hC : IsCompact (halfspaceIntersection S n b)) (hne : (halfspaceIntersection S n b).Nonempty) :
    ∃ p ∈ vertexCandidates S n b, p ∈ (halfspaceIntersection S n b).extremePoints ℝ ∧
      ∀ x ∈ halfspaceIntersection S n b,
        x = p ∨ ∃ (i : ι) (y : CoeffSpace) (t : ℝ), i ∈ S ∧
          y ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i) ∧
          signedScore (n i) (b i) p < 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t) • p+t • y := by
  obtain ⟨p, hp⟩ := hC.extremePoints_nonempty hne
  exact ⟨p, extremePoints_subset_vertexCandidates S n b hp, hp,
    fun _ hx => chamber_first_cone_from S n b hC (extremePoints_subset hp) hx⟩

/-- One facet vertex can be chosen for all points of the same nonempty facet. -/
theorem facet_second_cone [DecidableEq ι] (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ)
    (hC : IsCompact (halfspaceIntersection S n b)) {i : ι} (hi : i ∈ S)
    (hne : (supportingFace (halfspaceIntersection S n b) (n i) (b i)).Nonempty) :
    ∃ q ∈ vertexCandidates S n b,
      q ∈ (supportingFace (halfspaceIntersection S n b) (n i) (b i)).extremePoints ℝ ∧
      ∀ y ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i),
        y = q ∨ ∃ (j : ι) (z : CoeffSpace) (s : ℝ), j ∈ S ∧ j ≠ i ∧
          z ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i) ∧
          signedScore (n j) (b j) z = 0 ∧ signedScore (n j) (b j) q < 0 ∧
          0 ≤ s ∧ s ≤ 1 ∧ y = (1-s) • q+s • z := by
  obtain ⟨q, hq, hqex, _⟩ := exists_supportingFace_candidate hC
    (fun _ hu => sub_nonpos.mpr (hu i hi)) hne
  exact ⟨q, hq, hqex, fun _ hy => facet_second_cone_from S n b hC i (extremePoints_subset hqex) hy⟩

/-- The two cone steps followed by one segment step produce four nonnegative
weights whose sum is one. -/
theorem coning_segment_weights [AddCommGroup E] [Module ℝ E]
    {x p q y z u v : E} {t s r : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hx : x = (1-t) • p+t • y) (hy : y = (1-s) • q+s • z)
    (hz : z = (1-r) • u+r • v) :
    let a := 1-t
    let b := t*(1-s)
    let c := t*s*(1-r)
    let d := t*s*r
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d = 1 ∧
      x = a • p+b • q+c • u+d • v := by
  dsimp only
  refine ⟨sub_nonneg.mpr ht.2, mul_nonneg ht.1 (sub_nonneg.mpr hs.2),
    mul_nonneg (mul_nonneg ht.1 hs.1) (sub_nonneg.mpr hr.2),
    mul_nonneg (mul_nonneg ht.1 hs.1) hr.1, by ring, ?_⟩
  rw [hx, hy, hz]
  module


/-- A first terminal wall and a second terminal wall inside it have
independent normals. The strict scores at the two apices witness this. -/
theorem independent_normals_of_two_ray_hits {n m p y q z : CoeffSpace} {b c : ℝ}
    (hp : signedScore n b p < 0) (hy : signedScore n b y = 0)
    (hq : signedScore n b q = 0) (hz : signedScore n b z = 0)
    (hq' : signedScore m c q < 0) (hz' : signedScore m c z = 0) :
    LinearIndependent ℝ ![n, m] := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [signedScore, inner_zero_left, zero_sub] at hp hy
    linarith only [hp, hy]
  have hnd : ⟪n, q-z⟫ = 0 := by
    simp only [signedScore] at hq hz
    rw [inner_sub_right]
    linarith only [hq, hz]
  have hmd : ⟪m, q-z⟫ ≠ 0 := by
    simp only [signedScore] at hq' hz'
    rw [inner_sub_right]
    exact ne_of_lt (by linarith only [hq', hz'])
  rw [Fintype.linearIndependent_iff]
  intro w hw
  rw [Fin.sum_univ_two] at hw
  change w 0 • n + w 1 • m = 0 at hw
  have htest := congrArg (fun u : CoeffSpace => ⟪u, q-z⟫) hw
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, hnd, mul_zero, zero_add] at htest
  have h1 : w 1 = 0 := (mul_eq_zero.mp htest).resolve_right hmd
  have h0 : w 0 = 0 := by
    rw [h1, zero_smul, add_zero] at hw
    exact (smul_eq_zero.mp hw).resolve_right hn
  intro i
  fin_cases i <;> assumption

end GoldbachAverageConingCover
