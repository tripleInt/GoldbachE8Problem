import GoldbachAverageLocalTetrahedra
import GoldbachAverageChamberFlags

/-! Data supplied by a local tetrahedron flag to the global trace-atom count. -/

namespace GoldbachAverageLocalEdgeData

open GoldbachAveragePolytopeVertices (CoeffSpace halfspaceIntersection)
open GoldbachAveragePolytopeVertices
  (signedScore supportingFace)
open GoldbachAverageLocalTetrahedra (LocalCover)
open GoldbachAveragePullingRay (region)
open GoldbachAverageConingCover (region_signedScore_eq)
open GoldbachAverageChamberFlags (Weak Retained exists_strict_facet_of_relativeSupport)
open GoldbachAverageArrangement (PlanarForm planarEval)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ι → CoeffSpace} {b : ι → ℝ}
variable (L : LocalCover (Finset.univ : Finset ι) n b)

theorem edge_endpoints {a j : ι} (ha : a ∈ L.facets) (hj : j ∈ L.edges a) :
    let u := L.endpoint₀ a j
    let v := L.endpoint₁ a j
    u ≠ v ∧
      u ∈ supportingFace (halfspaceIntersection Finset.univ n b) (n a) (b a) ∧
      u ∈ supportingFace (halfspaceIntersection Finset.univ n b) (n j) (b j) ∧
      v ∈ supportingFace (halfspaceIntersection Finset.univ n b) (n a) (b a) ∧
      v ∈ supportingFace (halfspaceIntersection Finset.univ n b) (n j) (b j) := by
  let u := L.endpoint₀ a j
  let v := L.endpoint₁ a j
  have hu : u ∈ supportingFace (halfspaceIntersection Finset.univ n b) (n a) (b a) ∩
      supportingFace (halfspaceIntersection Finset.univ n b) (n j) (b j) := by
    rw [L.edge_segment a ha j hj]
    exact left_mem_segment ℝ u v
  have hv : v ∈ supportingFace (halfspaceIntersection Finset.univ n b) (n a) (b a) ∩
      supportingFace (halfspaceIntersection Finset.univ n b) (n j) (b j) := by
    rw [L.edge_segment a ha j hj]
    exact right_mem_segment ℝ u v
  exact ⟨L.edge_nondegenerate a ha j hj, hu.1, hu.2, hv.1, hv.2⟩

variable {score : ι → CoeffSpace → ℝ} {s : ι → Bool}
variable (hsigned : ∀ i x, signedScore (n i) (b i) x = if s i then score i x else -score i x)

omit [DecidableEq ι] in
include hsigned in
theorem weak_of_mem_chamber {x : CoeffSpace}
    (hx : x ∈ halfspaceIntersection Finset.univ n b) : Weak score s x := by
  intro i
  have h : signedScore (n i) (b i) x ≤ 0 := sub_nonpos.mpr (hx i (Finset.mem_univ i))
  rw [hsigned] at h
  cases hs : s i <;> simpa [hs] using h

omit [Fintype ι] [DecidableEq ι] in
include hsigned in
theorem score_zero_of_signedScore_zero {i : ι} {x : CoeffSpace}
    (hx : signedScore (n i) (b i) x = 0) : score i x = 0 := by
  rw [hsigned] at hx
  cases hs : s i <;> simpa [hs] using hx

include hsigned in
theorem edge_data {a j : ι} (ha : a ∈ L.facets) (hj : j ∈ L.edges a) :
    let u := L.endpoint₀ a j
    let v := L.endpoint₁ a j
    u ≠ v ∧ (score a u = 0 ∧ score j u = 0) ∧
      (score a v = 0 ∧ score j v = 0) ∧ Weak score s u ∧ Weak score s v := by
  obtain ⟨hne, hua, huj, hva, hvj⟩ := edge_endpoints L ha hj
  exact ⟨hne,
    ⟨score_zero_of_signedScore_zero hsigned hua.2, score_zero_of_signedScore_zero hsigned huj.2⟩,
    ⟨score_zero_of_signedScore_zero hsigned hva.2, score_zero_of_signedScore_zero hsigned hvj.2⟩,
    weak_of_mem_chamber hsigned hua.1, weak_of_mem_chamber hsigned hva.1⟩

include hsigned in
/-- A chart of a selected facet has a strict sign witness on every retained
form, even when the local support discarded some of those forms. -/
theorem strict_facet_chart {a : ι} (ha : a ∈ L.facets)
    (forms : ι → PlanarForm) (chart : ℝ × ℝ → CoeffSpace)
    (hrange : Set.range chart = {x | score a x = 0})
    (heval : ∀ i p, score i (chart p) = planarEval (forms i) p) :
    ∃ p : ℝ × ℝ, ∀ i : Retained forms,
      if s i.val then score i.val (chart p) < 0 else 0 < score i.val (chart p) := by
  classical
  let needed : Finset (Retained forms) := Finset.univ.filter fun i => i.val ∈ L.facets.erase a
  obtain ⟨x, hx, hstrict⟩ := L.facet_strict a ha
  have hx' : x ∈ Set.range chart := by
    rw [hrange]
    exact score_zero_of_signedScore_zero hsigned hx.2
  obtain ⟨p₀, rfl⟩ := hx'
  have hretained (i : ι) (hi : i ∈ L.facets.erase a) : forms i ≠ (0,0,0) := by
    intro hzero
    have h := hstrict i hi
    rw [hsigned, heval, hzero] at h
    exfalso
    cases hs : s i <;> simp [planarEval, hs] at h
  obtain ⟨p, hp⟩ := exists_strict_facet_of_relativeSupport forms needed s (by
    refine ⟨p₀, fun i hi => ?_⟩
    have h := hstrict i.val (Finset.mem_filter.mp hi).2
    rw [hsigned, heval] at h
    cases hs : s i.val <;> simpa [hs] using h) (by
    intro p hp i
    have hc : chart p ∈ region L.facets (fun j => signedScore (n j) (b j)) := by
      intro j hj
      change signedScore (n j) (b j) (chart p) ≤ 0
      by_cases hja : j = a
      · subst j
        have hz : score a (chart p) = 0 := by
          have h := Set.mem_range_self (f := chart) p
          rwa [hrange] at h
        rw [hsigned, hz]
        simp
      · have hj' : j ∈ L.facets.erase a := Finset.mem_erase.mpr ⟨hja, hj⟩
        let j' : Retained forms := ⟨j, hretained j hj'⟩
        have hj'needed : j' ∈ needed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
        have hh := hp j' hj'needed
        change (if s j then planarEval (forms j) p < 0 else 0 < planarEval (forms j) p) at hh
        rw [hsigned, heval]
        cases hsj : s j <;> simp only [hsj, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
        · exact (neg_neg_of_pos hh).le
        · exact hh.le
    rw [L.region_facets_eq, region_signedScore_eq] at hc
    rw [← heval]
    exact weak_of_mem_chamber hsigned hc i.val)
  exact ⟨p, fun i => by simpa only [heval] using hp i⟩

include hsigned in
/-- The edge label is nonconstant in the active facet chart. The facet
witness is strict at that label and an edge endpoint has score zero. -/
theorem edge_form_nonconstant {a j : ι} (ha : a ∈ L.facets) (hj : j ∈ L.edges a)
    (forms : ι → PlanarForm) (chart : ℝ × ℝ → CoeffSpace)
    (hrange : Set.range chart = {x | score a x = 0})
    (heval : ∀ i p, score i (chart p) = planarEval (forms i) p) :
    (forms j).1 ≠ 0 ∨ (forms j).2.1 ≠ 0 := by
  obtain ⟨x, hx, hstrict⟩ := L.facet_strict a ha
  obtain ⟨_, hua, huj, _, _⟩ := edge_endpoints L ha hj
  have hx' : x ∈ Set.range chart := by
    rw [hrange]
    exact score_zero_of_signedScore_zero hsigned hx.2
  have hu' : L.endpoint₀ a j ∈ Set.range chart := by
    rw [hrange]
    exact score_zero_of_signedScore_zero hsigned hua.2
  obtain ⟨p, hp⟩ := hx'
  obtain ⟨q, hq⟩ := hu'
  by_contra! hz
  have he : planarEval (forms j) p = planarEval (forms j) q := by
    simp [planarEval, hz.1, hz.2]
  have hne := (hstrict j (L.edges_subset a ha hj)).ne
  apply hne
  rw [hsigned, ← hp, heval, he, ← heval, hq, score_zero_of_signedScore_zero hsigned huj.2]
  simp

end GoldbachAverageLocalEdgeData
