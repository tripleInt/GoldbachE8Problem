import GoldbachAverageArrangementCover
import GoldbachAverageLocalEdgeData

namespace GoldbachAverageTheorem

open scoped BigOperators
open GoldbachAveragePolytopeVertices (signedScore)
open GoldbachAverageDualWalls
open GoldbachAverageArrangementCover
open GoldbachAverageWallCharts (form nonconstant form_eval)
open GoldbachAverageWallAtoms (chartPair range_chartPair exists_atom_with_code)

theorem localAtoms : LocalAtoms := by
  classical
  intro S R c hc L a ha b hb
  have hsigned (p : Index S) (x : GoldbachAveragePolytopeVertices.CoeffSpace) :
      signedScore (signedNormal c p) (signedBound R c p) x =
        if c p then wallScore R p.val x else -wallScore R p.val x := by
    rw [signedScore_eq]
    cases c p <;> simp [sign]
  let forms := fun p : Index S => form R a.val p.val
  have hn : nonconstant (forms b) := GoldbachAverageLocalEdgeData.edge_form_nonconstant
    L hsigned ha hb forms (chartPair R a.val) (range_chartPair R a.val)
      (fun p x => form_eval R a.val p.val x)
  have hnonzero : forms b ≠ (0,0,0) := by
    intro hh
    simp [nonconstant, hh] at hn
  let j : GoldbachAverageChamberFlags.Retained forms := ⟨b,hnonzero⟩
  have hfacet := GoldbachAverageLocalEdgeData.strict_facet_chart L hsigned ha forms
    (chartPair R a.val) (range_chartPair R a.val) (fun p x => form_eval R a.val p.val x)
  obtain ⟨hne, h₀, h₁, hw₀, hw₁⟩ := GoldbachAverageLocalEdgeData.edge_data L hsigned ha hb
  obtain ⟨_, h₀a, _, h₁a, _⟩ := GoldbachAverageLocalEdgeData.edge_endpoints L ha hb
  have hcube (i b) : extend c (.inr (i,b)) = true := by
    have h : (Sum.inr (i,b) : Wall) ∈ walls S := by simp [walls]
    rw [extend_mem c ⟨_,h⟩]
    exact hc.1 i b h
  have h₀c : L.endpoint₀ a b ∈ chamber S R (extend c) := by rw [← chamber_eq]; exact h₀a.1
  have h₁c : L.endpoint₁ a b ∈ chamber S R (extend c) := by rw [← chamber_eq]; exact h₁a.1
  have hclip₀ := abs_le_of_mem_chamber hcube h₀c
  have hclip₁ := abs_le_of_mem_chamber hcube h₁c
  obtain ⟨e, he, hs⟩ := exists_atom_with_code R a j hn c hc.2 hfacet hne h₀ h₁ hclip₀ hclip₁ hw₀ hw₁
  exact ⟨j, e, rfl, (label_mem R a j).mpr hn, he, hs⟩

theorem chamberTetrahedra : GoldbachAverageChamberCover.ChamberTetrahedra :=
  chamberTetrahedra_of_localAtoms localAtoms

/-- The translation-averaged fifth-power bound for every finite integer
template and every set of exactly `B.card ^ 2` distinct real translations. -/
theorem cubicTranslationMean (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Polynomial ℝ), P.natDegree = 3 →
      ∀ (M : ℤ), 1 ≤ M → ∀ B : Finset ℤ, B ⊆ Finset.Icc 1 M → 1 ≤ B.card →
      ∀ T : Finset ℝ, T.card = B.card ^ 2 →
        (∑ t ∈ T, (GoldbachAveragePolynomial.count P B t : ℝ)) / T.card ≤
          C * (M : ℝ)^ε * (B.card : ℝ)^5 :=
  GoldbachAverageChamberCover.cubicTranslationMean_of_chamberTetrahedra chamberTetrahedra ε hε

end GoldbachAverageTheorem

#check GoldbachAverageTheorem.cubicTranslationMean
#print axioms GoldbachAverageTheorem.cubicTranslationMean
