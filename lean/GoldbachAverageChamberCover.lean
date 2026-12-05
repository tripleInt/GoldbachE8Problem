import GoldbachAverageDualWalls
import GoldbachAverageCuttingCover
import GoldbachAverageSpecializedIncidence
import GoldbachAveragePolynomial

namespace GoldbachAverageChamberCover

open scoped RealInnerProductSpace BigOperators
open GoldbachAveragePolytopeVertices (CoeffSpace vertexCandidates card_vertexCandidates_le
  extremePoints_signed_subset_vertexCandidates)
open GoldbachAverageDualWalls
open GoldbachAverageCellIncidences (Probe score)
open GoldbachAverageCuttingCover (CoefficientCover rawQuadraticCuttings_of_cover)
open GoldbachAverageConflicts (conflicts)

noncomputable section

/-- The closed tetrahedra in a chamber may share their faces with other
tetrahedra. Only coverage and a count matter here. -/
def ChamberTetrahedra : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Finset Probe) (R : ℝ), 0 < R →
    ∃ C : Finset (Fin 4 → CoeffSpace),
      (C.card : ℝ) ≤ A*((S.card : ℝ)+6)^3 ∧
      (∀ v ∈ C, ∃ σ, ∀ i, v i ∈ (chamber S R σ).extremePoints ℝ) ∧
      ∀ x : CoeffSpace, (∀ i, |x i| < R) →
        ∃ v ∈ C, ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧
          ∑ i, w i = 1 ∧ ∑ i, w i • v i = x

theorem coefficientCover_of_tetrahedra (h : ChamberTetrahedra) : CoefficientCover := by
  classical
  obtain ⟨A, hA, H⟩ := h
  refine ⟨A, hA, fun F U => ?_⟩
  obtain ⟨R, hR, hRF⟩ := exists_cube_radius F
  let W := vertexCandidates (walls U) norm (bound R)
  let V := W.image fromSpace
  have hW : V.card ≤ (U.card+6)^3 := by
    have h := Finset.card_image_le (s := W) (f := fromSpace)
    have h' := card_vertexCandidates_le (walls U) norm (bound R)
    rw [card_walls] at h'
    exact h.trans h'
  refine ⟨V, hW, fun S hSU => ?_⟩
  obtain ⟨C, hsize, hv, hc⟩ := H S R hR
  have hwall : walls S ⊆ walls U := by
    intro w hw
    cases w with
    | inl p => simpa [walls] using hSU (by simpa [walls] using hw)
    | inr p => simp [walls]
  let e : ↥C ≃ Fin C.card := Fintype.equivFinOfCardEq (by simp)
  let v (j : Fin C.card) := (e.symm j).val
  have hCV (j : Fin C.card) (i : Fin 4) : fromSpace (v j i) ∈ V := by
    obtain ⟨σ, hσ⟩ := hv (v j) (e.symm j).property
    have hn : ∀ a ∈ walls S, sign (σ a) ≠ 0 := by
      intro a _
      cases σ a <;> simp [sign]
    have hx := extremePoints_signed_subset_vertexCandidates hwall norm (bound R)
      (fun a => sign (σ a)) hn (hσ i)
    exact Finset.mem_image_of_mem _ hx
  let z (j : Fin C.card) (i : Fin 4) : ↥V := ⟨fromSpace (v j i), hCV j i⟩
  refine ⟨C.card, z, hsize, ?_, ?_⟩
  · intro j
    apply Finset.disjoint_left.mpr
    intro p hp hc'
    obtain ⟨σ, hσ⟩ := hv (v j) (e.symm j).property
    obtain ⟨_, ⟨i, hi⟩, ⟨i', hi'⟩⟩ := Finset.mem_filter.mp hc'
    have he (k : Fin 4) : sign (σ (.inl p))*score p ((z j k).val) ≤ 0 := by
      have hmemb : (Sum.inl p : Wall) ∈ walls S := by simp [walls, hp]
      have hk := mem_chamber.mp (extremePoints_subset (hσ k)) (.inl p) hmemb
      simpa only [wallScore, score_probe, z] using hk
    rcases hσ₀ : σ (.inl p) with _ | _
    · have h := he i
      simp [hσ₀, sign] at h
      exact (not_le_of_gt hi) h
    · have h := he i'
      simp [hσ₀, sign] at h
      exact (not_le_of_gt hi') h
  · intro q hq
    obtain ⟨v₀, hv₀, w, hw, hs, hsum⟩ := hc (toSpace q) (hRF q hq)
    refine ⟨e ⟨v₀,hv₀⟩, w, ?_⟩
    simpa only [z, v, Equiv.symm_apply_apply, fromSpace_toSpace] using induced_barycenter hw hs hsum

/-- This entry point lists the sole remaining geometric input explicitly. -/
theorem cubicTranslationMean_of_chamberTetrahedra (h : ChamberTetrahedra) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Polynomial ℝ), P.natDegree = 3 →
      ∀ (M : ℤ), 1 ≤ M → ∀ B : Finset ℤ, B ⊆ Finset.Icc 1 M → 1 ≤ B.card →
      ∀ T : Finset ℝ, T.card = B.card ^ 2 →
        (∑ t ∈ T, (GoldbachAveragePolynomial.count P B t : ℝ)) / T.card ≤
          C * (M : ℝ)^ε * (B.card : ℝ)^5 :=
  GoldbachAveragePolynomial.cubicTranslationMean
    (GoldbachAverageCutting.quadraticIncidence_of_raw_cuttings
      (rawQuadraticCuttings_of_cover (coefficientCover_of_tetrahedra h))) ε hε

end

end GoldbachAverageChamberCover

#print axioms GoldbachAverageChamberCover.coefficientCover_of_tetrahedra
#print axioms GoldbachAverageChamberCover.cubicTranslationMean_of_chamberTetrahedra
