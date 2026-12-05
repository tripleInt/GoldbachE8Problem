import GoldbachAverageWeakMatching
import GoldbachAverageArcLenses

/-! Weak incidence for quadratic graphs from the proved lens-matching bound. -/

open scoped BigOperators

namespace GoldbachAverageCutting

theorem quadraticArcMatching : QuadraticArcMatching := by
  classical
  refine ⟨46, 0, by norm_num, le_rfl, ?_⟩
  intro F U _ _ M hm hd
  simpa only [Real.rpow_zero, mul_one] using GoldbachAverageArcLenses.matching_card_le M hm hd

theorem weakQuadraticIncidence : WeakQuadraticIncidence :=
  weakQuadraticIncidence_of_arcMatching quadraticArcMatching

theorem quadraticIncidence_of_raw_cuttings (h : RawQuadraticCuttings) :
    GoldbachAverageTranslation.QuadraticIncidence :=
  quadraticIncidence_of_cuttings h weakQuadraticIncidence

theorem cubicTranslationMean_of_raw_cuttings (h : RawQuadraticCuttings) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : GoldbachAverageTrajectory.Cubic) (M : ℤ), 1 ≤ M →
      ∀ (B : Finset ℤ), B ⊆ Finset.Icc 1 M → 1 ≤ B.card →
      ∀ (T : Finset ℝ), T.card = B.card^2 →
      (∑ t ∈ T, (GoldbachAverageTrajectory.energy B P t : ℝ))/T.card ≤
        A*(M : ℝ)^ε*(B.card : ℝ)^5 :=
  cubicTranslationMean_of_cuttings h weakQuadraticIncidence ε hε

end GoldbachAverageCutting

#print axioms GoldbachAverageCutting.weakQuadraticIncidence
#print axioms GoldbachAverageCutting.quadraticIncidence_of_raw_cuttings
#print axioms GoldbachAverageCutting.cubicTranslationMean_of_raw_cuttings
