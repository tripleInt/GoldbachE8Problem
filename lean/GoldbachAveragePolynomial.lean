import GoldbachAverageTranslation
import Mathlib.Algebra.Polynomial.Eval.Degree

open scoped BigOperators

namespace GoldbachAveragePolynomial

open GoldbachAverageTrajectory
open GoldbachAverageTranslation (QuadraticIncidence)

noncomputable section

/-- The four coefficients of a genuine real cubic, with its nonzero leading term. -/
def cubicOfPolynomial (P : Polynomial ℝ) (hP : P.natDegree = 3) : Cubic where
  a := P.coeff 3
  b := P.coeff 2
  c := P.coeff 1
  d := P.coeff 0
  ha := by
    have hne : P ≠ 0 := by
      intro h
      subst P
      simp at hP
    rw [← hP, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne

theorem eval_cubicOfPolynomial (P : Polynomial ℝ) (hP : P.natDegree = 3) (x : ℝ) :
    (cubicOfPolynomial P hP).eval x = P.eval x := by
  rw [Polynomial.eval_eq_sum_range, hP]
  norm_num [cubicOfPolynomial, Cubic.eval, Finset.sum_range_succ]
  ring

/-- Ordinary ordered eight-variable collisions after adding t to every input.
    The indices are the original inputs; adding the same real t is injective. -/
def count (P : Polynomial ℝ) (B : Finset ℤ) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Tuple B × Tuple B =>
    (∑ i, P.eval ((p.1 i : ℤ) + t)) = ∑ i, P.eval ((p.2 i : ℤ) + t)).card

theorem count_eq_energy (P : Polynomial ℝ) (hP : P.natDegree = 3) (B : Finset ℤ) (t : ℝ) :
    count P B t = energy B (cubicOfPolynomial P hP) t := by
  classical
  simp only [count, energy, translatedSum, eval_cubicOfPolynomial, add_comm]

/-- The manuscript's translation average, with the real quadratic incidence
    estimate as the sole remaining mathematical hypothesis. -/
theorem cubicTranslationMean (hinc : QuadraticIncidence) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Polynomial ℝ), P.natDegree = 3 →
      ∀ (M : ℤ), 1 ≤ M → ∀ B : Finset ℤ, B ⊆ Finset.Icc 1 M → 1 ≤ B.card →
      ∀ T : Finset ℝ, T.card = B.card ^ 2 →
        (∑ t ∈ T, (count P B t : ℝ)) / T.card ≤ C * (M : ℝ)^ε * (B.card : ℝ)^5 := by
  obtain ⟨C, hC, hmean⟩ := GoldbachAverageTranslation.cubicTranslationMean hinc ε hε
  refine ⟨C, hC, ?_⟩
  intro P hP M hM B hB hK T hT
  simpa only [count_eq_energy P hP B] using hmean (cubicOfPolynomial P hP) M hM B hB hK T hT

end

end GoldbachAveragePolynomial

#print axioms GoldbachAveragePolynomial.cubicTranslationMean

