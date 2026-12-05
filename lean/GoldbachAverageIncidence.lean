import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import GoldbachAverageTrajectory

namespace GoldbachAverageIncidence

open Polynomial
open scoped BigOperators

/-- The coefficients are stored in descending order. -/
abbrev Quadratic := ℝ × ℝ × ℝ

def value (q : Quadratic) (t : ℝ) : ℝ :=
  q.1 * t ^ 2 + q.2.1 * t + q.2.2

theorem card_agreements_le_two (u v : Quadratic) (huv : u ≠ v) (T : Finset ℝ) :
    (T.filter fun t => value u t = value v t).card ≤ 2 := by
  classical
  let p : ℝ[X] := monomial 2 (u.1 - v.1) +
    monomial 1 (u.2.1 - v.2.1) + monomial 0 (u.2.2 - v.2.2)
  have hp : p ≠ 0 := by
    intro h
    apply huv
    have h₂ := congrArg (fun f : ℝ[X] => f.coeff 2) h
    have h₁ := congrArg (fun f : ℝ[X] => f.coeff 1) h
    have h₀ := congrArg (fun f : ℝ[X] => f.coeff 0) h
    simp [p, coeff_monomial] at h₂ h₁ h₀
    exact Prod.ext (sub_eq_zero.mp h₂) (Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₀))
  have hd : p.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    have hi2 : i ≠ 2 := by omega
    simp [p, coeff_monomial, coeff_C, Ne.symm hi1, Ne.symm hi2, hi0]
  apply le_trans (card_le_degree_of_subset_roots ?_) hd
  intro t hmem
  have hzero : p.eval t = 0 := by
    have h := (Finset.mem_filter.mp (Finset.mem_def.mpr hmem)).2
    simp [p, eval_monomial, value] at h ⊢
    linear_combination h
  exact (mem_roots hp).mpr hzero

noncomputable def orderedAgreements {α : Type*}
    (U : Finset α) (q : α → Quadratic) (T : Finset ℝ) : ℕ :=
  ∑ u ∈ U, ∑ v ∈ U, (T.filter fun t => value (q u) t = value (q v) t).card

theorem orderedAgreements_le {α : Type*} (U : Finset α) (q : α → Quadratic)
    (T : Finset ℝ) (W : ℕ)
    (hW : ∀ u ∈ U, (U.filter fun v => q u = q v).card ≤ W) :
    orderedAgreements U q T ≤ W * U.card * T.card + 2 * U.card ^ 2 := by
  classical
  unfold orderedAgreements
  have hrow (u : α) (hu : u ∈ U) :
      ∑ v ∈ U, (T.filter fun t => value (q u) t = value (q v) t).card ≤
        W * T.card + 2 * U.card := by
    calc
      _ ≤ ∑ v ∈ U, ((if q u = q v then T.card else 0) + 2) := by
        apply Finset.sum_le_sum
        intro v hv
        by_cases h : q u = q v
        · simp [h]
        · simpa [h] using card_agreements_le_two (q u) (q v) h T
      _ = (U.filter fun v => q u = q v).card * T.card + 2 * U.card := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        rw [Finset.sum_const, smul_eq_mul]
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm U.card 2]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hW u hu)) _
  calc
    _ ≤ ∑ _u ∈ U, (W * T.card + 2 * U.card) := Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]; ring

theorem sum_card_equal_pairs_le {α : Type*} (U : Finset α) (q : α → Quadratic)
    (T : Finset ℝ) (W : ℕ)
    (hW : ∀ u ∈ U, (U.filter fun v => q u = q v).card ≤ W) :
    (∑ t ∈ T, ((U ×ˢ U).filter fun uv => value (q uv.1) t = value (q uv.2) t).card) ≤
      W * U.card * T.card + 2 * U.card ^ 2 := by
  classical
  convert orderedAgreements_le U q T W hW using 1
  unfold orderedAgreements
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

open GoldbachAverageTrajectory

theorem weight_le_two_mul_sq (B : Finset ℤ) (s : Moment) :
    weight B s ≤ 2 * B.card ^ 2 := by
  classical
  let label (x : Tuple B) : (↥B × ↥B) × Bool :=
    ((x 0, x 1), decide ((x 2 : ℤ) ≤ (x 3 : ℤ)))
  have hcard : (Finset.univ : Finset ((↥B × ↥B) × Bool)).card = 2 * B.card ^ 2 := by
    simp [Fintype.card_prod, pow_two, Nat.mul_comm]
  rw [← hcard]
  unfold weight
  apply Finset.card_le_card_of_injOn label
  · intro x _
    exact Finset.mem_univ _
  · intro x hx y hy hlabel
    have hm := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have h0 : x 0 = y 0 := congrArg (fun l => l.1.1) hlabel
    have h1 : x 1 = y 1 := congrArg (fun l => l.1.2) hlabel
    have horder : decide ((x 2 : ℤ) ≤ (x 3 : ℤ)) =
        decide ((y 2 : ℤ) ≤ (y 3 : ℤ)) := congrArg Prod.snd hlabel
    have hs : (x 2 : ℤ) + x 3 = (y 2 : ℤ) + y 3 := by
      have h := congrArg Prod.fst hm
      simp only [powerSums, Fin.sum_univ_four, h0, h1] at h
      linarith
    have hsquares : (x 2 : ℤ) ^ 2 + (x 3 : ℤ) ^ 2 =
        (y 2 : ℤ) ^ 2 + (y 3 : ℤ) ^ 2 := by
      have h := congrArg (fun m => m.2.1) hm
      simp only [powerSums, Fin.sum_univ_four, h0, h1] at h
      linarith
    have hprod : (x 2 : ℤ) * x 3 = (y 2 : ℤ) * y 3 := by
      nlinarith [congrArg (fun z : ℤ => z ^ 2) hs]
    have hzero : ((x 2 : ℤ) - y 2) * ((x 2 : ℤ) - y 3) = 0 := by
      linear_combination (x 2 : ℤ) * hs - hprod
    have h2 : (x 2 : ℤ) = y 2 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact sub_eq_zero.mp h
      · have hx2 : (x 2 : ℤ) = y 3 := sub_eq_zero.mp h
        have hx3 : (x 3 : ℤ) = y 2 := by linarith
        rw [hx2, hx3] at horder
        by_cases hle : (y 2 : ℤ) ≤ y 3
        · exact hx2.trans (le_antisymm (by simpa [hle] using horder) hle)
        · have hge : (y 3 : ℤ) ≤ y 2 := le_of_lt (lt_of_not_ge hle)
          simp [hle, hge] at horder
    have h3 : (x 3 : ℤ) = y 3 := by linarith
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact Subtype.ext h2
    · exact Subtype.ext h3

/-- Pairwise intersection counting gives an unconditional sixth-power mean bound. -/
theorem cubic_template_total_energy_le (P : Cubic) (B : Finset ℤ) (T : Finset ℝ)
    (hT : T.card = B.card ^ 2) : (∑ t ∈ T, energy B P t) ≤ 4 * B.card ^ 6 * T.card := by
  classical
  let q (x : Tuple B) : Quadratic :=
    (quadraticCoeff P (powerSums x), linearCoeff P (powerSums x),
      constantCoeff P (powerSums x))
  let U : Finset (Tuple B) := Finset.univ
  have hU : U.card = B.card ^ 4 := by simp [U]
  have hW : ∀ u ∈ U, (U.filter fun v => q u = q v).card ≤ 2 * B.card ^ 2 := by
    intro u _
    have hf : (U.filter fun v => q u = q v) =
        U.filter (fun v => powerSums v = powerSums u) := by
      ext v
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor
      · intro hv
        symm
        exact eq_of_coefficients P (congrArg Prod.fst hv)
          (congrArg (fun l => l.2.1) hv) (congrArg (fun l => l.2.2) hv)
      · intro hv
        simp [q, hv]
    rw [hf]
    exact weight_le_two_mul_sq B (powerSums u)
  have he (t : ℝ) : energy B P t =
      ((U ×ˢ U).filter fun uv => value (q uv.1) t = value (q uv.2) t).card := by
    unfold energy
    congr 1
    ext uv
    simp only [U, Finset.univ_product_univ, Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ trajectory P (powerSums uv.1) t = trajectory P (powerSums uv.2) t
    rw [trajectory_powerSums, trajectory_powerSums, sub_left_inj]
  calc
    _ = ∑ t ∈ T, ((U ×ˢ U).filter fun uv => value (q uv.1) t = value (q uv.2) t).card := by
      simp only [he]
    _ ≤ (2 * B.card ^ 2) * U.card * T.card + 2 * U.card ^ 2 :=
      sum_card_equal_pairs_le U q T _ hW
    _ = _ := by rw [hU, hT]; ring

end GoldbachAverageIncidence

#print axioms GoldbachAverageIncidence.cubic_template_total_energy_le
