import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Polynomial

namespace GoldbachAverageTrajectory

noncomputable section

structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : a ≠ 0

def Cubic.eval (P : Cubic) (x : ℝ) : ℝ :=
  P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d

abbrev Tuple (B : Finset ℤ) := Fin 4 → ↥B
abbrev Moment := ℤ × ℤ × ℤ

def powerSums {B : Finset ℤ} (x : Tuple B) : Moment :=
  (∑ i, (x i : ℤ), ∑ i, (x i : ℤ) ^ 2, ∑ i, (x i : ℤ) ^ 3)

def quadraticCoeff (P : Cubic) (s : Moment) : ℝ := 3 * P.a * s.1
def linearCoeff (P : Cubic) (s : Moment) : ℝ := 3 * P.a * s.2.1 + 2 * P.b * s.1
def constantCoeff (P : Cubic) (s : Moment) : ℝ := P.a * s.2.2 + P.b * s.2.1 + P.c * s.1

def trajectory (P : Cubic) (s : Moment) (t : ℝ) : ℝ :=
  quadraticCoeff P s * t ^ 2 + linearCoeff P s * t + constantCoeff P s

def translatedSum {B : Finset ℤ} (P : Cubic) (t : ℝ) (x : Tuple B) : ℝ :=
  ∑ i, P.eval (t + ((x i : ℤ) : ℝ))

theorem trajectory_powerSums {B : Finset ℤ} (P : Cubic) (t : ℝ) (x : Tuple B) :
    trajectory P (powerSums x) t = translatedSum P t x - 4 * P.eval t := by
  simp only [trajectory, quadraticCoeff, linearCoeff, constantCoeff, powerSums,
    translatedSum, Cubic.eval, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Int.cast_add, Int.cast_pow, Int.cast_zero]
  ring

theorem eq_of_coefficients (P : Cubic) {s u : Moment}
    (h₂ : quadraticCoeff P s = quadraticCoeff P u)
    (h₁ : linearCoeff P s = linearCoeff P u)
    (h₀ : constantCoeff P s = constantCoeff P u) : s = u := by
  have hfirst : (s.1 : ℝ) = (u.1 : ℝ) := by
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) P.ha) h₂
  have hsecond : (s.2.1 : ℝ) = (u.2.1 : ℝ) := by
    unfold linearCoeff at h₁
    rw [hfirst] at h₁
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) P.ha) (add_right_cancel h₁)
  have hthird : (s.2.2 : ℝ) = (u.2.2 : ℝ) := by
    unfold constantCoeff at h₀
    rw [hfirst, hsecond] at h₀
    exact mul_left_cancel₀ P.ha (add_right_cancel (add_right_cancel h₀))
  exact Prod.ext (Int.cast_injective hfirst)
    (Prod.ext (Int.cast_injective hsecond) (Int.cast_injective hthird))

def trajectoryPolynomial (P : Cubic) (s : Moment) : ℝ[X] :=
  C (quadraticCoeff P s) * X ^ 2 + C (linearCoeff P s) * X + C (constantCoeff P s)

theorem trajectoryPolynomial_injective (P : Cubic) :
    Function.Injective (trajectoryPolynomial P) := by
  intro s u h
  apply eq_of_coefficients P
  · simpa [trajectoryPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] using
      congrArg (fun p : ℝ[X] => p.coeff 2) h
  · simpa [trajectoryPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] using
      congrArg (fun p : ℝ[X] => p.coeff 1) h
  · simpa [trajectoryPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] using
      congrArg (fun p : ℝ[X] => p.coeff 0) h

theorem trajectoryPolynomial_natDegree_le (P : Cubic) (s : Moment) :
    (trajectoryPolynomial P s).natDegree ≤ 2 := by
  unfold trajectoryPolynomial
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ 2)
    exact (natDegree_C_mul_le _ X).trans (by simp)
  · simp

def meetingTimes (P : Cubic) (s u : Moment) : Finset ℝ := by
  classical
  exact (trajectoryPolynomial P s - trajectoryPolynomial P u).roots.toFinset

theorem mem_meetingTimes (P : Cubic) {s u : Moment} (hne : s ≠ u) (t : ℝ) :
    t ∈ meetingTimes P s u ↔ trajectory P s t = trajectory P u t := by
  classical
  unfold meetingTimes
  rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr (fun h =>
    hne (trajectoryPolynomial_injective P h))), IsRoot, eval_sub, sub_eq_zero]
  simp [trajectoryPolynomial, trajectory]

theorem card_meetingTimes_le (P : Cubic) (s u : Moment) :
    (meetingTimes P s u).card ≤ 2 := by
  unfold meetingTimes
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans
    (natDegree_sub_le_of_le (trajectoryPolynomial_natDegree_le P s)
      (trajectoryPolynomial_natDegree_le P u)))

theorem trajectory_injective (P : Cubic) : Function.Injective (trajectory P) := by
  intro s u h
  by_contra hne
  have hs : ({0, 1, 2} : Finset ℝ) ⊆ meetingTimes P s u := by
    intro t _
    exact (mem_meetingTimes P hne t).mpr (congrFun h t)
  have hc := (Finset.card_le_card hs).trans (card_meetingTimes_le P s u)
  norm_num at hc

def curves (B : Finset ℤ) : Finset Moment := Finset.univ.image (@powerSums B)

def weight (B : Finset ℤ) (s : Moment) : ℕ :=
  (Finset.univ.filter (fun x : Tuple B => powerSums x = s)).card

def outputs (B : Finset ℤ) (P : Cubic) (t : ℝ) : Finset ℝ := by
  classical
  exact (curves B).image (fun s => trajectory P s t)

def layer (B : Finset ℤ) (P : Cubic) (t y : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Tuple B => trajectory P (powerSums x) t = y)).card

def degree (B : Finset ℤ) (P : Cubic) (t y : ℝ) : ℕ := by
  classical
  exact ((curves B).filter (fun s => trajectory P s t = y)).card

def energy (B : Finset ℤ) (P : Cubic) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Tuple B × Tuple B =>
    translatedSum P t p.1 = translatedSum P t p.2)).card

theorem card_curves_le (B : Finset ℤ) : (curves B).card ≤ B.card ^ 4 := by
  unfold curves
  simpa [Fintype.card_fun] using (Finset.card_image_le (s := (Finset.univ : Finset (Tuple B)))
    (f := powerSums))

theorem layer_eq_sum_weight (B : Finset ℤ) (P : Cubic) (t y : ℝ) :
    layer B P t y = ∑ s ∈ (curves B).filter (fun s => trajectory P s t = y), weight B s := by
  classical
  unfold layer weight
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hx⟩, And.right⟩

theorem layer_le_mul_degree (B : Finset ℤ) (P : Cubic) (t y : ℝ) (D : ℕ)
    (hD : ∀ s ∈ curves B, weight B s ≤ D) : layer B P t y ≤ D * degree B P t y := by
  classical
  rw [layer_eq_sum_weight]
  calc
    _ ≤ ∑ _s ∈ (curves B).filter (fun s => trajectory P s t = y), D :=
      Finset.sum_le_sum fun s hs => hD s ((Finset.mem_filter.mp hs).1)
    _ = _ := by simp [degree, Nat.mul_comm]

theorem degree_le_layer (B : Finset ℤ) (P : Cubic) (t y : ℝ) :
    degree B P t y ≤ layer B P t y := by
  classical
  rw [layer_eq_sum_weight]
  unfold degree
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro s hs
  have hcurves := (Finset.mem_filter.mp hs).1
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hcurves
  exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩

theorem sum_degree (B : Finset ℤ) (P : Cubic) (t : ℝ) :
    (∑ y ∈ outputs B P t, degree B P t y) = (curves B).card := by
  classical
  unfold degree
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro s hs
  exact Finset.mem_image_of_mem _ hs

theorem sum_layer (B : Finset ℤ) (P : Cubic) (t : ℝ) :
    (∑ y ∈ outputs B P t, layer B P t y) = B.card ^ 4 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Tuple B))) (t := outputs B P t)
    (f := fun x => trajectory P (powerSums x) t) (by
      intro x _
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  simpa [layer, Fintype.card_fun] using h.symm

theorem energy_eq_sum (B : Finset ℤ) (P : Cubic) (t : ℝ) :
    energy B P t = ∑ y ∈ outputs B P t, layer B P t y ^ 2 := by
  classical
  let value : Tuple B → ℝ := fun x => trajectory P (powerSums x) t
  let D : Finset (Tuple B × Tuple B) :=
    Finset.univ.filter (fun p => translatedSum P t p.1 = translatedSum P t p.2)
  change D.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => value p.1) (t := outputs B P t)
    (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ p.1)))]
  apply Finset.sum_congr rfl
  intro y _
  have h :
      D.filter (fun p => value p.1 = y) =
        (Finset.univ.filter (fun x => value x = y)) ×ˢ
        (Finset.univ.filter (fun x => value x = y)) := by
    ext p
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    have heq : translatedSum P t p.1 = translatedSum P t p.2 ↔ value p.1 = value p.2 := by
      dsimp [value]
      rw [trajectory_powerSums, trajectory_powerSums, sub_left_inj]
    rw [heq]
    constructor
    · rintro ⟨hxy, hx⟩
      exact ⟨hx, hxy.symm.trans hx⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx.trans hy.symm, hx⟩
  rw [h, Finset.card_product, pow_two]
  rfl

private def cubicEquation (P : Cubic) (r : ℝ) : ℝ[X] :=
  C P.a * X ^ 3 + C P.b * X ^ 2 + C P.c * X + C (P.d - r)

private theorem cubicEquation_ne_zero (P : Cubic) (r : ℝ) : cubicEquation P r ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff 3) h
  exact P.ha (by simpa [cubicEquation, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] using hc)

private theorem cubicEquation_natDegree_le (P : Cubic) (r : ℝ) :
    (cubicEquation P r).natDegree ≤ 3 := by
  unfold cubicEquation
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ 3)
        ((natDegree_C_mul_X_pow_le _ 2).trans (by decide))
    · exact (natDegree_C_mul_le _ X).trans (by simp)
  · simp

theorem layer_le (B : Finset ℤ) (P : Cubic) (t y : ℝ) :
    layer B P t y ≤ 3 * B.card ^ 3 := by
  classical
  let firstThree : Tuple B → (Fin 3 → ↥B) := fun x i => x i.castSucc
  let F : Finset (Tuple B) := Finset.univ.filter (fun x =>
    trajectory P (powerSums x) t = y)
  change F.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := firstThree) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _u : Fin 3 → ↥B, 3 := by
      apply Finset.sum_le_sum
      intro u _
      let r := y + 4 * P.eval t - ∑ i, P.eval (t + ((u i : ℤ) : ℝ))
      let q := cubicEquation P r
      have hroot : (F.filter fun x => firstThree x = u).card ≤ q.roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun x => t + ((x (Fin.last 3) : ℤ) : ℝ))
        · intro x hx
          change x ∈ F.filter (fun x => firstThree x = u) at hx
          obtain ⟨hxF, hpref⟩ := Finset.mem_filter.mp hx
          have hvalue := (Finset.mem_filter.mp hxF).2
          rw [trajectory_powerSums] at hvalue
          rw [translatedSum, Fin.sum_univ_castSucc] at hvalue
          have hsum : (∑ i : Fin 3, P.eval (t + ((x i.castSucc : ℤ) : ℝ))) =
              ∑ i : Fin 3, P.eval (t + ((u i : ℤ) : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← congrFun hpref i]
          rw [hsum] at hvalue
          change _ ∈ q.roots.toFinset
          rw [Multiset.mem_toFinset, mem_roots (cubicEquation_ne_zero P r), IsRoot]
          have hlast : P.eval (t + ((x (Fin.last 3) : ℤ) : ℝ)) = r := by
            dsimp only [r]
            linarith only [hvalue]
          calc
            _ = P.eval (t + ((x (Fin.last 3) : ℤ) : ℝ)) - r := by
              simp only [cubicEquation, eval_add, eval_mul, eval_C, eval_pow, eval_X, Cubic.eval]
              ring
            _ = 0 := sub_eq_zero.mpr hlast
        · intro x hx z hz heq
          change x ∈ F.filter (fun x => firstThree x = u) at hx
          change z ∈ F.filter (fun x => firstThree x = u) at hz
          have hpref := ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hz).2).symm
          funext i
          refine Fin.lastCases ?_ (fun j => congrFun hpref j) i
          exact Subtype.ext (Int.cast_injective (add_left_cancel heq))
      exact hroot.trans (le_trans (Multiset.toFinset_card_le _)
        ((card_roots' q).trans (cubicEquation_natDegree_le P r)))
    _ = _ := by simp [Nat.mul_comm]

theorem degree_le (B : Finset ℤ) (P : Cubic) (t y : ℝ) :
    degree B P t y ≤ 3 * B.card ^ 3 :=
  (degree_le_layer B P t y).trans (layer_le B P t y)

end

end GoldbachAverageTrajectory
