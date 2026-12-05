import GoldbachAverageIncidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GoldbachAverageLens

open GoldbachAverageIncidence (Quadratic value)

noncomputable section

/-- The interval between two agreement times, oriented with the upper graph first. -/
structure Lens (f g : Quadratic) where
  left : ℝ
  right : ℝ
  left_lt_right : left < right
  leading_lt : f.1 < g.1
  agrees_left : value f left = value g left
  agrees_right : value f right = value g right

variable {f g h k : Quadratic}

/-- Non-overlapping consecutive intervals, allowing a common endpoint. -/
def Precedes (a : Lens f g) (b : Lens h k) : Prop := a.right ≤ b.left

def Separate (a : Lens f g) (b : Lens h k) : Prop := Precedes a b ∨ Precedes b a

def Lens.mid (a : Lens f g) : ℝ := (a.left + a.right) / 2

theorem Lens.left_lt_mid (a : Lens f g) : a.left < a.mid := by
  unfold Lens.mid
  linarith [a.left_lt_right]

theorem Lens.mid_lt_right (a : Lens f g) : a.mid < a.right := by
  unfold Lens.mid
  linarith [a.left_lt_right]

theorem precedes_trans {f' g' : Quadratic} {a : Lens f g} {b : Lens h k}
    {c : Lens f' g'} (hab : Precedes a b) (hbc : Precedes b c) : Precedes a c :=
  hab.trans (b.left_lt_right.le.trans hbc)

theorem mid_lt_of_precedes {a : Lens f g} {b : Lens h k} (hab : Precedes a b) :
    a.mid < b.mid :=
  a.mid_lt_right.trans (hab.trans_lt b.left_lt_mid)

theorem mid_lt_or_lt_of_separate {a : Lens f g} {b : Lens h k} (hab : Separate a b) :
    a.mid < b.mid ∨ b.mid < a.mid :=
  hab.imp mid_lt_of_precedes mid_lt_of_precedes

theorem separate_symm {a : Lens f g} {b : Lens h k} (hab : Separate a b) :
    Separate b a := hab.symm

theorem Lens.value_sub_factor (a : Lens f g) (x : ℝ) :
    value f x - value g x = (f.1 - g.1) * (x - a.left) * (x - a.right) := by
  let b := f.2.1 - g.2.1 + (f.1 - g.1) * (a.left + a.right)
  let c := f.2.2 - g.2.2 - (f.1 - g.1) * a.left * a.right
  have heq (t : ℝ) : value f t - value g t -
      (f.1 - g.1) * (t - a.left) * (t - a.right) = b * t + c := by
    dsimp [b, c, value]
    ring
  have hl : b * a.left + c = 0 := by
    rw [← heq, a.agrees_left]
    ring
  have hr : b * a.right + c = 0 := by
    rw [← heq, a.agrees_right]
    ring
  have hz : b * (a.right - a.left) = 0 := by
    linear_combination hr - hl
  have hb : b = 0 := (mul_eq_zero.mp hz).resolve_right
    (sub_ne_zero.mpr (ne_of_gt a.left_lt_right))
  have hc : c = 0 := by simpa [hb] using hl
  have hx : value f x - value g x -
      (f.1 - g.1) * (x - a.left) * (x - a.right) = 0 := by
    simpa [hb, hc] using heq x
  exact sub_eq_zero.mp hx

theorem Lens.above_inside (a : Lens f g) {x : ℝ} (hl : a.left < x) (hr : x < a.right) :
    value g x < value f x := by
  apply sub_pos.mp
  rw [a.value_sub_factor]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr a.leading_lt)
    (sub_pos.mpr hl)) (sub_neg.mpr hr)

theorem Lens.below_outside (a : Lens f g) {x : ℝ} (hx : x ≤ a.left ∨ a.right ≤ x) :
    value f x ≤ value g x := by
  apply sub_nonpos.mp
  rw [a.value_sub_factor, mul_assoc]
  apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a.leading_lt.le)
  rcases hx with hl | hr
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
      (sub_nonpos.mpr (hl.trans a.left_lt_right.le))
  · exact mul_nonneg (sub_nonneg.mpr (a.left_lt_right.le.trans hr)) (sub_nonneg.mpr hr)

theorem Lens.above_at_mid (a : Lens f g) : value g a.mid < value f a.mid :=
  a.above_inside a.left_lt_mid a.mid_lt_right

theorem Lens.below_at_other_mid {a : Lens f g} {b : Lens h k} (hab : Separate a b) :
    value g b.mid ≥ value f b.mid := by
  rcases hab with hab | hba
  · exact a.below_outside (Or.inr (hab.trans b.left_lt_mid.le))
  · exact a.below_outside (Or.inl (b.mid_lt_right.le.trans hba))

/-- Quadratic graphs cannot alternate strictly four times. The third divided
difference vanishes after multiplication by the positive Vandermonde product. -/
theorem no_alternating_four {f g : Quadratic} {x₀ x₁ x₂ x₃ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h₀ : value g x₀ < value f x₀) (h₁ : value f x₁ < value g x₁)
    (h₂ : value g x₂ < value f x₂) (h₃ : value f x₃ < value g x₃) : False := by
  let w₀ := (x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂)
  let w₁ := (x₂ - x₀) * (x₃ - x₀) * (x₃ - x₂)
  let w₂ := (x₁ - x₀) * (x₃ - x₀) * (x₃ - x₁)
  let w₃ := (x₁ - x₀) * (x₂ - x₀) * (x₂ - x₁)
  have hw₀ : 0 < w₀ := mul_pos (mul_pos (sub_pos.mpr h12) (sub_pos.mpr (h12.trans h23)))
    (sub_pos.mpr h23)
  have hw₁ : 0 < w₁ := mul_pos (mul_pos (sub_pos.mpr (h01.trans h12))
    (sub_pos.mpr (h01.trans (h12.trans h23)))) (sub_pos.mpr h23)
  have hw₂ : 0 < w₂ := mul_pos (mul_pos (sub_pos.mpr h01)
    (sub_pos.mpr (h01.trans (h12.trans h23)))) (sub_pos.mpr (h12.trans h23))
  have hw₃ : 0 < w₃ := mul_pos (mul_pos (sub_pos.mpr h01) (sub_pos.mpr (h01.trans h12)))
    (sub_pos.mpr h12)
  have heq : w₀ * (value f x₀ - value g x₀) - w₁ * (value f x₁ - value g x₁) +
      w₂ * (value f x₂ - value g x₂) - w₃ * (value f x₃ - value g x₃) = 0 := by
    dsimp [w₀, w₁, w₂, w₃, value]
    ring
  linarith only [heq, mul_pos hw₀ (sub_pos.mpr h₀), mul_neg_of_pos_of_neg hw₁ (sub_neg.mpr h₁),
    mul_pos hw₂ (sub_pos.mpr h₂), mul_neg_of_pos_of_neg hw₃ (sub_neg.mpr h₃)]

theorem source_lt_of_separate {a : Lens f h} {c : Lens g h} (hac : Separate a c) :
    value g a.mid < value f a.mid :=
  (c.below_at_other_mid hac.symm).trans_lt a.above_at_mid

theorem target_lt_of_separate {a : Lens f h} {b : Lens f k} (hab : Separate a b) :
    value h a.mid < value k a.mid :=
  a.above_at_mid.trans_le (b.below_at_other_mid hab.symm)

/-- Two sources that encounter the two target lenses in the same order cannot
both precede the other source on the two targets. -/
theorem not_concordant (a : Lens f h) (b : Lens f k) (c : Lens g h) (d : Lens g k)
    (hab : Precedes a b) (hcd : Precedes c d) (hac : Separate a c) (hbd : Separate b d)
    (h₀ : a.mid < c.mid) (h₁ : b.mid < d.mid) : False := by
  have aSource := source_lt_of_separate hac
  have bSource := source_lt_of_separate hbd
  have cSource := source_lt_of_separate hac.symm
  have dSource := source_lt_of_separate hbd.symm
  have aTarget := target_lt_of_separate (Or.inl hab)
  have bTarget := target_lt_of_separate (Or.inr hab)
  have cTarget := target_lt_of_separate (Or.inl hcd)
  have dTarget := target_lt_of_separate (Or.inr hcd)
  rcases lt_trichotomy c.mid b.mid with hcb | heq | hbc
  · exact no_alternating_four h₀ hcb h₁ aSource cSource bSource dSource
  · rw [heq] at cSource
    exact (lt_asymm bSource cSource)
  · exact no_alternating_four (mid_lt_of_precedes hab) hbc (mid_lt_of_precedes hcd)
      aTarget bTarget cTarget dTarget

theorem shared_target_order_switch {a : Lens f h} {b : Lens f k} {c : Lens g h} {d : Lens g k}
    (hab : Precedes a b) (hcd : Precedes c d) (hac : Separate a c) (hbd : Separate b d) :
    a.mid < c.mid ↔ d.mid < b.mid := by
  constructor
  · intro h₀
    rcases mid_lt_or_lt_of_separate hbd with h₁ | h₁
    · exact (not_concordant a b c d hab hcd hac hbd h₀ h₁).elim
    · exact h₁
  · intro h₁
    rcases mid_lt_or_lt_of_separate hac with h₀ | h₀
    · exact h₀
    · exact (not_concordant c d a b hcd hab hac.symm hbd.symm h₀ h₁).elim

/-- The linear orders of target lenses along two source graphs have no common
ordered subsequence of length three, whenever the lenses on every shared graph
have disjoint interiors. -/
theorem no_three_common_order {j : Quadratic}
    {a₀ : Lens f h} {a₁ : Lens f k} {a₂ : Lens f j}
    {b₀ : Lens g h} {b₁ : Lens g k} {b₂ : Lens g j}
    (ha₀₁ : Precedes a₀ a₁) (ha₁₂ : Precedes a₁ a₂)
    (hb₀₁ : Precedes b₀ b₁) (hb₁₂ : Precedes b₁ b₂)
    (h₀ : Separate a₀ b₀) (h₁ : Separate a₁ b₁) (h₂ : Separate a₂ b₂) : False := by
  have e01 := shared_target_order_switch ha₀₁ hb₀₁ h₀ h₁
  have e02 := shared_target_order_switch (precedes_trans ha₀₁ ha₁₂)
    (precedes_trans hb₀₁ hb₁₂) h₀ h₂
  have e12 := shared_target_order_switch ha₁₂ hb₁₂ h₁ h₂
  rcases mid_lt_or_lt_of_separate h₀ with h₀lt | h₀gt
  · have h₂gt := e02.mp h₀lt
    have h₁lt := e12.mpr h₂gt
    exact lt_asymm h₁lt (e01.mp h₀lt)
  · have h₁lt : a₁.mid < b₁.mid := by
      rcases mid_lt_or_lt_of_separate h₁ with h₁lt | h₁gt
      · exact h₁lt
      · exact (lt_asymm h₀gt (e01.mpr h₁gt)).elim
    exact lt_asymm h₀gt (e02.mpr (e12.mp h₁lt))

end

end GoldbachAverageLens

#print axioms GoldbachAverageLens.no_three_common_order

