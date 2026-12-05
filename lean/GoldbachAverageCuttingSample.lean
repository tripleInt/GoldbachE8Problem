import GoldbachAverageConflicts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

namespace GoldbachAverageCuttingSample

open GoldbachAverageConflicts

noncomputable section

/-- For a basis of at most `(m+6)^3` candidate vertices, a deterministic
sample with at most `80 * r * log (2*m) / log 2` probes controls all
constant-size cells whose vertices have a single weak sample sign. -/
theorem sample_small {ι V : Type*} [DecidableEq ι] (U : Finset ι) (V₀ : Finset V)
    (score : ι → V → ℝ) {r : ℝ} (hr : 1 ≤ r) (hm : r ≤ U.card)
    (hV : V₀.card ≤ (U.card + 6)^3) :
    ∃ S ⊆ U, (S.card : ℝ) ≤ (80 / Real.log 2) * r * Real.log (2*U.card) ∧
      ∀ v : Fin 4 → ↥V₀, Disjoint S (conflicts U score (fun i => (v i).val)) →
        ((conflicts U score (fun i => (v i).val)).card : ℝ) ≤ U.card / r := by
  classical
  let M : ℝ := U.card
  let k : ℕ := ⌈12 * Real.log (M + 6) / Real.log 2⌉₊ + 1
  let b : ℕ := ⌈r⌉₊
  have hM : 1 ≤ M := hr.trans hm
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ 12 * Real.log (M+6) / Real.log 2 := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) htwo.le
  have hb : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith : 0 < r) (Nat.le_ceil r))
  have hk₁ : 12 * Real.log (M+6) / Real.log 2 < (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith [Nat.le_ceil (12 * Real.log (M+6) / Real.log 2)]
  have hk₂ : V₀.card^4 < 2^k := by
    have hbound : ((V₀.card : ℝ)^4) ≤ (M+6)^12 := by
      calc
        _ ≤ ((M+6)^3)^4 := pow_le_pow_left₀ (by positivity) (by dsimp [M]; exact_mod_cast hV) _
        _ = _ := by rw [← pow_mul]
    have hpos : 0 < M + 6 := by linarith
    have hlt : (M+6)^12 < (2 : ℝ)^k := by
      apply (Real.log_lt_log_iff (pow_pos hpos _) (pow_pos (by norm_num) _)).mp
      rw [Real.log_pow, Real.log_pow]
      simpa only [Nat.cast_ofNat] using (div_lt_iff₀ htwo).mp hk₁
    exact_mod_cast hbound.trans_lt hlt
  have hU : U.Nonempty := by
    apply Finset.card_pos.mp
    exact Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one hM)
  obtain ⟨S, hS, hcard, hconf⟩ := sample_conflicts hU V₀ score hb hk₂
  refine ⟨S, hS, ?_, ?_⟩
  · have hb' : (b : ℝ) ≤ 2*r := le_trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ r)).le (by linarith)
    have hMk : Real.log (M+6) ≤ 3*Real.log (2*M) := by
      have hM' : M+6 ≤ (2*M)^3 := by
        have hh : 1 ≤ M^2 := one_le_pow₀ hM
        have hg := mul_le_mul_of_nonneg_right hh (show 0 ≤ M by linarith)
        nlinarith only [hg, hM]
      have hlogm := Real.log_le_log (by linarith : 0 < M+6) hM'
      rw [Real.log_pow] at hlogm
      norm_num at hlogm ⊢
      exact hlogm
    have hC : Real.log 2 ≤ Real.log (2*M) := Real.log_le_log (by norm_num) (by linarith)
    have hk₃ : (k : ℝ) ≤ 40 / Real.log 2 * Real.log (2*M) := by
      have H := (Nat.ceil_lt_add_one hlog).le
      dsimp [k]
      push_cast
      have H₁ : 12*Real.log (M+6) / Real.log 2 + 1 + 1 ≤
          40 / Real.log 2 * Real.log (2*M) := by
        have H₂ : 12*Real.log (M+6) + 2*Real.log 2 ≤ 40*Real.log (2*M) := by
          linarith [htwo]
        calc
          _ = (12*Real.log (M+6) + 2*Real.log 2) / Real.log 2 := by field_simp; ring
          _ ≤ (40*Real.log (2*M)) / Real.log 2 := div_le_div_of_nonneg_right H₂ htwo.le
          _ = _ := by ring
      linarith only [H, H₁]
    calc
      (S.card : ℝ) ≤ (b : ℝ)*(k : ℝ) := by exact_mod_cast hcard
      _ ≤ (2*r)*(40 / Real.log 2 * Real.log (2*M)) :=
        mul_le_mul hb' hk₃ (by positivity) (by linarith)
      _ = _ := by ring
  · intro v hv
    apply (le_div_iff₀ (by linarith : 0 < r)).mpr
    have hle : r ≤ (b : ℝ) := Nat.le_ceil r
    have hlt : (b : ℝ) * ((conflicts U score (fun i => (v i).val)).card : ℝ) < M := by
      dsimp only [M]
      exact_mod_cast hconf v hv
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hlt.le

end

end GoldbachAverageCuttingSample

#print axioms GoldbachAverageCuttingSample.sample_small
