import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import GoldbachAverageTrajectory
import GoldbachAverageIntegerFibres

/-! Finite summation in the translation-mean argument. -/

open scoped BigOperators

namespace GoldbachAverageTranslation

variable {ι : Type*}

noncomputable def highSquare (S : Finset ι) (deg : ι → ℕ) (R : ℕ) : ℝ :=
  open Classical in ∑ x ∈ S.filter (fun x => R ≤ deg x), (deg x : ℝ)^2

noncomputable def richCount (S : Finset ι) (deg : ι → ℕ) (R : ℕ) : ℕ :=
  open Classical in (S.filter (fun x => R ≤ deg x)).card

/-- The numerical inversion of the incidence estimate for a set of rich points.
The loss in the incidence input is `5*η/11`, which becomes `η` in the output. -/
theorem richBound_of_incidence {m n ρ C η : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hcut : 4*C < ρ)
    (hinc : ρ*m ≤ C * (m^(2/3 : ℝ)*n^(2/3 : ℝ) +
      m^(6/11 : ℝ)*n^(9/11+5*η/11 : ℝ) + m + n)) :
    m ≤ (4*C)^3 * n^2 / ρ^3 + (4*C)^(11/5 : ℝ)*n^(9/5+η : ℝ)*ρ^(-2-1/5 : ℝ)
      + 4*C*n/ρ := by
  rcases hm.eq_or_lt with rfl | hmpos
  · positivity
  have h₁ : 0 ≤ (4*C)^3 * n^2 / ρ^3 := by positivity
  have h₂ : 0 ≤ (4*C)^(11/5 : ℝ)*n^(9/5+η : ℝ)*ρ^(-2-1/5 : ℝ) := by positivity
  have h₃ : 0 ≤ 4*C*n/ρ := by positivity
  by_cases hfirst : ρ*m ≤ 4*C*(m^(2/3 : ℝ)*n^(2/3 : ℝ))
  · have hpow : m^(2/3 : ℝ)*m^(1/3 : ℝ) = m := by
      rw [← Real.rpow_add hmpos, show (2/3+1/3 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hcancel : ρ*m^(1/3 : ℝ) ≤ 4*C*n^(2/3 : ℝ) := by
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hmpos (2/3 : ℝ))).mp
      calc
        _ = ρ*(m^(2/3 : ℝ)*m^(1/3 : ℝ)) := by ring
        _ = ρ*m := by rw [hpow]
        _ ≤ _ := by convert hfirst using 1; ring
    have hdiv := (le_div_iff₀ hρ).mpr (by rwa [mul_comm] : m^(1/3 : ℝ)*ρ ≤ 4*C*n^(2/3 : ℝ))
    have hpow₃ := pow_le_pow_left₀ (show 0 ≤ m^(1/3 : ℝ) by positivity) hdiv 3
    have heq : (m^(1/3 : ℝ))^3 = m := by
      rw [← Real.rpow_mul_natCast hm, show ((1/3 : ℝ)*(3 : ℕ)) = 1 by norm_num,
        Real.rpow_one]
    rw [heq, div_pow, mul_pow, ← Real.rpow_mul_natCast hn,
      show ((2/3 : ℝ)*(3 : ℕ)) = 2 by norm_num, Real.rpow_ofNat] at hpow₃
    linarith only [hpow₃, h₂, h₃]
  by_cases hsecond : ρ*m ≤ 4*C*(m^(6/11 : ℝ)*n^(9/11+5*η/11 : ℝ))
  · have hpow : m^(6/11 : ℝ)*m^(5/11 : ℝ) = m := by
      rw [← Real.rpow_add hmpos, show (6/11+5/11 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hcancel : ρ*m^(5/11 : ℝ) ≤ 4*C*n^(9/11+5*η/11 : ℝ) := by
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hmpos (6/11 : ℝ))).mp
      calc
        _ = ρ*(m^(6/11 : ℝ)*m^(5/11 : ℝ)) := by ring
        _ = ρ*m := by rw [hpow]
        _ ≤ _ := by convert hsecond using 1; ring
    have hdiv := (le_div_iff₀ hρ).mpr (by rwa [mul_comm] :
      m^(5/11 : ℝ)*ρ ≤ 4*C*n^(9/11+5*η/11 : ℝ))
    have hpow' := Real.rpow_le_rpow (by positivity) hdiv (show (0 : ℝ) ≤ 11/5 by norm_num)
    rw [← Real.rpow_mul hm, show (5/11*(11/5) : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.div_rpow (by positivity) (le_of_lt hρ), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hn, show ((9/11+5*η/11)*(11/5) : ℝ) = 9/5+η by ring,
      div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hρ),
      show (-(11/5) : ℝ) = -2-1/5 by norm_num] at hpow'
    linarith only [hpow', h₁, h₃]
  have hh : 4*C*m < ρ*m := mul_lt_mul_of_pos_right hcut hmpos
  have hlast : ρ*m ≤ 4*C*n := by
    linarith only [lt_of_not_ge hfirst, lt_of_not_ge hsecond, hh, hinc]
  have hlast' : m ≤ 4*C*n/ρ := by
    rw [le_div_iff₀ hρ, mul_comm m ρ]
    exact hlast
  linarith only [hlast', h₁, h₂]

/-- A dyadic tail estimate proved by induction on the distance to the degree cap.
The increasing contribution is bounded by `4 * c * (2 * L - R)`, the sum of
the increasing geometric progression up to the degree cap. -/
theorem highSquare_le_of_rich {S : Finset ι} {deg : ι → ℕ} {L R₀ : ℕ}
    {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < p)
    (hdeg : ∀ x ∈ S, deg x ≤ L) (hR₀ : 1 ≤ R₀)
    (hrich : ∀ R ≥ R₀, (richCount S deg R : ℝ) ≤
      a / (R : ℝ)^3 + b * (R : ℝ)^(-2-p) + c / (R : ℝ)) :
    ∀ R ≥ R₀, highSquare S deg R ≤
      8 * (a / (R : ℝ)) + (4 / (1 - (2 : ℝ)^(-p))) * (b * (R : ℝ)^(-p))
      + 8 * c * L := by
  classical
  let q : ℝ := (2 : ℝ)^(-p)
  let D : ℝ := 4 / (1-q)
  have hq : q < 1 := by
    change (2 : ℝ)^(-p) < 1
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hD : 0 ≤ D := by exact div_nonneg (by norm_num) (by linarith)
  have hDadd : 4 + D*q = D := by
    have hEq : D*(1-q) = 4 := (div_mul_cancel₀ _ (by linarith : 1-q ≠ 0))
    linarith
  have hempty {R : ℕ} (h : L < R) : highSquare S deg R = 0 := by
    unfold highSquare
    have : S.filter (fun x => R ≤ deg x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_le_of_gt h) ((Finset.mem_filter.mp hx).2.trans
        (hdeg x (Finset.mem_filter.mp hx).1))
    simp [this]
  have haux (fuel : ℕ) : ∀ R ≥ R₀, R ≤ L → L < R + fuel →
      highSquare S deg R ≤ 8 * (a / (R : ℝ)) + D * (b * (R : ℝ)^(-p))
        + 4 * c * (2 * (L : ℝ) - R) := by
    induction fuel with
    | zero => intro R _ _ _; omega
    | succ fuel ih =>
      intro R hR hRL hcut
      have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
      let U := S.filter (fun x => R ≤ deg x)
      let W := U.filter (fun x => ¬ 2*R ≤ deg x)
      have hsplit : highSquare S deg R =
          (∑ x ∈ W, (deg x : ℝ)^2) + highSquare S deg (2*R) := by
        have heq : U.filter (fun x => 2*R ≤ deg x) = S.filter (fun x => 2*R ≤ deg x) := by
          ext x
          simp only [U, Finset.mem_filter]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · exact fun h => ⟨⟨h.1, (show R ≤ 2*R by omega).trans h.2⟩, h.2⟩
        have hs := Finset.sum_filter_add_sum_filter_not U (fun x => 2*R ≤ deg x)
          (fun x => (deg x : ℝ)^2)
        rw [heq] at hs
        simpa only [highSquare, U, W, add_comm] using hs.symm
      have hband : (∑ x ∈ W, (deg x : ℝ)^2) ≤
          4*(a/(R : ℝ)) + 4*(b*(R : ℝ)^(-p)) + 4*c*R := by
        have hcard : (W.card : ℝ) ≤ (U.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        calc
          _ ≤ ∑ x ∈ W, (2*(R : ℝ))^2 := by
            apply Finset.sum_le_sum
            intro x hx
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast (Nat.le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx).2))
          _ = (W.card : ℝ) * (2*(R : ℝ))^2 := by simp
          _ ≤ (U.card : ℝ) * (2*(R : ℝ))^2 := by gcongr
          _ ≤ (a / (R : ℝ)^3 + b * (R : ℝ)^(-2-p) + c / (R : ℝ)) *
              (2*(R : ℝ))^2 :=
            mul_le_mul_of_nonneg_right (hrich R hR) (sq_nonneg _)
          _ = _ := by
            rw [show (-2-p : ℝ) = -p + (-2) by ring, Real.rpow_add hRpos,
              Real.rpow_neg (le_of_lt hRpos) 2, Real.rpow_ofNat]
            field_simp
            ring
      by_cases h2 : 2*R ≤ L
      · have htail := ih (2*R) (by omega) h2 (by omega)
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)] at htail
        change _ ≤ 8 * (a / (2*(R : ℝ))) + D * (b * (q * (R : ℝ)^(-p)))
          + 4*c*(2*(L : ℝ)-2*R) at htail
        have hhalf : 8*(a/(2*(R : ℝ))) = 4*(a/(R : ℝ)) := by ring
        have hsum : 4*(b*(R : ℝ)^(-p)) + D*(b*(q*(R : ℝ)^(-p))) =
            D*(b*(R : ℝ)^(-p)) := by
          have h := congrArg (fun z : ℝ => z * (b*(R : ℝ)^(-p))) hDadd
          linear_combination h
        rw [hsplit]
        rw [hhalf] at htail
        linarith only [hband, htail, hsum]
      · rw [hsplit, hempty (by omega), add_zero]
        have hRD : (0 : ℝ) < 1-q := by linarith
        have hD4 : 4 ≤ D := by
          apply (le_div_iff₀ hRD).mpr
          have : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
          linarith
        have hR' : (R : ℝ) ≤ L := by exact_mod_cast hRL
        have hB := mul_le_mul_of_nonneg_right hD4 (show 0 ≤ b*(R : ℝ)^(-p) by positivity)
        have hC := mul_le_mul_of_nonneg_left (show (R : ℝ) ≤ 2*(L : ℝ)-R by linarith)
          (show 0 ≤ 4*c by positivity)
        have hA : 0 ≤ a/(R : ℝ) := by positivity
        linarith only [hband, hA, hB, hC]
  intro R hR
  by_cases hRL : R ≤ L
  · have hh := haux (L+1) R hR hRL (by omega)
    have hRnonneg : (0 : ℝ) ≤ R := by positivity
    have hC := mul_le_mul_of_nonneg_left (show 2*(L : ℝ)-R ≤ 2*L by linarith)
      (show 0 ≤ 4*c by positivity)
    change highSquare S deg R ≤ 8*(a/(R : ℝ)) + D*(b*(R : ℝ)^(-p)) + 8*c*L
    linarith only [hh, hC]
  · rw [hempty (by omega)]
    change 0 ≤ 8*(a/(R : ℝ)) + D*(b*(R : ℝ)^(-p)) + 8*c*L
    positivity

theorem squareSum_le {S : Finset ι} {deg : ι → ℕ} {R : ℕ} :
    ∑ x ∈ S, (deg x : ℝ)^2 ≤
      (R : ℝ) * (∑ x ∈ S, (deg x : ℝ)) + highSquare S deg R := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not S (fun x => R ≤ deg x)
    (fun x => (deg x : ℝ)^2)
  rw [← h, highSquare, add_comm (∑ x ∈ S.filter _, (deg x : ℝ)^2)]
  apply add_le_add_left
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ S.filter (fun x => ¬ R ≤ deg x), (R : ℝ) * (deg x : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      have hle : (deg x : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (Nat.le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx).2))
      rw [pow_two]
      gcongr
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)

/-- The three terms of the high-degree estimate at the translation cutoff. -/
theorem highAtCutoff {K n L : ℕ} {η : ℝ}
    (hK : 1 ≤ K) (hn : n ≤ K^4) (hL : L ≤ 3*K^3) (hη : 0 ≤ η) :
    (n : ℝ)^2 / K + (n : ℝ) ^ (9/5 + η : ℝ) * (K : ℝ)^(-1/5 : ℝ)
      + (n : ℝ) * L ≤ 5 * (K : ℝ) ^ (7 + 4*η : ℝ) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by positivity
  have hn' : (n : ℝ) ≤ (K : ℝ)^4 := by exact_mod_cast hn
  have hL' : (L : ℝ) ≤ 3*(K : ℝ)^3 := by exact_mod_cast hL
  have hscale : (K : ℝ)^7 ≤ (K : ℝ)^(7 + 4*η : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK' (by norm_num; linarith)
  have h1 : (n : ℝ)^2 / K ≤ (K : ℝ)^7 := by
    rw [div_le_iff₀ hKpos]
    calc
      (n : ℝ)^2 ≤ ((K : ℝ)^4)^2 := by gcongr
      _ = (K : ℝ)^7 * K := by ring
  have h2 : (n : ℝ)^(9/5 + η : ℝ) * (K : ℝ)^(-1/5 : ℝ) ≤
      (K : ℝ)^(7 + 4*η : ℝ) := by
    calc
      _ ≤ ((K : ℝ)^4)^(9/5 + η : ℝ) * (K : ℝ)^(-1/5 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hn' (by linarith))
          (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add hKpos]
        congr 1
        norm_num
        ring
  have h3 : (n : ℝ) * L ≤ 3 * (K : ℝ)^7 := by
    calc
      _ ≤ (K : ℝ)^4 * (3*(K : ℝ)^3) := by gcongr
      _ = _ := by ring
  linarith

/-- Given a high-degree estimate, transfer it to a weighted square mean.
`S` indexes the occupied points, `J` the number of vertical lines, and `n` the
number of distinct curves. -/
theorem weightedMean_le {S : Finset ι} {deg wt : ι → ℕ} {K J n L : ℕ} {C D η : ℝ}
    (hK : 1 ≤ K) (hJ : J = K^2) (hn : n ≤ K^4) (hL : L ≤ 3*K^3)
    (hC : 0 ≤ C) (_hD : 0 ≤ D) (hη : 0 ≤ η)
    (hmass : ∑ x ∈ S, (deg x : ℝ) ≤ (J : ℝ) * n)
    (hweight : ∀ x ∈ S, (wt x : ℝ) ≤ D * deg x)
    (hhigh : highSquare S deg K ≤ C * ((n : ℝ)^2 / K +
      (n : ℝ)^(9/5 + η : ℝ) * (K : ℝ)^(-1/5 : ℝ) + (n : ℝ) * L)) :
    (∑ x ∈ S, (wt x : ℝ)^2) / J ≤
      D^2 * (1 + 5*C) * (K : ℝ)^(5 + 4*η : ℝ) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by positivity
  have hJ' : (J : ℝ) = (K : ℝ)^2 := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by rw [hJ']; positivity
  have hn' : (n : ℝ) ≤ (K : ℝ)^4 := by exact_mod_cast hn
  have hlow : (K : ℝ) * (∑ x ∈ S, (deg x : ℝ)) ≤ (K : ℝ)^(7 + 4*η : ℝ) := by
    calc
      _ ≤ (K : ℝ) * ((J : ℝ) * n) := by gcongr
      _ ≤ (K : ℝ) * ((K : ℝ)^2 * (K : ℝ)^4) := by rw [hJ']; gcongr
      _ = (K : ℝ)^7 := by ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hK' (by norm_num; linarith)
  have hsq : ∑ x ∈ S, (deg x : ℝ)^2 ≤ (1 + 5*C) * (K : ℝ)^(7 + 4*η : ℝ) := by
    have hh := hhigh.trans (mul_le_mul_of_nonneg_left (highAtCutoff hK hn hL hη) hC)
    have hs := squareSum_le (S := S) (deg := deg) (R := K)
    nlinarith only [hs, hh, hlow]
  rw [div_le_iff₀ hJpos]
  calc
    ∑ x ∈ S, (wt x : ℝ)^2 ≤ ∑ x ∈ S, D^2 * (deg x : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hweight x hx) _
    _ = D^2 * (∑ x ∈ S, (deg x : ℝ)^2) := (Finset.mul_sum ..).symm
    _ ≤ D^2 * ((1 + 5*C) * (K : ℝ)^(7 + 4*η : ℝ)) := by gcongr
    _ = _ := by
      rw [hJ', ← Real.rpow_natCast (K : ℝ) 2, mul_assoc, mul_assoc, ← Real.rpow_add hKpos]
      congr 2
      norm_num
      ring

/-- A quantified incidence hypothesis for the finite set of occupied points.
The hypothesis may be instantiated by an incidence theorem for the curve
family in use. -/
def IncidenceBound (S : Finset ι) (deg : ι → ℕ) (n : ℕ) (C η : ℝ) : Prop :=
  ∀ U ⊆ S, (∑ x ∈ U, (deg x : ℝ)) ≤ C *
    ((U.card : ℝ)^(2/3 : ℝ)*(n : ℝ)^(2/3 : ℝ) +
     (U.card : ℝ)^(6/11 : ℝ)*(n : ℝ)^(9/11+5*η/11 : ℝ) + U.card + n)

noncomputable def tailConstant (C : ℝ) : ℝ :=
  8*(4*C)^3 + (4/(1-(2 : ℝ)^(- (1/5 : ℝ))))*(4*C)^(11/5 : ℝ)
    + 8*(4*C+(4*C)^2)

theorem highSquare_le_of_incidence {S : Finset ι} {deg : ι → ℕ}
    {K J n L : ℕ} {C η : ℝ}
    (hK : 1 ≤ K) (hJ : J = K^2) (hC : 0 ≤ C) (_hη : 0 ≤ η)
    (hmass : ∑ x ∈ S, (deg x : ℝ) ≤ (J : ℝ)*n)
    (hdeg : ∀ x ∈ S, deg x ≤ L) (hinc : IncidenceBound S deg n C η) :
    highSquare S deg K ≤ tailConstant C * ((n : ℝ)^2 / K +
      (n : ℝ)^(9/5+η : ℝ)*(K : ℝ)^(-1/5 : ℝ) + (n : ℝ)*L) := by
  classical
  let a := (4*C)^3 * (n : ℝ)^2
  let b := (4*C)^(11/5 : ℝ) * (n : ℝ)^(9/5+η : ℝ)
  let c := (4*C+(4*C)^2) * (n : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hrich (R : ℕ) (hR : R ≥ K) : (richCount S deg R : ℝ) ≤
      a/(R : ℝ)^3 + b*(R : ℝ)^(-2-(1/5 : ℝ)) + c/(R : ℝ) := by
    let U := S.filter (fun x => R ≤ deg x)
    have hsub : U ⊆ S := Finset.filter_subset _ _
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hcount : (R : ℝ)*(U.card : ℝ) ≤ ∑ x ∈ U, (deg x : ℝ) := by
      calc
        _ = ∑ _ ∈ U, (R : ℝ) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x hx => by exact_mod_cast (Finset.mem_filter.mp hx).2
    change (U.card : ℝ) ≤ _
    by_cases hcut : 4*C < (R : ℝ)
    · have h := richBound_of_incidence (by positivity : 0 ≤ (U.card : ℝ))
        (by positivity : 0 ≤ (n : ℝ)) hRpos hC hcut (hcount.trans (hinc U hsub))
      apply h.trans
      dsimp only [a, b, c]
      have hcn : 4*C*(n : ℝ) ≤ (4*C+(4*C)^2)*n := by
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (4*C)]) (by positivity)
      gcongr
    · have hKR : (K : ℝ) ≤ R := by exact_mod_cast hR
      have hKc : (K : ℝ) ≤ 4*C := hKR.trans (le_of_not_gt hcut)
      have hJc : (J : ℝ) ≤ (4*C)^2 := by
        have hJ' : (J : ℝ) = (K : ℝ)^2 := by exact_mod_cast hJ
        rw [hJ']
        gcongr
      have hsubsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun x => (deg x : ℝ)) (fun _ _ _ => by positivity)
      have hmain : (R : ℝ)*(U.card : ℝ) ≤ c := by
        calc
          _ ≤ _ := hcount.trans (hsubsum.trans hmass)
          _ ≤ (4*C)^2 * n := by gcongr
          _ ≤ c := by
            dsimp only [c]
            gcongr
            linarith
      have hcl := (le_div_iff₀ hRpos).mpr (by rwa [mul_comm] : (U.card : ℝ)*R ≤ c)
      linarith only [hcl, show 0 ≤ a/(R : ℝ)^3 by positivity,
        show 0 ≤ b*(R : ℝ)^(-2-(1/5 : ℝ)) by positivity]
  have h := highSquare_le_of_rich ha hb hc (by norm_num : (0 : ℝ) < 1/5)
    hdeg hK hrich K le_rfl
  apply h.trans
  let X := (n : ℝ)^2/K
  let Y := (n : ℝ)^(9/5+η : ℝ)*(K : ℝ)^(-1/5 : ℝ)
  let Z := (n : ℝ)*(L : ℝ)
  let A := 8*(4*C)^3
  let B := (4/(1-(2 : ℝ)^(-(1/5 : ℝ))))*(4*C)^(11/5 : ℝ)
  let F := 8*(4*C+(4*C)^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by
    have hq : (2 : ℝ)^(-(1/5 : ℝ)) < 1 := by
      rw [← Real.rpow_zero 2]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  calc
    _ = A*X + B*Y + F*Z := by dsimp [A, B, F, X, Y, Z, a, b, c]; ring
    _ ≤ (A+B+F)*(X+Y+Z) := by
      have hX : 0 ≤ X := by dsimp [X]; positivity
      have hY : 0 ≤ Y := by dsimp [Y]; positivity
      have hZ : 0 ≤ Z := by dsimp [Z]; positivity
      nlinarith only [mul_nonneg hA hY, mul_nonneg hA hZ, mul_nonneg hB hX,
        mul_nonneg hB hZ, mul_nonneg hF hX, mul_nonneg hF hY]
    _ = _ := rfl

open GoldbachAverageTrajectory

abbrev PlanePoint := Σ _ : ℝ, ℝ
abbrev Coefficients := ℝ × ℝ × ℝ

/-- The curve incidence bound needed here, stated for distinct degree-at-most-two
graphs with real coefficients, and arbitrary finite sets of plane points. -/
def QuadraticIncidence : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Finset Coefficients) (U : Finset PlanePoint),
      let deg := fun p : PlanePoint =>
        open Classical in (F.filter fun s => s.1*p.1^2 + s.2.1*p.1 + s.2.2 = p.2).card
      IncidenceBound U deg F.card C η

noncomputable def occupied (B : Finset ℤ) (P : Cubic) (T : Finset ℝ) : Finset PlanePoint :=
  T.sigma (outputs B P)

theorem trajectoryIncidence {η C : ℝ} (B : Finset ℤ) (P : Cubic) (T : Finset ℝ)
    (hinc : ∀ (F : Finset Coefficients) (U : Finset PlanePoint),
      IncidenceBound U (fun p : PlanePoint =>
        open Classical in (F.filter fun s => s.1*p.1^2+s.2.1*p.1+s.2.2 = p.2).card) F.card C η) :
    IncidenceBound (occupied B P T) (fun p => degree B P p.1 p.2) (curves B).card C η := by
  classical
  let coeff (s : Moment) : Coefficients := (quadraticCoeff P s, linearCoeff P s, constantCoeff P s)
  have hinj : Function.Injective coeff := fun _ _ h =>
    eq_of_coefficients P (congrArg Prod.fst h) (congrArg (fun z => z.2.1) h)
      (congrArg (fun z => z.2.2) h)
  let F := (curves B).image coeff
  have hcard : F.card = (curves B).card := Finset.card_image_of_injective _ hinj
  have hdeg : (fun p : PlanePoint =>
      (F.filter fun s => s.1*p.1^2+s.2.1*p.1+s.2.2 = p.2).card) =
      fun p => degree B P p.1 p.2 := by
    funext p
    have hf : (F.filter fun s => s.1*p.1^2+s.2.1*p.1+s.2.2 = p.2) =
        ((curves B).filter fun s => trajectory P s p.1 = p.2).image coeff := by
      ext s
      simp only [F, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, he⟩
        exact ⟨u, ⟨hu, he⟩, rfl⟩
      · rintro ⟨u, ⟨hu, he⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, he⟩
    rw [hf, Finset.card_image_of_injective _ hinj, degree]
  have h := hinc F (occupied B P T)
  rwa [hcard, hdeg] at h

theorem cubicMean_le {B : Finset ℤ} {P : Cubic} {T : Finset ℝ} {C D η : ℝ}
    (hK : 1 ≤ B.card) (hT : T.card = B.card^2)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hweight : ∀ s ∈ curves B, (weight B s : ℝ) ≤ D)
    (hinc : IncidenceBound (occupied B P T) (fun p => degree B P p.1 p.2) (curves B).card C η) :
    (∑ t ∈ T, (energy B P t : ℝ))/T.card ≤
      D^2 * (1+5*tailConstant C) * (B.card : ℝ)^(5+4*η : ℝ) := by
  classical
  let S := occupied B P T
  let deg := fun p : PlanePoint => degree B P p.1 p.2
  let wt := fun p : PlanePoint => layer B P p.1 p.2
  have hmass : (∑ p ∈ S, (deg p : ℝ)) = (T.card : ℝ)*(curves B).card := by
    rw [show S = T.sigma (outputs B P) by rfl, Finset.sum_sigma]
    change (∑ t ∈ T, ∑ y ∈ outputs B P t, (degree B P t y : ℝ)) = _
    simp_rw [← Nat.cast_sum, sum_degree]
    simp
  have henergy : (∑ p ∈ S, (wt p : ℝ)^2) = ∑ t ∈ T, (energy B P t : ℝ) := by
    rw [show S = T.sigma (outputs B P) by rfl, Finset.sum_sigma]
    change (∑ t ∈ T, ∑ y ∈ outputs B P t, (layer B P t y : ℝ)^2) = _
    simp_rw [energy_eq_sum, Nat.cast_sum, Nat.cast_pow]
  have hW : ∀ p ∈ S, (wt p : ℝ) ≤ D * deg p := by
    intro p _
    dsimp only [wt, deg]
    rw [layer_eq_sum_weight, Nat.cast_sum]
    calc
      _ ≤ ∑ _s ∈ (curves B).filter (fun s => trajectory P s p.1 = p.2), D :=
        Finset.sum_le_sum fun s hs => hweight s (Finset.mem_filter.mp hs).1
      _ = _ := by simp [degree, mul_comm]
  have hdeg : ∀ p ∈ S, deg p ≤ 3*B.card^3 := fun p _ => degree_le B P p.1 p.2
  have hhigh := highSquare_le_of_incidence hK hT hC hη hmass.le hdeg hinc
  have htail : 0 ≤ tailConstant C := by
    unfold tailConstant
    have hq : (2 : ℝ)^(-(1/5 : ℝ)) < 1 := by
      rw [← Real.rpow_zero 2]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have : 0 ≤ 1-(2 : ℝ)^(-(1/5 : ℝ)) := by linarith
    positivity
  rw [← henergy]
  exact weightedMean_le hK hT (card_curves_le B) le_rfl htail hD hη hmass.le hW hhigh

/-- The uniform subpower bound on the sizes of the integer moment fibres. -/
def IntegerMomentWeights : Prop :=
  ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 < D ∧
    ∀ (M : ℤ), 1 ≤ M → ∀ (B : Finset ℤ), (∀ x ∈ B, |x| ≤ M) →
      ∀ s, (weight B s : ℝ) ≤ D * (M : ℝ)^η

theorem cubicTranslationMean_of_incidence_and_weights
    (hinc : QuadraticIncidence) (hweights : IntegerMomentWeights)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : Cubic) (M : ℤ), 1 ≤ M →
      ∀ (B : Finset ℤ), B ⊆ Finset.Icc 1 M → 1 ≤ B.card →
      ∀ (T : Finset ℝ), T.card = B.card^2 →
      (∑ t ∈ T, (energy B P t : ℝ))/T.card ≤ A*(M : ℝ)^ε*(B.card : ℝ)^5 := by
  let η := ε/6
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, hInc⟩ := hinc η hη
  obtain ⟨D, hD, hW⟩ := hweights η hη
  have htail : 0 ≤ tailConstant C := by
    unfold tailConstant
    have hq : (2 : ℝ)^(-(1/5 : ℝ)) < 1 := by
      rw [← Real.rpow_zero 2]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have : 0 ≤ 1-(2 : ℝ)^(-(1/5 : ℝ)) := by linarith
    positivity
  refine ⟨D^2*(1+5*tailConstant C), by positivity, ?_⟩
  intro P M hM B hB hK T hT
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hK' : (0 : ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  have habs : ∀ x ∈ B, |x| ≤ M := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hB hx)
    rwa [abs_of_nonneg (by omega)]
  have hKM : (B.card : ℝ) ≤ M := by
    have hcard := Finset.card_le_card hB
    rw [Int.card_Icc, show M+1-1 = M by ring] at hcard
    exact_mod_cast (show (B.card : ℤ) ≤ M by omega)
  have h := cubicMean_le hK hT hC (show 0 ≤ D*(M : ℝ)^η by positivity) hη.le
    (fun s _ => hW M hM B habs s) (trajectoryIncidence B P T hInc)
  apply h.trans
  have hpow : (B.card : ℝ)^(4*η : ℝ) ≤ (M : ℝ)^(4*η : ℝ) :=
    Real.rpow_le_rpow (by positivity) hKM (by positivity)
  have hηeq : η*2+4*η = ε := by dsimp [η]; ring
  rw [Real.rpow_add hK', Real.rpow_ofNat]
  calc
    _ ≤ (D*(M : ℝ)^η)^2 * (1+5*tailConstant C) * ((B.card : ℝ)^5*(M : ℝ)^(4*η : ℝ)) := by
      gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (le_of_lt hMpos)]
      have hMpow : (M : ℝ)^(η * (2 : ℕ)) * (M : ℝ)^(4*η : ℝ) = (M : ℝ)^ε := by
        rw [← Real.rpow_add hMpos, Nat.cast_ofNat, hηeq]
      rw [← hMpow]
      ring

/-- The full ordered eight-variable translation mean for integer support in
`[1, M]`, conditional on the real quadratic-graph incidence theorem. -/
theorem cubicTranslationMean (hinc : QuadraticIncidence) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : Cubic) (M : ℤ), 1 ≤ M →
      ∀ (B : Finset ℤ), B ⊆ Finset.Icc 1 M → 1 ≤ B.card →
      ∀ (T : Finset ℝ), T.card = B.card^2 →
      (∑ t ∈ T, (energy B P t : ℝ))/T.card ≤ A*(M : ℝ)^ε*(B.card : ℝ)^5 :=
  cubicTranslationMean_of_incidence_and_weights hinc
    (fun _ hη => GoldbachAverageIntegerFibres.weight_le_rpow hη) ε hε

end GoldbachAverageTranslation

#print axioms GoldbachAverageTranslation.weightedMean_le
#print axioms GoldbachAverageTranslation.highSquare_le_of_incidence
#print axioms GoldbachAverageTranslation.cubicMean_le
#print axioms GoldbachAverageTranslation.cubicTranslationMean_of_incidence_and_weights
#print axioms GoldbachAverageTranslation.cubicTranslationMean
