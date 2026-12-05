import GoldbachAverageTranslation
import GoldbachAverageIncidence
import GoldbachAverageCrossing
import GoldbachAverageVertexBoundary
import Mathlib.Algebra.Order.Floor.Semifield

/-! Quantitative aggregation of a dual cutting in dimension three. -/

open scoped BigOperators

namespace GoldbachAverageCutting

noncomputable def leading (m n : ℝ) : ℝ := m^(2/3 : ℝ)*n^(2/3 : ℝ)

noncomputable def middle (m n δ : ℝ) : ℝ := m^(6/11 : ℝ)*n^(9/11+δ : ℝ)

noncomputable def weak (m n δ : ℝ) : ℝ := leading m n + m + n^(3/2+δ : ℝ)

noncomputable def sharp (m n δ : ℝ) : ℝ := leading m n + middle m n δ + m + n

noncomputable def cuttingCost (m n r δ : ℝ) : ℝ :=
  leading m n * r^(1/3 : ℝ) + n^(3/2+δ : ℝ) / r^(3/2 : ℝ) + m*r^2 + n

private theorem rpow_rpow {x : ℝ} (hx : 0 ≤ x) (a b : ℝ) : (x^a)^b = x^(a*b) :=
  (Real.rpow_mul hx a b).symm

/-- Optimize the retained-edge estimate from the finite crossing argument. -/
theorem crossing_cost {e m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ p : ℝ, 0 < p → p ≤ 1/4 → e ≤ 8*m/p+p^2*(2*n^2)) :
    e ≤ 33*(leading m n+m) := by
  have hlead : 0 ≤ leading m n := by unfold leading; positivity
  by_cases hmn : m ≤ n^2
  · let x := (m/n^2)^(1/3 : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]
      have hn2 : 0 < n^2 := by positivity
      have he : m/n^2 ≤ 1 := by rwa [div_le_iff₀ hn2, one_mul]
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) he (show (0 : ℝ) ≤ 1/3 by norm_num)
    have hxpow : x^3 = m/n^2 := by
      dsimp [x]
      rw [← Real.rpow_mul_natCast (by positivity), show (1/3*(3 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hmul : m = x^3*n^2 := by
      rw [hxpow, div_mul_cancel₀ _ (by positivity)]
    have hcost : x^2*n^2 = leading m n := by
      unfold leading
      rw [hmul, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast_mul hn.le,
        show ((3 : ℕ)*(2/3 : ℝ)) = 2 by norm_num, Real.rpow_ofNat]
      rw [mul_assoc, ← Real.rpow_add hn, show ((2 : ℕ)*(2/3 : ℝ)+2/3) = 2 by norm_num,
        Real.rpow_ofNat]
    have he := h (x/4) (by positivity) (by linarith)
    have hc : 8*m/(x/4)+(x/4)^2*(2*n^2) = (32+1/8)*(x^2*n^2) := by
      rw [hmul]
      field_simp
      ring
    rw [hc, hcost] at he
    linarith
  · have he := h (1/4) (by norm_num) (by norm_num)
    have hmn' := le_of_not_ge hmn
    linarith

theorem balance {m n δ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (hl : n^(1/3 : ℝ) ≤ m) (hu : m ≤ n^(5/4 : ℝ)) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ n^(1/3 : ℝ) ∧ r ≤ m ∧
      cuttingCost m n r δ ≤ 3 * middle m n δ + n := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  let r := n^(5/11 : ℝ)/m^(4/11 : ℝ)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr : 1 ≤ r := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hm0 _)).mpr
    rw [one_mul]
    calc
      _ ≤ (n^(5/4 : ℝ))^(4/11 : ℝ) := Real.rpow_le_rpow hm0.le hu (by norm_num)
      _ = _ := by rw [rpow_rpow hn0.le]; norm_num
  have hnr : r ≤ n^(1/3 : ℝ) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hm0 _)).mpr
    calc
      n^(5/11 : ℝ) = n^(1/3 : ℝ) * (n^(1/3 : ℝ))^(4/11 : ℝ) := by
        rw [rpow_rpow hn0.le, ← Real.rpow_add hn0]; norm_num
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl (by norm_num))
          (by positivity)
  have hrpow (a : ℝ) : r^a = n^(5/11*a : ℝ)/m^(4/11*a : ℝ) := by
    dsimp [r]
    rw [Real.div_rpow (by positivity) (by positivity), rpow_rpow hn0.le, rpow_rpow hm0.le]
  have hfirst : leading m n * r^(1/3 : ℝ) = m^(6/11 : ℝ)*n^(9/11 : ℝ) := by
    rw [leading, hrpow, show (5/11*(1/3) : ℝ) = 5/33 by norm_num,
      show (4/11*(1/3) : ℝ) = 4/33 by norm_num]
    calc
      _ = (m^(2/3 : ℝ)/m^(4/33 : ℝ))*(n^(2/3 : ℝ)*n^(5/33 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hm0, ← Real.rpow_add hn0]; norm_num
  have hsecond : n^(3/2+δ : ℝ)/r^(3/2 : ℝ) = middle m n δ := by
    rw [middle, hrpow, show (5/11*(3/2) : ℝ) = 15/22 by norm_num,
      show (4/11*(3/2) : ℝ) = 6/11 by norm_num]
    calc
      _ = m^(6/11 : ℝ)*(n^(3/2+δ : ℝ)/n^(15/22 : ℝ)) := by
        rw [div_div_eq_mul_div]
        ring
      _ = _ := by
        rw [← Real.rpow_sub hn0, show (3/2+δ-15/22 : ℝ) = 9/11+δ by ring]
  have hthird : m*r^2 ≤ m^(6/11 : ℝ)*n^(9/11 : ℝ) := by
    rw [← Real.rpow_natCast r 2, hrpow, show (5/11*(2 : ℕ) : ℝ) = 10/11 by norm_num,
      show (4/11*(2 : ℕ) : ℝ) = 8/11 by norm_num]
    have hp : n^(1/11 : ℝ) ≤ m^(3/11 : ℝ) := by
      calc
        _ = (n^(1/3 : ℝ))^(3/11 : ℝ) := by rw [rpow_rpow hn0.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hl (by norm_num)
    calc
      _ = (m^(1 : ℝ)/m^(8/11 : ℝ))*(n^(9/11 : ℝ)*n^(1/11 : ℝ)) := by
        rw [Real.rpow_one, ← Real.rpow_add hn0]; norm_num
        ring
      _ = m^(3/11 : ℝ)*(n^(9/11 : ℝ)*n^(1/11 : ℝ)) := by
        rw [← Real.rpow_sub hm0]; norm_num
      _ ≤ m^(3/11 : ℝ)*(n^(9/11 : ℝ)*m^(3/11 : ℝ)) := by gcongr
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hm0, show (3/11+3/11 : ℝ) = 6/11 by norm_num,
          mul_comm]
  have hM : m^(6/11 : ℝ)*n^(9/11 : ℝ) ≤ middle m n δ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
  refine ⟨r, hr, hnr, hnr.trans hl, ?_⟩
  unfold cuttingCost
  linarith only [hfirst, hsecond, hthird, hM]

/-- The weak estimate, the small-size estimate, and the dual-cutting estimate
imply the sharp powers with a uniform constant. -/
theorem sharpen {m n i A δ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hweak : i ≤ A*weak m n δ)
    (hsmall : i ≤ 2*n + m^3)
    (hcut : ∀ r : ℝ, 1 ≤ r → r ≤ n^(1/3 : ℝ) → r ≤ m → i ≤ A*cuttingCost m n r δ) :
    i ≤ (3*A)*sharp m n δ := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hlead : 0 ≤ leading m n := by unfold leading; positivity
  have hmid : 0 ≤ middle m n δ := by unfold middle; positivity
  by_cases hl : n^(1/3 : ℝ) ≤ m
  · by_cases hu : m ≤ n^(5/4 : ℝ)
    · obtain ⟨r, hr, hnr, hmr, hb⟩ := balance hm hn hδ hl hu
      have h := (hcut r hr hnr hmr).trans (mul_le_mul_of_nonneg_left hb hA0)
      have hrhs : 3*middle m n δ + n ≤ 3*sharp m n δ := by unfold sharp; linarith
      calc
        _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hrhs hA0)
        _ = _ := by ring
    · have hdom : n^(3/2+δ : ℝ) ≤ middle m n δ := by
        unfold middle
        calc
          _ = (n^(5/4 : ℝ))^(6/11 : ℝ)*n^(9/11+δ : ℝ) := by
            rw [rpow_rpow hn0.le, ← Real.rpow_add hn0]
            congr 1
            ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) (le_of_not_ge hu) (by norm_num)) (by positivity)
      have hrhs : weak m n δ ≤ 3*sharp m n δ := by unfold weak sharp; linarith
      calc
        _ ≤ _ := hweak.trans (mul_le_mul_of_nonneg_left hrhs hA0)
        _ = _ := by ring
  · have hc : m^3 ≤ n := by
      calc
        _ ≤ (n^(1/3 : ℝ))^3 := pow_le_pow_left₀ hm0.le (le_of_not_ge hl) _
        _ = _ := by
          rw [← Real.rpow_mul_natCast hn0.le, show (1/3*(3 : ℕ) : ℝ)=1 by norm_num,
            Real.rpow_one]
    have hS : n ≤ sharp m n δ := by unfold sharp; linarith
    have h := mul_le_mul hA hS (by linarith : 0 ≤ n) hA0
    linarith only [h, hc, hsmall]

theorem sharpen_with_cutting_loss {m n i A δ ζ : ℝ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hweak : i ≤ A*weak m n δ) (hsmall : i ≤ 2*n + m^3)
    (hcut : n^(1/3 : ℝ) ≤ m → m ≤ n^(5/4 : ℝ) →
      ∀ r : ℝ, 1 ≤ r → r ≤ n^(1/3 : ℝ) → r ≤ m → i ≤ A*n^ζ*cuttingCost m n r δ) :
    i ≤ (4*A)*sharp m n (δ+ζ) := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hlead : 0 ≤ leading m n := by unfold leading; positivity
  have hmid : 0 ≤ middle m n (δ+ζ) := by unfold middle; positivity
  by_cases hl : n^(1/3 : ℝ) ≤ m
  · by_cases hu : m ≤ n^(5/4 : ℝ)
    · obtain ⟨r, hr, hnr, hmr, hb⟩ := balance hm hn hδ hl hu
      have hnmid : n ≤ middle m n δ := by
        unfold middle
        calc
          n = (n^(1/3 : ℝ))^(6/11 : ℝ)*n^(9/11 : ℝ) := by
            rw [rpow_rpow hn0.le, ← Real.rpow_add hn0]; norm_num
          _ ≤ _ := mul_le_mul
            (Real.rpow_le_rpow (by positivity) hl (by norm_num))
            (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity) (by positivity)
      have h := (hcut hl hu r hr hnr hmr).trans (mul_le_mul_of_nonneg_left
        (hb.trans (by linarith : 3*middle m n δ+n ≤ 4*middle m n δ)) (by positivity))
      have hscale : n^ζ*middle m n δ = middle m n (δ+ζ) := by
        unfold middle
        rw [mul_left_comm, ← Real.rpow_add hn0]
        congr 2
        ring
      have hs : middle m n (δ+ζ) ≤ sharp m n (δ+ζ) := by unfold sharp; linarith
      calc
        _ ≤ _ := h
        _ = (4*A)*middle m n (δ+ζ) := by rw [← hscale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    · have hdom : n^(3/2+δ : ℝ) ≤ middle m n (δ+ζ) := by
        unfold middle
        calc
          _ ≤ n^(3/2+(δ+ζ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
          _ = (n^(5/4 : ℝ))^(6/11 : ℝ)*n^(9/11+(δ+ζ) : ℝ) := by
            rw [rpow_rpow hn0.le, ← Real.rpow_add hn0]
            congr 1
            ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) (le_of_not_ge hu) (by norm_num)) (by positivity)
      have hs : weak m n δ ≤ 4*sharp m n (δ+ζ) := by unfold weak sharp; linarith
      calc
        _ ≤ _ := hweak.trans (mul_le_mul_of_nonneg_left hs hA0)
        _ = _ := by ring
  · have hc : m^3 ≤ n := by
      calc
        _ ≤ (n^(1/3 : ℝ))^3 := pow_le_pow_left₀ hm0.le (le_of_not_ge hl) _
        _ = _ := by rw [← Real.rpow_mul_natCast hn0.le, show (1/3*(3 : ℕ) : ℝ)=1 by norm_num,
          Real.rpow_one]
    have hs : n ≤ sharp m n (δ+ζ) := by unfold sharp; linarith
    have h := mul_le_mul hA hs (by linarith : 0 ≤ n) hA0
    linarith only [h, hc, hsmall, hn]

/-- Sum the incidences charged to the cell copies and to the boundary. `L` is
the constant in the cell-count estimate, `W` in the local weak estimate, and
`B` in the boundary count. `D` is the fixed ambient loss factor. -/
theorem aggregate {σ : Type*} (S : Finset σ) (ms ns is : σ → ℝ)
    {m n r L W B D i : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : 0 < r)
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hcard : (S.card : ℝ) ≤ L*r^3)
    (hms : ∀ s ∈ S, 0 ≤ ms s ∧ ms s ≤ m/r)
    (hns : ∀ s ∈ S, 0 ≤ ns s ∧ ns s ≤ n/r^3)
    (hlocal : ∀ s ∈ S, is s ≤ W * (leading (ms s) (ns s) + ms s + (ns s)^(3/2 : ℝ)*D))
    (hcover : i ≤ (∑ s ∈ S, is s) + B*(m*r^2+n)) :
    i ≤ (L*W+B) * (leading m n*r^(1/3 : ℝ) + n^(3/2 : ℝ)*D/r^(3/2 : ℝ) + m*r^2+n) := by
  let t := leading (m/r) (n/r^3) + m/r + (n/r^3)^(3/2 : ℝ)*D
  have ht : 0 ≤ t := by dsimp [t, leading]; positivity
  have hsum : (∑ s ∈ S, is s) ≤ (L*r^3)*(W*t) := by
    calc
      _ ≤ ∑ _ ∈ S, W*t := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨hm0, hm1⟩ := hms s hs
        obtain ⟨hn0, hn1⟩ := hns s hs
        apply (hlocal s hs).trans
        dsimp [t, leading]
        have hml := Real.rpow_le_rpow hm0 hm1 (show (0 : ℝ) ≤ 2/3 by norm_num)
        have hnl := Real.rpow_le_rpow hn0 hn1 (show (0 : ℝ) ≤ 2/3 by norm_num)
        have hnr := Real.rpow_le_rpow hn0 hn1 (show (0 : ℝ) ≤ 3/2 by norm_num)
        gcongr
      _ = (S.card : ℝ)*(W*t) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hfirst : r^3*leading (m/r) (n/r^3) = leading m n*r^(1/3 : ℝ) := by
    unfold leading
    rw [Real.div_rpow hm hr.le, Real.div_rpow hn (by positivity),
      ← Real.rpow_natCast_mul hr.le, show ((3 : ℕ)*(2/3 : ℝ)) = 2 by norm_num,
      Real.rpow_ofNat]
    have hpow : r^3 = r^(2/3 : ℝ)*r^2*r^(1/3 : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_add hr]
      norm_num
    rw [hpow]
    field_simp
  have hsecond : r^3*(n/r^3)^(3/2 : ℝ)*D = n^(3/2 : ℝ)*D/r^(3/2 : ℝ) := by
    rw [Real.div_rpow hn (by positivity), ← Real.rpow_natCast_mul hr.le,
      show ((3 : ℕ)*(3/2 : ℝ)) = 3+3/2 by norm_num, Real.rpow_add hr, Real.rpow_ofNat]
    field_simp
  have hthird : r^3*(m/r) = m*r^2 := by field_simp
  have hfactor :
      (L*r^3)*(W*t) = L*W*(leading m n*r^(1/3 : ℝ) + n^(3/2 : ℝ)*D/r^(3/2 : ℝ) + m*r^2) := by
    calc
      _ = L*W*(r^3*leading (m/r) (n/r^3) + r^3*(n/r^3)^(3/2 : ℝ)*D + r^3*(m/r)) := by
        dsimp [t]
        ring
      _ = _ := by rw [hfirst, hsecond, hthird]
  have hX : 0 ≤ leading m n*r^(1/3 : ℝ) := by unfold leading; positivity
  have hY : 0 ≤ n^(3/2 : ℝ)*D/r^(3/2 : ℝ) := by positivity
  have hLn : 0 ≤ L*W*n := by positivity
  rw [hfactor] at hsum
  nlinarith only [hcover, hsum, hLn, mul_nonneg hB hX, mul_nonneg hB hY]

/-- Absorb a fixed logarithmic factor before choosing the cutting parameter. -/
theorem log_loss {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n ≥ (1 : ℝ), (Real.log (2*n))^κ ≤ A*n^δ := by
  let a := δ/(κ+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have haκ : a*κ ≤ δ := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < κ+1 by positivity)]
    linarith
  refine ⟨((2 : ℝ)^a/a)^κ, by positivity, ?_⟩
  intro n hn
  have hn0 : 0 < n := by linarith
  have h2n : (0 : ℝ) < 2*n := by positivity
  have hlog : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith)
  have he : Real.log (2*n) ≤ (2*n)^a/a := by
    rw [le_div_iff₀ ha, Real.rpow_def_of_pos h2n]
    linarith [Real.add_one_le_exp (Real.log (2*n)*a)]
  calc
    _ ≤ ((2*n)^a/a)^κ := Real.rpow_le_rpow hlog he hκ
    _ = ((2 : ℝ)^a/a)^κ*n^(a*κ) := by
      rw [Real.mul_rpow (by norm_num) hn0.le]
      rw [show (2 : ℝ)^a*n^a/a = ((2 : ℝ)^a/a)*n^a by ring,
        Real.mul_rpow (by positivity) (by positivity), rpow_rpow hn0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn haκ) (by positivity)

theorem cutting_log_loss {κ ζ : ℝ} (hκ : 0 ≤ κ) (hζ : 0 < ζ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m ≥ (1 : ℝ), ∀ n ≥ (1 : ℝ), m ≤ n^(5/4 : ℝ) →
      (Real.log (2*m))^κ ≤ D*n^ζ := by
  obtain ⟨D,hD,h⟩ := log_loss hκ (show 0 < 4*ζ/5 by positivity)
  refine ⟨D,hD,?_⟩
  intro m hm n hn hmn
  refine (h m hm).trans (mul_le_mul_of_nonneg_left ?_ hD)
  calc
    _ ≤ (n^(5/4 : ℝ))^(4*ζ/5 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hmn (by positivity)
    _ = _ := by rw [rpow_rpow (by linarith)]; congr 1; ring

/-- Number the elements of a finite set and split the ranks into blocks of
length `cap`. There are at most `ceil(P.card/cap)` blocks. -/
theorem exists_block_assignment {α : Type*} (P : Finset α) {cap : ℕ} (hcap : 0 < cap) :
    ∃ f : ↥P → ℕ, (∀ x, f x < ⌈(P.card : ℝ)/cap⌉₊) ∧
      ∀ k, ((Finset.univ : Finset ↥P).filter (fun x => f x = k)).card ≤ cap := by
  classical
  let e := Fintype.equivFin ↥P
  let rank := fun x : ↥P => (e x).val
  have hRank (x : ↥P) : rank x < P.card := by simpa [rank] using (e x).isLt
  refine ⟨fun x => rank x / cap, fun x => ?_, fun k => ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hcap).mpr
    have hb := (Nat.le_ceil ((P.card : ℝ)/cap))
    have hc := (div_le_iff₀ (by exact_mod_cast hcap : (0 : ℝ) < cap)).mp hb
    exact (hRank x).trans_le (by exact_mod_cast hc)
  · refine (Finset.card_le_card_of_injOn (t := Finset.range cap)
      (fun x : ↥P => rank x % cap) ?_ ?_).trans_eq (Finset.card_range cap)
    · intro x _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hcap)
    · intro x hx y hy hrem
      change rank x % cap = rank y % cap at hrem
      have hx' : rank x / cap = k := (Finset.mem_filter.mp hx).2
      have hy' : rank y / cap = k := (Finset.mem_filter.mp hy).2
      apply e.injective
      apply Fin.ext
      change rank x = rank y
      calc
        rank x = cap * (rank x / cap) + rank x % cap := (Nat.div_add_mod ..).symm
        _ = cap * (rank y / cap) + rank y % cap := by rw [hx', hy', hrem]
        _ = rank y := Nat.div_add_mod ..

/-- Rounding the point cap and duplicating cells costs at most another `r^3`
cell copies and at most a factor two in the point capacity. -/
theorem block_budget {σ : Type*} (S : Finset σ) (count : σ → ℕ) {n r L : ℝ}
    (hr : 0 < r) (hR : r^3 ≤ n) (hcard : (S.card : ℝ) ≤ L*r^3)
    (hmass : (∑ s ∈ S, (count s : ℝ)) ≤ n) :
    ∃ cap : ℕ, 0 < cap ∧ (cap : ℝ) ≤ 2*(n/r^3) ∧
      (∑ s ∈ S, (⌈(count s : ℝ)/cap⌉₊ : ℝ)) ≤ (L+1)*r^3 := by
  have hr3 : 0 < r^3 := by positivity
  have hquot : 1 ≤ n/r^3 := (le_div_iff₀ hr3).mpr (by simpa)
  let cap := ⌈n/r^3⌉₊
  have hc : n/r^3 ≤ (cap : ℝ) := Nat.le_ceil _
  have hcap : (0 : ℝ) < cap := by linarith
  refine ⟨cap, by exact_mod_cast hcap, ?_, ?_⟩
  · exact le_trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ n/r^3)).le (by linarith)
  have hnr : n/(cap : ℝ) ≤ r^3 := by
    rw [div_le_iff₀ hcap, mul_comm]
    exact (div_le_iff₀ hr3).mp hc
  calc
    _ ≤ ∑ s ∈ S, ((count s : ℝ)/cap + 1) := by
      apply Finset.sum_le_sum
      intro s _
      exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = (∑ s ∈ S, (count s : ℝ))/(cap : ℝ) + S.card := by
      rw [Finset.sum_add_distrib]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ r^3 + L*r^3 := add_le_add
      ((div_le_div_of_nonneg_right hmass hcap.le).trans hnr) hcard
    _ = _ := by ring

/-- A raw cutting assigns dual points to cells, bounds the plane lists per
cell, and charges the leftover incidences to the boundary. This theorem
duplicates cells into bounded blocks and aggregates the local weak bound. -/
theorem cost_of_raw_cutting {σ α β : Type*} (S : Finset σ)
    (C : σ → Finset α) (P : σ → Finset β) (rel : α → β → Prop) [DecidableRel rel]
    {m n r L W B δ i : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : 0 < r) (hR : r^3 ≤ n)
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hcard : (S.card : ℝ) ≤ L*r^3)
    (hmass : (∑ s ∈ S, ((C s).card : ℝ)) ≤ n)
    (hms : ∀ s ∈ S, ((P s).card : ℝ) ≤ m/r)
    (hweak : ∀ (F : Finset α) (U : Finset β),
      (∑ f ∈ F, ((U.filter (rel f)).card : ℝ)) ≤ W*weak U.card F.card δ)
    (hcover : i ≤ (∑ s ∈ S, ∑ f ∈ C s, (((P s).filter (rel f)).card : ℝ))
      + B*(m*r^2+n)) :
    i ≤ (4*((L+1)*W+B))*cuttingCost m n r δ := by
  classical
  obtain ⟨cap, hcap, hcapmax, hbudget⟩ := block_budget S (fun s => (C s).card) hr hR hcard hmass
  choose code hcode hsize using fun s => exists_block_assignment (C s) hcap
  let blocks (s : σ) := Finset.range ⌈((C s).card : ℝ)/cap⌉₊
  let block (s : σ) (j : ℕ) : Finset α :=
    ((Finset.univ : Finset ↥(C s)).filter (fun f => code s f = j)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  let copies := S.sigma blocks
  have hcopies : (copies.card : ℝ) ≤ (L+1)*r^3 := by
    rw [show copies.card = ∑ s ∈ S, (blocks s).card from Finset.card_sigma .., Nat.cast_sum]
    simpa only [blocks, Finset.card_range] using hbudget
  have hblock (s : σ) (j : ℕ) : block s j ⊆ C s := by
    intro f hf
    obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hf
    exact g.property
  have hcell (s : σ) (j : ℕ) : (block s j).card ≤ cap := by
    simpa only [block, Finset.card_map] using hsize s j
  have hsplit (s : σ) : (∑ f ∈ C s, (((P s).filter (rel f)).card : ℝ)) =
      ∑ j ∈ blocks s, ∑ f ∈ block s j, (((P s).filter (rel f)).card : ℝ) := by
    let g : ↥(C s) → ℝ := fun f => (((P s).filter (rel f)).card : ℝ)
    calc
      _ = ∑ f : ↥(C s), g f := by
        simpa only [g, Finset.attach_eq_univ] using (Finset.sum_attach (C s) _).symm
      _ = ∑ j ∈ blocks s, ∑ f ∈ Finset.univ.filter (fun f : ↥(C s) => code s f = j), g f := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun f _ => Finset.mem_range.mpr (hcode s f)) g
      _ = _ := by simp only [block, Finset.sum_map, Function.Embedding.coeFn_mk, g]
  let ms := fun p : Sigma (fun _ : σ => ℕ) => ((P p.1).card : ℝ)
  let ns := fun p : Sigma (fun _ : σ => ℕ) => ((block p.1 p.2).card : ℝ)
  let loc := fun p : Sigma (fun _ : σ => ℕ) =>
    ∑ f ∈ block p.1 p.2, (((P p.1).filter (rel f)).card : ℝ)
  have hncap (p) (hp : p ∈ copies) : ns p ≤ n := by
    have hsub := Finset.card_le_card (hblock p.1 p.2)
    have hmem := (Finset.mem_sigma.mp hp).1
    exact (show ns p ≤ ((C p.1).card : ℝ) by dsimp [ns]; exact_mod_cast hsub).trans
      ((Finset.single_le_sum (f := fun s => ((C s).card : ℝ)) (fun _ _ => by positivity) hmem).trans hmass)
  have hms' : ∀ p ∈ copies, 0 ≤ ms p ∧ ms p ≤ m/r := fun p hp =>
    ⟨by dsimp [ms]; positivity, hms p.1 (Finset.mem_sigma.mp hp).1⟩
  have hns' : ∀ p ∈ copies, 0 ≤ ns p ∧ ns p ≤ (2*n)/r^3 := fun p _ =>
    ⟨by dsimp [ns]; positivity, by
      simpa only [mul_div_assoc] using (show ns p ≤ (cap : ℝ) by
        dsimp [ns]
        exact_mod_cast hcell p.1 p.2).trans hcapmax⟩
  have hlocal : ∀ p ∈ copies, loc p ≤ W*(leading (ms p) (ns p) + ms p + (ns p)^(3/2 : ℝ)*n^δ) := by
    intro p hp
    have h := hweak (block p.1 p.2) (P p.1)
    change loc p ≤ W*weak (ms p) (ns p) δ at h
    dsimp only [weak] at h
    rw [Real.rpow_add_of_nonneg (hns' p hp).1 (by norm_num) hδ] at h
    exact h.trans (by gcongr; exact hncap p hp)
  have hcover' : i ≤ (∑ p ∈ copies, loc p) + B*(m*r^2+2*n) := by
    rw [show copies = S.sigma blocks by rfl, Finset.sum_sigma]
    dsimp only [loc]
    simp_rw [← hsplit]
    exact hcover.trans (by gcongr; linarith)
  have h := aggregate copies ms ns loc hm (by positivity : 0 ≤ 2*n) hr (by linarith : 0 ≤ L+1)
    hW hB (by positivity : 0 ≤ n^δ) hcopies hms' hns' hlocal hcover'
  have hX : leading m (2*n) ≤ 2*leading m n := by
    unfold leading
    rw [Real.mul_rpow (by norm_num) hn]
    have ht : (2 : ℝ)^(2/3 : ℝ) ≤ 2 := by
      calc
        _ ≤ (2 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    calc
      _ = (2 : ℝ)^(2/3 : ℝ)*(m^(2/3 : ℝ)*n^(2/3 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
  have hY : (2*n)^(3/2 : ℝ) ≤ 4*n^(3/2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hn]
    have ht : (2 : ℝ)^(3/2 : ℝ) ≤ 4 := by
      calc
        _ ≤ (2 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hx := mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hr.le (1/3 : ℝ))
  have hy := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg hn δ))
    (Real.rpow_nonneg hr.le (3/2 : ℝ))
  have hz : 0 ≤ leading m n*r^(1/3 : ℝ) := by unfold leading; positivity
  have ht : 0 ≤ m*r^2 := by positivity
  have hscaled : leading m (2*n)*r^(1/3 : ℝ) + (2*n)^(3/2 : ℝ)*n^δ/r^(3/2 : ℝ)
      + m*r^2 + 2*n ≤ 4*cuttingCost m n r δ := by
    unfold cuttingCost
    rw [Real.rpow_add_of_nonneg hn (by norm_num) hδ]
    have hy' : (2*n)^(3/2 : ℝ)*n^δ/r^(3/2 : ℝ) ≤
        4*(n^(3/2 : ℝ)*n^δ/r^(3/2 : ℝ)) := by
      calc
        _ ≤ _ := hy
        _ = _ := by ring
    linarith only [hx, hy', hz, ht, hn]
  calc
    i ≤ _ := h.trans (mul_le_mul_of_nonneg_left hscaled (by positivity))
    _ = _ := by ring

open GoldbachAverageTranslation

def incident (q : Coefficients) (p : PlanePoint) : Prop :=
  q.1*p.1^2+q.2.1*p.1+q.2.2 = p.2

noncomputable def incidenceCount (F : Finset Coefficients) (U : Finset PlanePoint) : ℝ :=
  open Classical in ∑ q ∈ F, ((U.filter (incident q)).card : ℝ)

/-- The input coordinates of the points of `U` on a given quadratic graph. -/
noncomputable def curveIncidenceTimes (U : Finset PlanePoint) (q : Coefficients) : Finset ℝ :=
  open Classical in (U.filter (incident q)).image (fun p => p.1)

theorem mem_curveIncidenceTimes (U : Finset PlanePoint) (q : Coefficients) (t : ℝ) :
    t ∈ curveIncidenceTimes U q ↔
      (⟨t, GoldbachAverageIncidence.value q t⟩ : PlanePoint) ∈ U := by
  classical
  unfold curveIncidenceTimes
  constructor
  · intro ht
    obtain ⟨⟨u, y⟩, hp, he⟩ := Finset.mem_image.mp ht
    obtain ⟨hU, hv⟩ := Finset.mem_filter.mp hp
    change u = t at he
    change GoldbachAverageIncidence.value q u = y at hv
    subst t
    subst y
    exact hU
  · intro h
    exact Finset.mem_image.mpr ⟨⟨t, GoldbachAverageIncidence.value q t⟩,
      Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem incidenceCount_eq_sum_times (F : Finset Coefficients) (U : Finset PlanePoint) :
    incidenceCount F U = ∑ q ∈ F, ((curveIncidenceTimes U q).card : ℝ) := by
  classical
  unfold incidenceCount curveIncidenceTimes
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  symm
  apply Finset.card_image_of_injOn
  rintro ⟨t, y⟩ hp ⟨u, z⟩ hp' he
  change t = u at he
  subst u
  have hy : incident q ⟨t,y⟩ := (Finset.mem_filter.mp hp).2
  have hz : incident q ⟨t,z⟩ := (Finset.mem_filter.mp hp').2
  congr 1
  exact hy.symm.trans hz

/-- The geometric input on cells of a dual cutting, before duplicating cells.
The list of curves records assigned dual coefficient points; the list of
primal points records dual planes. Incidences outside these lists are charged
to the stated boundary budget. -/
def RawQuadraticCuttings : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧
    ∀ (F : Finset Coefficients) (U : Finset PlanePoint) (r : ℝ),
      1 ≤ r → r^3 ≤ (F.card : ℝ) → r ≤ (U.card : ℝ) →
      (U.card : ℝ) ≤ (F.card : ℝ)^(5/4 : ℝ) →
      ∃ (k : ℕ) (C : Fin k → Finset Coefficients) (P : Fin k → Finset PlanePoint),
        (k : ℝ) ≤ (L*(F.card : ℝ)^ζ)*r^3 ∧ (∑ s, ((C s).card : ℝ)) ≤ F.card ∧
        (∀ s, ((P s).card : ℝ) ≤ (U.card : ℝ)/r) ∧
        incidenceCount F U ≤ (∑ s, incidenceCount (C s) (P s)) +
          (B*(F.card : ℝ)^ζ)*((U.card : ℝ)*r^2+F.card)

theorem rawQuadraticCuttings_of_logarithmic {L B κ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hraw : ∀ (F : Finset Coefficients) (U : Finset PlanePoint) (r : ℝ),
      1 ≤ r → r^3 ≤ (F.card : ℝ) → r ≤ (U.card : ℝ) →
      (U.card : ℝ) ≤ (F.card : ℝ)^(5/4 : ℝ) →
      ∃ (k : ℕ) (C : Fin k → Finset Coefficients) (P : Fin k → Finset PlanePoint),
        (k : ℝ) ≤ (L*(Real.log (2*U.card))^κ)*r^3 ∧ (∑ s, ((C s).card : ℝ)) ≤ F.card ∧
        (∀ s, ((P s).card : ℝ) ≤ (U.card : ℝ)/r) ∧
        incidenceCount F U ≤ (∑ s, incidenceCount (C s) (P s)) +
          (B*(Real.log (2*U.card))^κ)*((U.card : ℝ)*r^2+F.card)) : RawQuadraticCuttings := by
  intro ζ hζ
  obtain ⟨D,hD,h⟩ := cutting_log_loss hκ hζ
  refine ⟨L*D,B*D,by positivity,by positivity,?_⟩
  intro F U r hr hRn hrm hmn
  have hm : 1 ≤ (U.card : ℝ) := hr.trans hrm
  have h1 : (1 : ℝ)^3 ≤ r^3 := pow_le_pow_left₀ (by norm_num) hr _
  have hn : 1 ≤ (F.card : ℝ) := by simpa only [one_pow] using h1.trans hRn
  have hh := h U.card hm F.card hn hmn
  obtain ⟨k,C,P,hC,hmass,hms,hcover⟩ := hraw F U r hr hRn hrm hmn
  refine ⟨k,C,P,?_,hmass,hms,?_⟩
  · have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hL)
      (show 0 ≤ r^3 by positivity)
    rw [← mul_assoc L D] at hq
    exact hC.trans hq
  · have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hB)
      (show 0 ≤ (U.card : ℝ)*r^2+F.card by positivity)
    rw [← mul_assoc B D] at hq
    exact hcover.trans (add_le_add_right hq _)

/-- The local weak bound with the loss absorbed into an arbitrarily small power. -/
def WeakQuadraticIncidence : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ W : ℝ, 0 ≤ W ∧
    ∀ (F : Finset Coefficients) (U : Finset PlanePoint),
      incidenceCount F U ≤ W * weak U.card F.card δ

/-- The retained-edge bound and the loss from cutting into pseudo-segments
give the weak incidence estimate. `D` bounds the number of pieces per
`n^(3/2) * log(2*n)^κ`; `lost` can include incidences at cut endpoints. -/
theorem weakQuadraticIncidence_of_retained_edges {D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (hret : ∀ (F : Finset Coefficients) (U : Finset PlanePoint), F.Nonempty → U.Nonempty →
      ∃ e lost : ℝ, incidenceCount F U ≤ e+lost ∧
        lost ≤ D*(F.card : ℝ)^(3/2 : ℝ)*(Real.log (2*F.card))^κ ∧
        ∀ p : ℝ, 0 < p → p ≤ 1/4 → e ≤ 8*(U.card : ℝ)/p+p^2*(2*(F.card : ℝ)^2)) :
    WeakQuadraticIncidence := by
  classical
  intro δ hδ
  obtain ⟨A,hA,hlog⟩ := log_loss hκ hδ
  have hDA : 0 ≤ D*A := by positivity
  refine ⟨33+D*A, by positivity,?_⟩
  intro F U
  by_cases hF : F.Nonempty
  · by_cases hU : U.Nonempty
    · obtain ⟨e,lost,hi,hlost,he⟩ := hret F U hF hU
      have hn : 1 ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
      have hn0 : 0 < (F.card : ℝ) := by linarith
      have hm0 : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
      have hh := crossing_cost hm0 hn0 he
      have h3 : 0 ≤ (F.card : ℝ)^(3/2+δ : ℝ) := by positivity
      have hlead : 0 ≤ leading (U.card : ℝ) (F.card : ℝ) := by unfold leading; positivity
      have hl := hlost.trans (mul_le_mul_of_nonneg_left (hlog F.card hn)
        (show 0 ≤ D*(F.card : ℝ)^(3/2 : ℝ) by positivity))
      rw [weak, Real.rpow_add hn0]
      rw [Real.rpow_add hn0] at h3
      nlinarith only [hi, hh, hl, mul_nonneg hDA (add_nonneg hlead hm0.le), h3]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU, incidenceCount, weak, leading, Real.zero_rpow]
      positivity
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF, incidenceCount, weak, leading, Real.zero_rpow]
    positivity

/-- A positive-dimensional dual face is contained in at most two dual planes.
It suffices to choose any two different coefficient points on the face. -/
theorem commonDualPlanes_le_two (U : Finset PlanePoint) {q q' : Coefficients} (hne : q ≠ q') :
    (open Classical in (U.filter (incident q) ∩ U.filter (incident q')).card ≤ 2) := by
  classical
  let X := U.image (fun p => p.1)
  have hg := GoldbachAverageIncidence.card_agreements_le_two q q' hne X
  refine (Finset.card_le_card_of_injOn (fun p : PlanePoint => p.1) ?_ ?_).trans hg
  · intro p hp
    obtain ⟨hpq, hpq'⟩ := Finset.mem_inter.mp hp
    obtain ⟨hpU, hpv⟩ := Finset.mem_filter.mp hpq
    have hpv' := (Finset.mem_filter.mp hpq').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpU, hpv.trans hpv'.symm⟩
  · rintro ⟨t,y⟩ hp ⟨t',y'⟩ hp' htt
    change t = t' at htt
    subst t'
    have hy : incident q ⟨t,y⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
    have hy' : incident q ⟨t,y'⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp').1).2
    congr 1
    exact hy.symm.trans hy'

theorem incidenceCount_le_vertex_bound (F : Finset Coefficients) (U : Finset PlanePoint) :
    incidenceCount F U ≤ 2*(F.card : ℝ)+3*(U.card : ℝ)*(F.card : ℝ)^(2/3 : ℝ) := by
  classical
  exact GoldbachAverageVertexBoundary.incidence_sum_le_vertex_bound F U
    (fun q => U.filter (incident q)) (fun _ _ => Finset.filter_subset _ _)
    (fun _ _ _ _ hne => commonDualPlanes_le_two U hne)

theorem vertexBoundaryCost (V : Finset Coefficients) (U : Finset PlanePoint) {n r A D : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hV : (V.card : ℝ) ≤ A*D*r^3) (hR : r^3 ≤ n) :
    incidenceCount V U ≤ (2*A+3*A^(2/3 : ℝ))*D*((U.card : ℝ)*r^2+n) :=
  (incidenceCount_le_vertex_bound V U).trans
    (GoldbachAverageVertexBoundary.vertex_bound_at_cutting (by positivity) (by positivity)
      hr hA hD hV hR)

theorem incidenceCount_small (F : Finset Coefficients) (U : Finset PlanePoint) :
    incidenceCount F U ≤ 2*(F.card : ℝ)+(U.card : ℝ)^3 := by
  classical
  let points := fun q : Coefficients => U.filter (incident q)
  have hsub : ∀ q ∈ F, points q ⊆ U := fun _ _ => Finset.filter_subset _ _
  have hpair : ∀ q ∈ F, ∀ q' ∈ F, q ≠ q' → (points q ∩ points q').card ≤ 2 :=
    fun _ _ _ _ hne => commonDualPlanes_le_two U hne
  have h := GoldbachAverageCrossing.incidence_card_le_two_mul_add_cube F U points hsub hpair
  unfold incidenceCount points at *
  exact_mod_cast h

theorem quadraticIncidence_of_cuttings (hraw : RawQuadraticCuttings)
    (hweak : WeakQuadraticIncidence) : QuadraticIncidence := by
  classical
  intro η hη
  let δ := 5*η/22
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L,B,hL,hB,hraw⟩ := hraw δ hδ
  obtain ⟨W,hW,hweak⟩ := hweak δ hδ
  let A := 1 + W + 4*((L+1)*W+B)
  have hX : 0 ≤ 4*((L+1)*W+B) := by positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 < A := by linarith
  have hAW : W ≤ A := by dsimp [A]; linarith
  have hAC : 4*((L+1)*W+B) ≤ A := by dsimp [A]; linarith
  refine ⟨4*A, by positivity, ?_⟩
  intro F U
  dsimp only
  unfold IncidenceBound
  intro V _
  have hcount : (∑ p ∈ V, (((F.filter fun q => incident q p)).card : ℝ)) = incidenceCount F V := by
    unfold incidenceCount
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_comm
  change (∑ p ∈ V, (((F.filter fun q => incident q p)).card : ℝ)) ≤ _
  rw [hcount]
  by_cases hF : F.Nonempty
  · by_cases hV : V.Nonempty
    · have hn : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr hF
      have hm : (1 : ℝ) ≤ V.card := by exact_mod_cast Finset.card_pos.mpr hV
      have hW' := (hweak F V).trans (mul_le_mul_of_nonneg_right hAW (show 0 ≤ weak V.card F.card δ by
        unfold weak leading; positivity))
      have hcut (_hl : (F.card : ℝ)^(1/3 : ℝ) ≤ V.card)
          (hu : (V.card : ℝ) ≤ (F.card : ℝ)^(5/4 : ℝ))
          (r : ℝ) (hr : 1 ≤ r) (hRn : r ≤ (F.card : ℝ)^(1/3 : ℝ)) (hmr : r ≤ V.card) :
          incidenceCount F V ≤ A*(F.card : ℝ)^δ*cuttingCost V.card F.card r δ := by
        have hr0 : 0 < r := by linarith
        have hR : r^3 ≤ (F.card : ℝ) := by
          calc
            _ ≤ ((F.card : ℝ)^(1/3 : ℝ))^3 := pow_le_pow_left₀ hr0.le hRn _
            _ = _ := by rw [← Real.rpow_mul_natCast (by positivity),
              show (1/3*(3 : ℕ) : ℝ)=1 by norm_num, Real.rpow_one]
        obtain ⟨k,C,P,hC,hmass,hms,hcover⟩ := hraw F V r hr hR hmr hu
        let d := (F.card : ℝ)^δ
        have hd : 0 ≤ d := by dsimp [d]; positivity
        have hd1 : 1 ≤ d := Real.one_le_rpow hn hδ.le
        have h := cost_of_raw_cutting (Finset.univ : Finset (Fin k)) C P incident
          (by positivity : 0 ≤ (V.card : ℝ)) (by positivity : 0 ≤ (F.card : ℝ)) hr0 hR
          (mul_nonneg hL hd) hW (mul_nonneg hB hd) hδ.le
          (by simpa using hC) hmass (fun s _ => hms s) hweak hcover
        have hfac : 4*((L*d+1)*W+B*d) ≤ A*d := by
          have H := mul_le_mul_of_nonneg_right hAC hd
          nlinarith only [H, mul_nonneg hW (sub_nonneg.mpr hd1)]
        exact h.trans (mul_le_mul_of_nonneg_right hfac (show 0 ≤ cuttingCost V.card F.card r δ by
          unfold cuttingCost leading; positivity))
      have h := sharpen_with_cutting_loss hm hn hA hδ.le hδ.le hW' (incidenceCount_small F V) hcut
      have he : δ + δ = 5*η/11 := by dsimp [δ]; ring
      rwa [he] at h
    · simp [Finset.not_nonempty_iff_eq_empty.mp hV, incidenceCount, Real.zero_rpow]
      positivity
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF, incidenceCount, Real.zero_rpow]
    positivity

/-- The integer-template translation bound from the two geometric inputs
used by the dual-cutting proof. -/
theorem cubicTranslationMean_of_cuttings (hraw : RawQuadraticCuttings)
    (hweak : WeakQuadraticIncidence) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : GoldbachAverageTrajectory.Cubic) (M : ℤ), 1 ≤ M →
      ∀ (B : Finset ℤ), B ⊆ Finset.Icc 1 M → 1 ≤ B.card →
      ∀ (T : Finset ℝ), T.card = B.card^2 →
      (∑ t ∈ T, (GoldbachAverageTrajectory.energy B P t : ℝ))/T.card ≤
        A*(M : ℝ)^ε*(B.card : ℝ)^5 :=
  cubicTranslationMean (quadraticIncidence_of_cuttings hraw hweak) ε hε

end GoldbachAverageCutting

#print axioms GoldbachAverageCutting.sharpen
#print axioms GoldbachAverageCutting.aggregate
#print axioms GoldbachAverageCutting.log_loss
#print axioms GoldbachAverageCutting.exists_block_assignment
#print axioms GoldbachAverageCutting.block_budget
#print axioms GoldbachAverageCutting.cost_of_raw_cutting
#print axioms GoldbachAverageCutting.rawQuadraticCuttings_of_logarithmic
#print axioms GoldbachAverageCutting.weakQuadraticIncidence_of_retained_edges
#print axioms GoldbachAverageCutting.quadraticIncidence_of_cuttings
#print axioms GoldbachAverageCutting.cubicTranslationMean_of_cuttings
