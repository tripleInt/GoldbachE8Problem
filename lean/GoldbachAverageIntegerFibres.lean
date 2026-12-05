import GoldbachAverageTrajectory
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Pi
import Mathlib.Order.Interval.Finset.Nat

/- Divisor estimates from goldbach-proofs, Taskaff37cc2582121318628cf4b, Apache-2.0 (racerace, 7a2ea728). -/
namespace GoldbachAverageDivisorTools

noncomputable section

lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


lemma int_card (z : ℤ) : z.divisors.card = 2*z.natAbs.divisors.card := by
  unfold Int.divisors
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map, two_mul]

end
end GoldbachAverageDivisorTools


namespace GoldbachAverageIntegerFibres

open scoped BigOperators

abbrev Tuple := Fin 4 → ℤ

def moment (x : Tuple) (j : ℕ) : ℤ := ∑ i, x i ^ j

def centered (x : Tuple) (s : ℤ) : Tuple := fun i => 4 * x i - s

def factors (z : Tuple) : ℤ × ℤ × ℤ :=
  (z 0 + z 1, z 0 + z 2, z 1 + z 2)

lemma centered_sum (x : Tuple) (s : ℤ) (h : moment x 1 = s) :
    ∑ i, centered x s i = 0 := by
  simp [moment, Fin.sum_univ_succ] at h
  simp [centered, Fin.sum_univ_succ]
  linarith

lemma centered_sq (x : Tuple) (s t : ℤ) (h₁ : moment x 1 = s) (h₂ : moment x 2 = t) :
    ∑ i, centered x s i ^ 2 = 16 * t - 4 * s ^ 2 := by
  simp [moment, Fin.sum_univ_succ] at h₁ h₂
  simp [centered, Fin.sum_univ_succ]
  rw [← h₂, ← h₁]
  ring

lemma centered_cube (x : Tuple) (s t r : ℤ)
    (h₁ : moment x 1 = s) (h₂ : moment x 2 = t) (h₃ : moment x 3 = r) :
    ∑ i, centered x s i ^ 3 = 64 * r - 48 * s * t + 8 * s ^ 3 := by
  simp [moment, Fin.sum_univ_succ] at h₁ h₂ h₃
  simp [centered, Fin.sum_univ_succ]
  rw [← h₃, ← h₂, ← h₁]
  ring

lemma factors_product (z : Tuple) (h : ∑ i, z i = 0) :
    (-3 : ℤ) * (factors z).1 * (factors z).2.1 * (factors z).2.2 = ∑ i, z i ^ 3 := by
  simp [Fin.sum_univ_succ] at h
  have hz : z 3 = -(z 0 + z 1 + z 2) := by linarith
  simp [factors, Fin.sum_univ_succ, hz]
  ring

lemma factors_sq (z : Tuple) (h : ∑ i, z i = 0) :
    (factors z).1 ^ 2 + (factors z).2.1 ^ 2 + (factors z).2.2 ^ 2 = ∑ i, z i ^ 2 := by
  simp [Fin.sum_univ_succ] at h
  have hz : z 3 = -(z 0 + z 1 + z 2) := by linarith
  simp [factors, Fin.sum_univ_succ, hz]
  ring

lemma factors_inj {z w : Tuple} (hz : ∑ i, z i = 0) (hw : ∑ i, w i = 0)
    (h : factors z = factors w) : z = w := by
  simp [Fin.sum_univ_succ] at hz hw
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
  have h₃ := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
  simp only [factors] at h₁ h₂ h₃
  funext i
  fin_cases i <;> simp <;> linarith

lemma centered_injective (s : ℤ) : Function.Injective (fun x => centered x s) := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [centered] at hi
  omega

/-- For nonzero product the first two factors determine the tuple. -/
theorem card_of_product_ne_zero (F : Finset Tuple) (s n : ℤ) (hn : n ≠ 0)
    (hs : ∀ x ∈ F, moment x 1 = s)
    (hnF : ∀ x ∈ F,
      let p := factors (centered x s)
      p.1 * p.2.1 * p.2.2 = n) :
    F.card ≤ n.divisors.card ^ 2 := by
  let label : Tuple → ℤ × ℤ := fun x => ((factors (centered x s)).1, (factors (centered x s)).2.1)
  rw [pow_two, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn label
  · intro x hx
    have h := hnF x hx
    dsimp at h
    apply Finset.mem_product.mpr
    constructor
    · exact Int.mem_divisors.mpr ⟨⟨(factors (centered x s)).2.1 * (factors (centered x s)).2.2, by simpa [label, mul_assoc] using h.symm⟩, hn⟩
    · exact Int.mem_divisors.mpr ⟨⟨(factors (centered x s)).1 * (factors (centered x s)).2.2, by simpa [label, mul_left_comm, mul_assoc] using h.symm⟩, hn⟩
  · intro x hx y hy hxy
    have h₁ := congrArg Prod.fst hxy
    have h₂ := congrArg Prod.snd hxy
    dsimp [label] at h₁ h₂
    have hnX := hnF x hx
    have hnY := hnF y hy
    dsimp at hnX hnY
    have hp : (factors (centered y s)).1 * (factors (centered y s)).2.1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hnY
      exact hn hnY.symm
    have h₃ : (factors (centered x s)).2.2 = (factors (centered y s)).2.2 := by
      apply mul_left_cancel₀ hp
      rw [← h₁, ← h₂]
      nth_rw 2 [h₁]
      nth_rw 2 [h₂]
      rw [hnX, hnY]
    apply centered_injective s
    apply factors_inj _ _ (Prod.ext h₁ (Prod.ext h₂ h₃))
    · exact centered_sum x s (hs x hx)
    · exact centered_sum y s (hs y hy)

end GoldbachAverageIntegerFibres


namespace GoldbachAverageIntegerFibres

open UniqueFactorizationMonoid

noncomputable local instance : StrongNormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

private def gaussNorm : GaussianInt →* ℕ where
  toFun z := z.norm.natAbs
  map_one' := by simp
  map_mul' x y := by simp [Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma gaussNorm_lower (p : GaussianInt) (hp : Irreducible p) :
    2 ≤ gaussNorm p := by
  unfold gaussNorm
  change 2 ≤ p.norm.natAbs
  have h₀ : p.norm.natAbs ≠ 0 := by
    simpa [GaussianInt.norm_eq_zero] using hp.ne_zero
  have h₁ : p.norm.natAbs ≠ 1 := fun h => hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
  omega

private def gaussBox (K : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K)).image
    (fun p : ℤ × ℤ => ⟨p.1, p.2⟩)

private lemma mem_gaussBox (K : ℕ) (p : GaussianInt) (hp : gaussNorm p ≤ K) :
    p ∈ gaussBox K := by
  have hₙ : p.norm ≤ (K : ℤ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast hp
  have hnorm : p.norm = p.re ^ 2 + p.im ^ 2 := by simp [Zsqrtd.norm, pow_two]
  have hK : (0 : ℤ) ≤ K := by positivity
  have bound (x : ℤ) (hx : x ^ 2 ≤ K) : -(K : ℤ) ≤ x ∧ x ≤ K := by
    apply abs_le.mp
    by_contra! h
    have h₁ : 1 ≤ |x| := by omega
    have hmul : |x| ≤ |x| * |x| := by
      simpa using mul_le_mul_of_nonneg_left h₁ (abs_nonneg x)
    rw [← pow_two, sq_abs] at hmul
    omega
  have h₁ := bound p.re (by nlinarith [sq_nonneg p.im])
  have h₂ := bound p.im (by nlinarith [sq_nonneg p.re])
  exact Finset.mem_image.mpr ⟨(p.re, p.im),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h₁, Finset.mem_Icc.mpr h₂⟩, by cases p; rfl⟩

private lemma gauss_factors_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : GaussianInt, z ≠ 0 →
      (∏ p ∈ (normalizedFactors z).toFinset, ((normalizedFactors z).count p + 1 : ℕ) : ℝ)
        ≤ C * (gaussNorm z : ℝ) ^ ε := by
  let K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  let A : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1))
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A ^ (gaussBox K).card, by positivity, fun z hz => ?_⟩
  let N := normalizedFactors z
  let g : GaussianInt → ℝ := fun p => if gaussNorm p < K then A else 1
  have hprod : (gaussNorm z : ℝ) ^ ε =
      ∏ p ∈ N.toFinset, ((gaussNorm p : ℝ) ^ ε) ^ N.count p := by
    have hn : gaussNorm N.prod = gaussNorm z := by
      change N.prod.norm.natAbs = z.norm.natAbs
      rw [Zsqrtd.norm_eq_of_associated (show (-1 : ℤ) ≤ 0 by norm_num)
        (prod_normalizedFactors hz)]
    rw [← hn, Finset.prod_multiset_count, map_prod]
    simp only [map_pow]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hg : ∏ p ∈ N.toFinset, g p ≤ A ^ (gaussBox K).card := by
    simp only [g]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hA
    apply Finset.card_le_card
    intro p hp
    exact mem_gaussBox K p (Finset.mem_filter.mp hp).2.le
  push_cast
  calc
    _ ≤ ∏ p ∈ N.toFinset, g p * ((gaussNorm p : ℝ) ^ ε) ^ N.count p := by
      apply Finset.prod_le_prod₀ (fun p _ => by positivity)
      intro p hp
      have hir := irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      exact GoldbachAverageDivisorTools.divisor_factor_le hε hK (gaussNorm_lower p hir) _
    _ = (∏ p ∈ N.toFinset, g p) * (gaussNorm z : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hprod]
    _ ≤ _ := by gcongr

end GoldbachAverageIntegerFibres

namespace GoldbachAverageIntegerFibres

open UniqueFactorizationMonoid

noncomputable local instance : StrongNormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

private lemma gauss_divisors_card (F : Finset GaussianInt) (z : GaussianInt) (hz : z ≠ 0)
    (hF : ∀ x ∈ F, x ∣ z) :
    F.card ≤ (gaussBox 1).card *
      ∏ p ∈ (normalizedFactors z).toFinset, ((normalizedFactors z).count p + 1) := by
  let N := normalizedFactors z
  have hn (x : ↥F) : x.val ≠ 0 := fun he => hz (zero_dvd_iff.mp (he ▸ hF x x.property))
  have hsub (x : ↥F) : normalizedFactors x.val ≤ N :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (hn x) hz).mp (hF x x.property)
  have hu (x : ↥F) : ∃ u : GaussianIntˣ,
      (normalizedFactors x.val).prod * (u : GaussianInt) = x.val :=
    prod_normalizedFactors (hn x)
  choose u hu using hu
  let encode (x : ↥F) : ↥(gaussBox 1) × (∀ p : ↥N.toFinset, Fin (N.count p.val + 1)) :=
    (⟨u x, mem_gaussBox 1 _ (by
        have h := Zsqrtd.norm_eq_one_iff.mpr (u x).isUnit
        change (↑(u x) : GaussianInt).norm.natAbs ≤ 1
        omega)⟩,
      fun p => ⟨(normalizedFactors x.val).count p.val,
        Nat.lt_succ_of_le ((Multiset.le_iff_count.mp (hsub x)) p)⟩)
  have henc : Function.Injective encode := by
    intro x y he
    have heu : (u x : GaussianInt) = u y := congrArg (fun p => p.1.val) he
    have hm : normalizedFactors x.val = normalizedFactors y.val := by
      apply Multiset.ext.mpr
      intro p
      by_cases hp : p ∈ N.toFinset
      · exact congrArg (fun v => (v.2 ⟨p, hp⟩).val) he
      · have hNp : N.count p = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hp)
        have hx := (Multiset.le_iff_count.mp (hsub x)) p
        have hy := (Multiset.le_iff_count.mp (hsub y)) p
        rw [hNp] at hx hy
        omega
    apply Subtype.ext
    rw [← hu x, ← hu y, hm, heu]
  have h := Fintype.card_le_of_injective encode henc
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, Fintype.card_coe] at h
  simp only [Fintype.card_fin] at h
  rw [← Finset.prod_coe_sort (f := fun p : GaussianInt => N.count p + 1)]
  exact h

/-- A finite family of Gaussian divisors has arbitrarily small power growth in the norm. -/
private theorem gauss_divisors_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset GaussianInt) (z : GaussianInt), z ≠ 0 →
      (∀ x ∈ F, x ∣ z) → (F.card : ℝ) ≤ C * (gaussNorm z : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := gauss_factors_bound hε
  refine ⟨((gaussBox 1).card + 1 : ℕ) * C, by positivity, fun F z hz hF => ?_⟩
  have hc : (F.card : ℝ) ≤ (gaussBox 1).card *
      (∏ p ∈ (normalizedFactors z).toFinset, ((normalizedFactors z).count p + 1 : ℕ) : ℝ) := by
    exact_mod_cast gauss_divisors_card F z hz hF
  calc
    (F.card : ℝ) ≤ _ := hc
    _ ≤ ((gaussBox 1).card + 1 : ℕ) * (C * (gaussNorm z : ℝ) ^ ε) := by
      exact mul_le_mul (by exact_mod_cast Nat.le_succ (gaussBox 1).card) (h z hz)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- The number of ordered signed representations of a positive integer as two squares
has arbitrarily small power growth. -/
theorem card_two_squares_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset (ℤ × ℤ)) (n : ℤ), 0 < n →
      (∀ p ∈ F, p.1 ^ 2 + p.2 ^ 2 = n) → (F.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := gauss_divisors_bound (show 0 < ε / 2 by positivity)
  refine ⟨C, hC, fun F n hn hF => ?_⟩
  let encode : (ℤ × ℤ) ↪ GaussianInt :=
    ⟨fun p => ⟨p.1, p.2⟩, fun a b hab => Prod.ext (congrArg Zsqrtd.re hab) (congrArg Zsqrtd.im hab)⟩
  have hn' : (n : GaussianInt) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hD (x : GaussianInt) (hx : x ∈ F.map encode) : x ∣ (n : GaussianInt) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    refine ⟨star (encode p), ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj]
    congr 1
    change n = p.1 * p.1 - (-1) * p.2 * p.2
    linarith only [hF p hp]
  have hnNorm : (gaussNorm (n : GaussianInt) : ℝ) = (n : ℝ) ^ 2 := by
    change (((n : GaussianInt).norm.natAbs : ℕ) : ℝ) = (n : ℝ) ^ 2
    rw [GaussianInt.natCast_natAbs_norm]
    simp [Zsqrtd.norm, pow_two]
  calc
    (F.card : ℝ) = ((F.map encode).card : ℝ) := by simp
    _ ≤ C * (gaussNorm (n : GaussianInt) : ℝ) ^ (ε / 2) := h _ _ hn' hD
    _ = _ := by
      rw [hnNorm, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (n : ℝ))]
      congr 2
      push_cast
      ring

end GoldbachAverageIntegerFibres

namespace GoldbachAverageIntegerFibres

private lemma count_zero_axis (F : Finset Tuple) (s n : ℤ)
    (hs : ∀ x ∈ F, moment x 1 = s)
    {label : Tuple → ℤ × ℤ} {insertZero : ℤ × ℤ → ℤ × ℤ × ℤ}
    (hrec : ∀ x ∈ F, insertZero (label x) = factors (centered x s))
    (hsq : ∀ x ∈ F, (label x).1 ^ 2 + (label x).2 ^ 2 = n)
    {D : ℝ} (hD : ∀ A : Finset (ℤ × ℤ), (∀ p ∈ A, p.1 ^ 2 + p.2 ^ 2 = n) →
       (A.card : ℝ) ≤ D) : (F.card : ℝ) ≤ D := by
  have hi : Set.InjOn label (↑F : Set Tuple) := by
    intro x hx y hy he
    apply centered_injective s
    exact factors_inj (centered_sum x s (hs x hx)) (centered_sum y s (hs y hy))
      ((hrec x hx).symm.trans ((congrArg insertZero he).trans (hrec y hy)))
  rw [← Finset.card_image_of_injOn hi]
  apply hD
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  exact hsq x hx

private lemma count_zero_product (F : Finset Tuple) (s n : ℤ)
    (hs : ∀ x ∈ F, moment x 1 = s)
    (hN : ∀ x ∈ F, ∑ i, centered x s i ^ 2 = n)
    (h0 : ∀ x ∈ F,
      let p := factors (centered x s)
      p.1 * p.2.1 * p.2.2 = 0)
    {D : ℝ} (hD : ∀ A : Finset (ℤ × ℤ), (∀ p ∈ A, p.1 ^ 2 + p.2 ^ 2 = n) →
       (A.card : ℝ) ≤ D) : (F.card : ℝ) ≤ 3 * D := by
  let p := fun x => factors (centered x s)
  let F₁ := F.filter (fun x => (p x).1 = 0)
  let F₂ := F.filter (fun x => (p x).2.1 = 0)
  let F₃ := F.filter (fun x => (p x).2.2 = 0)
  have hcover : F ⊆ F₁ ∪ F₂ ∪ F₃ := by
    intro x hx
    simpa [F₁, F₂, F₃, hx, mul_eq_zero, or_assoc, p] using h0 x hx
  have h₁ : (F₁.card : ℝ) ≤ D := by
    apply count_zero_axis F₁ s n (fun x hx => hs x (Finset.mem_filter.mp hx).1)
      (label := fun x => (p x).2) (insertZero := fun q => (0, q))
    · intro x hx
      exact Prod.ext (Finset.mem_filter.mp hx).2.symm rfl
    · intro x hx
      have hl : (p x).1 = 0 := (Finset.mem_filter.mp hx).2
      have h := (factors_sq _ (centered_sum x s (hs x (Finset.mem_filter.mp hx).1))).trans
        (hN x (Finset.mem_filter.mp hx).1)
      change (p x).1 ^ 2 + (p x).2.1 ^ 2 + (p x).2.2 ^ 2 = n at h
      simpa [hl] using h
    · exact hD
  have h₂ : (F₂.card : ℝ) ≤ D := by
    apply count_zero_axis F₂ s n (fun x hx => hs x (Finset.mem_filter.mp hx).1)
      (label := fun x => ((p x).1, (p x).2.2)) (insertZero := fun q => (q.1, 0, q.2))
    · intro x hx
      exact Prod.ext rfl (Prod.ext (Finset.mem_filter.mp hx).2.symm rfl)
    · intro x hx
      have hl : (p x).2.1 = 0 := (Finset.mem_filter.mp hx).2
      have h := (factors_sq _ (centered_sum x s (hs x (Finset.mem_filter.mp hx).1))).trans
        (hN x (Finset.mem_filter.mp hx).1)
      change (p x).1 ^ 2 + (p x).2.1 ^ 2 + (p x).2.2 ^ 2 = n at h
      simpa [hl] using h
    · exact hD
  have h₃ : (F₃.card : ℝ) ≤ D := by
    apply count_zero_axis F₃ s n (fun x hx => hs x (Finset.mem_filter.mp hx).1)
      (label := fun x => ((p x).1, (p x).2.1)) (insertZero := fun q => (q.1, q.2, 0))
    · intro x hx
      exact Prod.ext rfl (Prod.ext rfl (Finset.mem_filter.mp hx).2.symm)
    · intro x hx
      have hl : (p x).2.2 = 0 := (Finset.mem_filter.mp hx).2
      have h := (factors_sq _ (centered_sum x s (hs x (Finset.mem_filter.mp hx).1))).trans
        (hN x (Finset.mem_filter.mp hx).1)
      change (p x).1 ^ 2 + (p x).2.1 ^ 2 + (p x).2.2 ^ 2 = n at h
      simpa [hl] using h
    · exact hD
  have hc : F.card ≤ F₁.card + F₂.card + F₃.card := by
    calc
      F.card ≤ _ := Finset.card_le_card hcover
      _ ≤ (F₁ ∪ F₂).card + F₃.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  push_cast at *
  linarith only [(show (F.card : ℝ) ≤ F₁.card + F₂.card + F₃.card by exact_mod_cast hc), h₁, h₂, h₃]

end GoldbachAverageIntegerFibres


namespace GoldbachAverageIntegerFibres

/-- Every integer fibre of the first three power sums has cardinality
at most a constant times an arbitrarily small power of the height. -/
theorem card_moment_fibre_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℤ), 1 ≤ M → ∀ (F : Finset Tuple) (s t r : ℤ),
      (∀ x ∈ F, ∀ i, |x i| ≤ M) →
      (∀ x ∈ F, moment x 1 = s ∧ moment x 2 = t ∧ moment x 3 = r) →
      (F.card : ℝ) ≤ C * (M : ℝ) ^ η := by
  let δ : ℝ := η / 6
  let β : ℝ := η / 2
  obtain ⟨A, hA, hDiv⟩ := GoldbachAverageDivisorTools.card_divisors_le_rpow
    (show 0 < δ by dsimp [δ]; positivity)
  obtain ⟨B, hB, hSq⟩ := card_two_squares_bound (show 0 < β by dsimp [β]; positivity)
  let C₁ := (2 * A * (4096 : ℝ) ^ δ) ^ 2
  let C₂ := 3 * B * (256 : ℝ) ^ β
  refine ⟨C₁ + C₂ + 3, by dsimp [C₁, C₂]; positivity, fun M hM F s t r hsize hm => ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : 0 < (M : ℝ) := by linarith
  have hpow : 1 ≤ (M : ℝ) ^ η := Real.one_le_rpow hMr hη.le
  have hC₁ : 0 ≤ C₁ := sq_nonneg _
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  by_cases hF : F.Nonempty
  swap
  · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp only [hFe, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨a, ha⟩ := hF
  let p : Tuple → ℤ × ℤ × ℤ := fun x => factors (centered x s)
  let n := (p a).1 * (p a).2.1 * (p a).2.2
  let N := 16 * t - 4 * s ^ 2
  have hN (x : Tuple) (hx : x ∈ F) : ∑ i, centered x s i ^ 2 = N :=
    centered_sq x s t (hm x hx).1 (hm x hx).2.1
  have hn (x : Tuple) (hx : x ∈ F) : (p x).1 * (p x).2.1 * (p x).2.2 = n := by
    have eq (y : Tuple) (hy : y ∈ F) :
        (-3 : ℤ) * (p y).1 * (p y).2.1 * (p y).2.2 = 64 * r - 48 * s * t + 8 * s ^ 3 :=
      (factors_product _ (centered_sum _ _ (hm y hy).1)).trans
        (centered_cube y s t r (hm y hy).1 (hm y hy).2.1 (hm y hy).2.2)
    dsimp [n]
    linarith only [eq x hx, eq a ha]
  have hs : |s| ≤ 4 * M := by
    have h := (hm a ha).1
    simp [moment, Fin.sum_univ_succ] at h
    apply abs_le.mpr
    have h₀ := abs_le.mp (hsize a ha 0)
    have h₁ := abs_le.mp (hsize a ha 1)
    have h₂ := abs_le.mp (hsize a ha 2)
    have h₃ := abs_le.mp (hsize a ha 3)
    omega
  have hz (i : Fin 4) : |centered a s i| ≤ 8 * M := by
    apply abs_le.mpr
    have h₁ := abs_le.mp hs
    have h₂ := abs_le.mp (hsize a ha i)
    simp only [centered]
    omega
  have hzsum (i j : Fin 4) : |centered a s i + centered a s j| ≤ 16 * M := by
    apply abs_le.mpr
    have h₁ := abs_le.mp (hz i)
    have h₂ := abs_le.mp (hz j)
    omega
  by_cases hne : n = 0
  · have h0 (x : Tuple) (hx : x ∈ F) : (p x).1 * (p x).2.1 * (p x).2.2 = 0 :=
      (hn x hx).trans hne
    have hp : 0 ≤ N := by
      rw [← hN a ha]
      positivity
    by_cases hNz : N = 0
    · have hcard := count_zero_product F s N (fun x hx => (hm x hx).1) hN h0 (D := 1) (by
        intro S hS
        have hc : S.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          have zero (p : ℤ × ℤ) (hp : p ∈ S) : p = (0, 0) := by
            have he := (hS p hp).trans hNz
            obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg p.1) (sq_nonneg p.2)).mp he
            exact Prod.ext (by simpa [pow_two] using h₁) (by simpa [pow_two] using h₂)
          exact (zero _ hx).trans (zero _ hy).symm
        exact_mod_cast hc)
      calc
        _ ≤ 3 := by linarith
        _ = (3 : ℝ) * 1 := by ring
        _ ≤ (C₁ + C₂ + 3) * (M : ℝ) ^ η :=
          mul_le_mul (by linarith) hpow (by norm_num) (by positivity)
    · have hp' : 0 < N := lt_of_le_of_ne hp (Ne.symm hNz)
      have hcard := count_zero_product F s N (fun x hx => (hm x hx).1) hN h0
        (D := B * (N : ℝ) ^ β) (fun S hS => hSq S N hp' hS)
      have hheight : N ≤ 256 * M ^ 2 := by
        have hsq (i : Fin 4) : centered a s i ^ 2 ≤ (8 * M) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
        rw [← hN a ha]
        calc
          _ ≤ ∑ _ : Fin 4, (8 * M) ^ 2 := Finset.sum_le_sum (fun i _ => hsq i)
          _ = _ := by simp; ring
      have hheight' : (N : ℝ) ≤ 256 * (M : ℝ) ^ 2 := by exact_mod_cast hheight
      have hscale : (256 * (M : ℝ) ^ 2) ^ β = (256 : ℝ) ^ β * (M : ℝ) ^ η := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hMp.le]
        norm_num
        rw [show (2 : ℝ) * β = η by dsimp [β]; ring]
        exact Or.inl rfl
      calc
        _ ≤ 3 * (B * (N : ℝ) ^ β) := hcard
        _ ≤ 3 * (B * (256 * (M : ℝ) ^ 2) ^ β) := by
          gcongr
        _ = C₂ * (M : ℝ) ^ η := by rw [hscale]; dsimp [C₂]; ring
        _ ≤ _ := by gcongr; linarith
  · have hc := card_of_product_ne_zero F s n hne (fun x hx => (hm x hx).1) hn
    have hc' : (F.card : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := by exact_mod_cast hc
    have hn' : n.natAbs ≠ 0 := by simpa using hne
    have hd := hDiv n.natAbs hn'
    have hheight : |n| ≤ (16 * M) ^ 3 := by
      dsimp [n, p, factors]
      rw [abs_mul, abs_mul, pow_succ, pow_two]
      gcongr <;> apply hzsum
    have hheight' : (n.natAbs : ℝ) ≤ 4096 * (M : ℝ) ^ 3 := by
      have hcast : (|n| : ℝ) ≤ (16 * (M : ℝ)) ^ 3 := by exact_mod_cast hheight
      rw [Nat.cast_natAbs, Int.cast_abs]
      nlinarith
    have hscale : (4096 * (M : ℝ) ^ 3) ^ δ = (4096 : ℝ) ^ δ * (M : ℝ) ^ β := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hMp.le]
      norm_num
      rw [show (3 : ℝ) * δ = β by dsimp [δ, β]; ring]
      exact Or.inl rfl
    have hβscale : ((M : ℝ) ^ β) ^ 2 = (M : ℝ) ^ η := by
      rw [← Real.rpow_mul_natCast hMp.le]
      norm_num
      rw [show β * 2 = η by dsimp [β]; ring]
    calc
      _ ≤ (n.divisors.card : ℝ) ^ 2 := hc'
      _ = (2 * (n.natAbs.divisors.card : ℝ)) ^ 2 := by
        rw [GoldbachAverageDivisorTools.int_card]
        push_cast
        norm_num
      _ ≤ (2 * (A * (n.natAbs : ℝ) ^ δ)) ^ 2 := by gcongr
      _ ≤ (2 * (A * (4096 * (M : ℝ) ^ 3) ^ δ)) ^ 2 := by gcongr
      _ = C₁ * (M : ℝ) ^ η := by rw [hscale]; dsimp [C₁]; simp only [mul_pow]; rw [hβscale]; ring
      _ ≤ _ := by gcongr; linarith

end GoldbachAverageIntegerFibres



namespace GoldbachAverageIntegerFibres

/-- Uniform height bound for the weights of the integer-template trajectories. -/
theorem weight_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℤ), 1 ≤ M → ∀ (B : Finset ℤ),
      (∀ x ∈ B, |x| ≤ M) → ∀ s : GoldbachAverageTrajectory.Moment,
      (GoldbachAverageTrajectory.weight B s : ℝ) ≤ C * (M : ℝ) ^ η := by
  obtain ⟨C, hC, H⟩ := card_moment_fibre_bound hη
  refine ⟨C, hC, fun M hM B hB s => ?_⟩
  let encode : GoldbachAverageTrajectory.Tuple B ↪ Tuple :=
    ⟨fun x i => (x i).val, fun x y h => funext fun i => Subtype.ext (congrFun h i)⟩
  let F := (Finset.univ.filter (fun x : GoldbachAverageTrajectory.Tuple B =>
    GoldbachAverageTrajectory.powerSums x = s)).map encode
  have hcard : F.card = GoldbachAverageTrajectory.weight B s := Finset.card_map _
  rw [← hcard]
  apply H M hM F s.1 s.2.1 s.2.2
  · intro x hx i
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact hB _ (y i).property
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hs := (Finset.mem_filter.mp hy).2
    change moment (fun i => (y i).val) 1 = s.1 ∧
      moment (fun i => (y i).val) 2 = s.2.1 ∧ moment (fun i => (y i).val) 3 = s.2.2
    exact ⟨by simpa [moment, GoldbachAverageTrajectory.powerSums] using congrArg Prod.fst hs,
      by simpa [moment, GoldbachAverageTrajectory.powerSums] using congrArg (fun u => u.2.1) hs,
      by simpa [moment, GoldbachAverageTrajectory.powerSums] using congrArg (fun u => u.2.2) hs⟩

end GoldbachAverageIntegerFibres





