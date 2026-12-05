import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting finite families with no common ordered triple

The finite proof uses the half-split Gram argument of Janzer, Janzer, Methuku
and Tardos (arXiv:2411.07188, §2.2).  The degree cap can be obtained by
cloning and does not require an almost-regular subgraph theorem.

Let M be the total size of at most n injective lists on at most n symbols.
If M < 3n the bound M ≤ 46 n^(3/2) is immediate. Otherwise put
L = ceil(M/n) ≤ 2M/n. Split each list into consecutive chunks of length
at most L. This produces at most n + M/L ≤ 2n lists. Next split the
appearances of each symbol into groups of at most L, giving a separate
symbol for each group. At most n + M/L ≤ 2n symbols result. No two new
lists from the same old list share a symbol. An ordered triple common
to two lists from different old lists maps to a common ordered triple
of distinct old symbols, so the forbidden pattern is preserved.

Split each new list i into successive halves of sizes lᵢ,rᵢ differing
by at most one. For each ordered symbol pair define its sign in a half
to be 1 if it occurs in that order, -1 for the opposite order, and 0
if one of its symbols is missing or both symbols coincide. For i ≠ j
and each h, let pᵢⱼₕ be the number of common symbols in half h and let
Qᵢⱼₕ be the inner product of the two sign vectors. The relation of
preceding in both orders is transitive with no chains of length three.
Color a common symbol by whether it has a predecessor in this relation.
Each color class has reverse order. For color sizes a,b, the within-color
contribution is -a(a-1)-b(b-1), and the cross-color contribution is at
most 2ab. Thus Qᵢⱼₕ ≤ pᵢⱼₕ. If both halves have nonempty common-symbol
sets, each is fully reversed: a concordant pair in one half together
with any common symbol in the other half would be a common ordered triple.
Then Qᵢⱼ₀+Qᵢⱼ₁ = pᵢⱼ₀+pᵢⱼ₁-(pᵢⱼ₀²+pᵢⱼ₁²).
In either case Qᵢⱼ₀+Qᵢⱼ₁ ≤ pᵢⱼ₀+pᵢⱼ₁-2 pᵢⱼ₀ pᵢⱼ₁.

Write S for the sum of the Q terms over distinct ordered i,j and both
halves, and C for the sum of pᵢⱼ₀ pᵢⱼ₁ over distinct ordered i,j.
The sum over all i,j is nonnegative by grouping each coordinate as
a square. The diagonal is ∑ (lᵢ(lᵢ-1)+rᵢ(rᵢ-1)) ≤ ∑ dᵢ²/2 ≤ LM/2.
Meanwhile the sum of the p terms is bounded by the sum of squared symbol
degrees, at most LM. Therefore -LM/2 ≤ S ≤ LM-2C, and C ≤ 3LM/4.

For symbols a,b let sₐᵦ be the number of lists containing a in their
first half and b in their second half. Then C = ∑ₐᵦ (sₐᵦ²-sₐᵦ).
With R = ∑ₐᵦ sₐᵦ = ∑ᵢ lᵢ rᵢ, Cauchy yields
R² ≤ (2n)² (C+R). Also
R ≥ (∑ᵢ dᵢ²-2n)/4 ≥ M²/(8n)-n/2 ≥ M²/(16n)
and R ≤ ∑ᵢ dᵢ²/4 ≤ LM/4, using M ≥ 3n.
Hence C+R ≤ LM ≤ 2M²/n and M² ≤ 2048 n³, giving the claimed constant.
-/

namespace GoldbachAverageReverseOrders

open scoped BigOperators

/-- In the common-precedence relation, splitting by the existence of a
predecessor partitions a relation of height at most two into antichains. -/
theorem no_common_chain_color {α : Type*} (r : α → α → Prop)
    (h : ∀ a b c, r a b → r b c → False) {a b : α} (hab : r a b) :
    ¬ ((∃ x, r x a) ↔ (∃ x, r x b)) := by
  intro he
  obtain ⟨x, hx⟩ := he.mpr ⟨a, hab⟩
  exact h x a b hx hab

/-- A concordant pair in the first halves excludes any common symbol in
the second halves, since all first-half symbols precede all second-half
symbols. -/
theorem same_half_no_common_other {α : Type*} (p q : α → α → Prop)
    (h : ∀ a b c, p a b → q a b → p b c → q b c → False)
    {a b c : α} (hp : p a b) (hq : q a b) (hc : p b c) :
    ¬ q b c :=
  fun hc' => h a b c hp hq hc hc'

/-- The lower bound on the sum of off-diagonal Gram entries, without
having to instantiate an inner product space. -/
theorem gram_lower {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) :
    -(∑ i : ι, ∑ x : κ, v i x ^ 2) ≤
      (∑ i : ι, ∑ j : ι, ∑ x : κ, v i x * v j x) -
        ∑ i : ι, ∑ x : κ, v i x ^ 2 := by
  have h : (∑ i : ι, ∑ j : ι, ∑ x : κ, v i x * v j x) =
      ∑ x : κ, (∑ i : ι, v i x) ^ 2 := by
    calc
      _ = ∑ i : ι, ∑ x : κ, ∑ j : ι, v i x * v j x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ x : κ, ∑ i : ι, ∑ j : ι, v i x * v j x := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [h]
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset κ))
    (fun x _ => sq_nonneg (∑ i : ι, v i x))]

/-- Signed-pair estimate for the two color classes. -/
theorem sign_bound (a b Q : ℝ)
    (h : Q ≤ 2 * a * b - a * (a - 1) - b * (b - 1)) :
    Q ≤ a + b := by
  nlinarith [sq_nonneg (a - b)]

/-- The two half contributions give a negative term controlled by the
product of the two intersections. -/
theorem half_pair_bound (p q u v : ℝ)
    (hu : u ≤ p) (hv : v ≤ q)
    (h : p ≠ 0 → q ≠ 0 → u ≤ p - p ^ 2 ∧ v ≤ q - q ^ 2) :
    u + v ≤ p + q - 2 * p * q := by
  by_cases hp : p = 0
  · subst p
    simpa using add_le_add hu hv
  by_cases hq : q = 0
  · subst q
    simpa using add_le_add hu hv
  obtain ⟨hu', hv'⟩ := h hp hq
  nlinarith [sq_nonneg (p - q)]

/-- Numerical endpoint for the all-pairs intersection product. -/
private theorem count_bound_total (M n L R : ℝ)
    (hn : 0 < n) (hM : 3 * n ≤ M)
    (hL : L * n ≤ 2 * M)
    (hR : M ^ 2 ≤ 16 * n * R)
    (hR0 : 0 ≤ R)
    (hy : R ^ 2 ≤ 4 * n ^ 2 * (L * M)) :
    M ^ 2 ≤ 2048 * n ^ 3 := by
  have hMpos : 0 < M := by linarith
  have hx : M ^ 4 ≤ (16 * n * R) ^ 2 := by
    have hh := mul_le_mul hR hR (by positivity : 0 ≤ M ^ 2)
      (by positivity : 0 ≤ 16 * n * R)
    nlinarith only [hh]
  have hz : M ^ 4 ≤ 2048 * n ^ 3 * M ^ 2 := by
    calc
      _ ≤ (16 * n * R) ^ 2 := hx
      _ = 256 * n ^ 2 * R ^ 2 := by ring
      _ ≤ 256 * n ^ 2 * (4 * n ^ 2 * (L * M)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = (1024 * n ^ 3 * M) * (L * n) := by ring
      _ ≤ (1024 * n ^ 3 * M) * (2 * M) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  have hm2 : 0 < M ^ 2 := by positivity
  apply le_of_mul_le_mul_right _ hm2
  simpa only [← pow_add] using hz

/-- The same endpoint expressed with the off-diagonal moment. -/
theorem count_bound (M n L R C : ℝ)
    (hn : 0 < n) (hM : 3 * n ≤ M)
    (hL : L * n ≤ 2 * M)
    (hR : M ^ 2 ≤ 16 * n * R)
    (hR0 : 0 ≤ R) (hRupper : 4 * R ≤ L * M)
    (hC : 4 * C ≤ 3 * L * M)
    (hcs : R ^ 2 ≤ 4 * n ^ 2 * (C + R)) :
    M ^ 2 ≤ 2048 * n ^ 3 := by
  have hsum : C + R ≤ L * M := by linarith
  exact count_bound_total M n L R hn hM hL hR hR0
    (hcs.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))

/-- Rearranging four sums expresses the intersection product as the
second moment of the counts of lists joining two symbols. -/
theorem half_product_moment {ι α : Type*} [Fintype ι] [Fintype α]
    (left right : ι → α → ℝ) :
    (∑ i : ι, ∑ j : ι,
      (∑ a : α, left i a * left j a) * (∑ b : α, right i b * right j b)) =
        ∑ a : α, ∑ b : α, (∑ i : ι, left i a * right i b) ^ 2 := by
  calc
    _ = ∑ i : ι, ∑ j : ι, ∑ a : α, ∑ b : α,
        (left i a * right i b) * (left j a * right j b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ i : ι, ∑ a : α, ∑ j : ι, ∑ b : α,
        (left i a * right i b) * (left j a * right j b) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ a : α, ∑ i : ι, ∑ j : ι, ∑ b : α,
        (left i a * right i b) * (left j a * right j b) := by
      exact Finset.sum_comm
    _ = ∑ a : α, ∑ b : α, (∑ i : ι, left i a * right i b) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∑ i : ι, ∑ b : α, ∑ j : ι,
            (left i a * right i b) * (left j a * right j b) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ b : α, ∑ i : ι, ∑ j : ι,
            (left i a * right i b) * (left j a * right j b) := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- Linear (first moment) version of the same double count. -/
theorem half_product_mass {ι α : Type*} [Fintype ι] [Fintype α]
    (left right : ι → α → ℝ) :
    (∑ i : ι, (∑ a : α, left i a) * (∑ b : α, right i b)) =
      ∑ a : α, ∑ b : α, ∑ i : ι, left i a * right i b := by
  calc
    _ = ∑ i : ι, ∑ a : α, ∑ b : α, left i a * right i b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.mul_sum ..
    _ = ∑ a : α, ∑ i : ι, ∑ b : α, left i a * right i b := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]





section Incidence

variable {α ι : Type*} [Fintype α] [DecidableEq α]

def membership (s : Finset α) (a : α) : ℝ := if a ∈ s then 1 else 0

theorem membership_nonneg (s : Finset α) (a : α) : 0 ≤ membership s a := by
  unfold membership
  split <;> norm_num

theorem sum_membership (s : Finset α) :
    (∑ a : α, membership s a) = (s.card : ℝ) := by
  classical
  simp [membership]

theorem membership_inter (s t : Finset α) (a : α) :
    membership s a * membership t a = membership (s ∩ t) a := by
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;>
    simp [membership, hs, ht]

def orderSign (r : α → ℕ) (a b : α) : ℝ :=
  if r a < r b then 1 else if r b < r a then -1 else 0

def halfSign (s : Finset α) (r : α → ℕ) (a b : α) : ℝ :=
  membership s a * membership s b * orderSign r a b

def signedIntersection (s t : Finset α) (r u : α → ℕ) : ℝ :=
  ∑ a : α, ∑ b : α, halfSign s r a b * halfSign t u a b

theorem halfSign_mul (s t : Finset α) (r u : α → ℕ) (a b : α) :
    halfSign s r a b * halfSign t u a b =
      membership (s ∩ t) a * membership (s ∩ t) b * (orderSign r a b * orderSign u a b) := by
  simp only [halfSign, ← membership_inter]
  ring

theorem orderSign_mul_le_one (r u : α → ℕ) (a b : α) :
    orderSign r a b * orderSign u a b ≤ 1 := by
  unfold orderSign
  split_ifs <;> norm_num

theorem orderSign_mul_eq_neg_one (r u : α → ℕ) (a b : α)
    (hr : r a ≠ r b) (hu : u a ≠ u b)
    (hab : ¬ (r a < r b ∧ u a < u b))
    (hba : ¬ (r b < r a ∧ u b < u a)) :
    orderSign r a b * orderSign u a b = -1 := by
  rcases lt_or_gt_of_ne hr with hr | hr <;> rcases lt_or_gt_of_ne hu with hu | hu
  · exact (hab ⟨hr, hu⟩).elim
  · simp [orderSign, hr, hu, not_lt_of_ge hu.le]
  · simp [orderSign, hr, hu, not_lt_of_ge hr.le]
  · exact (hba ⟨hr, hu⟩).elim

private theorem sum_separable (f g : α → ℝ) :
    (∑ a : α, ∑ b : α, f a * g b) = (∑ a : α, f a) * (∑ b : α, g b) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact (Finset.mul_sum ..).symm

/-- All diagonal half-pair terms are bounded by the square of the half size. -/
theorem signedIntersection_diagonal_le (s : Finset α) (r : α → ℕ) :
    signedIntersection s s r r ≤ (s.card : ℝ) ^ 2 := by
  unfold signedIntersection
  calc
    _ ≤ ∑ a : α, ∑ b : α, membership s a * membership s b := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      rw [halfSign_mul, Finset.inter_self]
      exact mul_le_of_le_one_right
        (mul_nonneg (membership_nonneg ..) (membership_nonneg ..)) (orderSign_mul_le_one ..)
    _ = _ := by rw [sum_separable, sum_membership, pow_two]

/-- If every concordant pair is excluded, the signed sum loses the full
square of the intersection size. -/
theorem signedIntersection_reversed (s t : Finset α) (r u : α → ℕ)
    (hr : Set.InjOn r (s : Set α)) (hu : Set.InjOn u (t : Set α))
    (h : ∀ a ∈ s ∩ t, ∀ b ∈ s ∩ t, ¬ (r a < r b ∧ u a < u b)) :
    signedIntersection s t r u =
      ((s ∩ t).card : ℝ) - ((s ∩ t).card : ℝ) ^ 2 := by
  classical
  let c := s ∩ t
  have hterm : ∀ a b : α, halfSign s r a b * halfSign t u a b =
      (if a = b then membership c a else 0) - membership c a * membership c b := by
    intro a b
    rw [halfSign_mul]
    change membership c a * membership c b * (orderSign r a b * orderSign u a b) = _
    by_cases he : a = b
    · subst b
      by_cases ha : a ∈ c <;> simp [orderSign, membership, ha]
    by_cases ha : a ∈ c
    · by_cases hb : b ∈ c
      · have har := (Finset.mem_inter.mp ha).1
        have hbr := (Finset.mem_inter.mp hb).1
        have hau := (Finset.mem_inter.mp ha).2
        have hbu := (Finset.mem_inter.mp hb).2
        rw [orderSign_mul_eq_neg_one r u a b (fun e => he (hr har hbr e))
          (fun e => he (hu hau hbu e)) (h a ha b hb) (h b hb a ha)]
        simp [membership, ha, hb, he]
      · simp [membership, hb, he]
    · simp [membership, ha, he]
  unfold signedIntersection
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [sum_separable, sum_membership, pow_two]
  simp [sum_membership, c]

/-- The no-common-triple hypothesis is sufficient for the weaker upper
bound by the size of the intersection. -/
theorem signedIntersection_le (s t : Finset α) (r u : α → ℕ)
    (hr : Set.InjOn r (s : Set α)) (hu : Set.InjOn u (t : Set α))
    (h : ∀ a ∈ s ∩ t, ∀ b ∈ s ∩ t, ∀ d ∈ s ∩ t,
      r a < r b → u a < u b → r b < r d → u b < u d → False) :
    signedIntersection s t r u ≤ ((s ∩ t).card : ℝ) := by
  classical
  let c := s ∩ t
  let P (a : α) := ∃ b ∈ c, r b < r a ∧ u b < u a
  let v (a : α) := membership c a * (if P a then (1 : ℝ) else -1)
  have hd : ∀ a ∈ c, ∀ b ∈ c, (P a ↔ P b) → ¬ (r a < r b ∧ u a < u b) := by
    intro a ha b hb hp hab
    obtain ⟨d, hd, hdr, hdu⟩ := hp.mpr ⟨a, ha, hab⟩
    exact h d hd a ha b hb hdr hdu hab.1 hab.2
  have hterm : ∀ a b : α, halfSign s r a b * halfSign t u a b ≤
      (if a = b then membership c a else 0) - v a * v b := by
    intro a b
    rw [halfSign_mul]
    change membership c a * membership c b * (orderSign r a b * orderSign u a b) ≤ _
    by_cases he : a = b
    · subst b
      by_cases ha : a ∈ c <;> by_cases hpa : P a <;>
        simp [orderSign, v, membership, ha, hpa]
    by_cases ha : a ∈ c
    · by_cases hb : b ∈ c
      · have har := (Finset.mem_inter.mp ha).1
        have hbr := (Finset.mem_inter.mp hb).1
        have hau := (Finset.mem_inter.mp ha).2
        have hbu := (Finset.mem_inter.mp hb).2
        by_cases hpa : P a <;> by_cases hpb : P b
        · rw [orderSign_mul_eq_neg_one r u a b (fun e => he (hr har hbr e))
            (fun e => he (hu hau hbu e)) (hd a ha b hb (iff_of_true hpa hpb))
            (hd b hb a ha (iff_of_true hpb hpa))]
          simp [v, membership, ha, hb, he, hpa, hpb]
        · simpa [v, membership, ha, hb, he, hpa, hpb] using orderSign_mul_le_one r u a b
        · simpa [v, membership, ha, hb, he, hpa, hpb] using orderSign_mul_le_one r u a b
        · rw [orderSign_mul_eq_neg_one r u a b (fun e => he (hr har hbr e))
            (fun e => he (hu hau hbu e)) (hd a ha b hb (iff_of_false hpa hpb))
            (hd b hb a ha (iff_of_false hpb hpa))]
          simp [v, membership, ha, hb, he, hpa, hpb]
      · simp [v, membership, hb, he]
    · simp [v, membership, ha, he]
  unfold signedIntersection
  calc
    _ ≤ ∑ a : α, ∑ b : α, ((if a = b then membership c a else 0) - v a * v b) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = (c.card : ℝ) - (∑ a : α, v a) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [sum_separable, pow_two]
      simp [sum_membership]
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

end Incidence



section Capped

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Two consecutive halves of a finite ordered row. -/
structure HalfRows (ι α : Type*) [DecidableEq α] where
  left : ι → Finset α
  right : ι → Finset α
  rank : ι → α → ℕ
  disjoint : ∀ i, Disjoint (left i) (right i)
  injective : ∀ i, Set.InjOn (rank i) ((left i ∪ right i : Finset α) : Set α)
  before : ∀ i, ∀ a ∈ left i, ∀ b ∈ right i, rank i a < rank i b

def HalfRows.row (A : HalfRows ι α) (i : ι) : Finset α := A.left i ∪ A.right i

def HalfRows.NoCommonTriple (A : HalfRows ι α) : Prop :=
  ∀ i j, i ≠ j →
    ∀ a ∈ A.row i ∩ A.row j, ∀ b ∈ A.row i ∩ A.row j, ∀ c ∈ A.row i ∩ A.row j,
      A.rank i a < A.rank i b → A.rank j a < A.rank j b →
      A.rank i b < A.rank i c → A.rank j b < A.rank j c → False

theorem HalfRows.card_row (A : HalfRows ι α) (i : ι) :
    (A.row i).card = (A.left i).card + (A.right i).card :=
  Finset.card_union_of_disjoint (A.disjoint i)

private theorem inter_half_sub (A : HalfRows ι α) (i j : ι)
    (F : ι → Finset α) (hF : ∀ k, F k ⊆ A.row k) :
    F i ∩ F j ⊆ A.row i ∩ A.row j := by
  intro a ha
  exact Finset.mem_inter.mpr ⟨hF i (Finset.mem_inter.mp ha).1,
    hF j (Finset.mem_inter.mp ha).2⟩

/-- The two half-pair correlations, with the diagonal considered
separately, dominate the half-intersection product. -/
theorem HalfRows.correlation_upper (A : HalfRows ι α) (h : A.NoCommonTriple) (i j : ι) :
    signedIntersection (A.left i) (A.left j) (A.rank i) (A.rank j) +
      signedIntersection (A.right i) (A.right j) (A.rank i) (A.rank j) ≤
      ((A.left i ∩ A.left j).card : ℝ) + ((A.right i ∩ A.right j).card : ℝ) -
      2 * ((A.left i ∩ A.left j).card : ℝ) * ((A.right i ∩ A.right j).card : ℝ) +
      if i = j then ((A.row i).card : ℝ) ^ 2 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [Finset.inter_self, A.card_row, Nat.cast_add, if_true, eq_self]
    nlinarith only [show (0 : ℝ) ≤ (A.left i).card + (A.right i).card by positivity,
      signedIntersection_diagonal_le (A.left i) (A.rank i),
      signedIntersection_diagonal_le (A.right i) (A.rank i)]
  · simp only [hij, if_false, add_zero]
    have hsL : ∀ k, A.left k ⊆ A.row k := fun k => Finset.subset_union_left
    have hsR : ∀ k, A.right k ⊆ A.row k := fun k => Finset.subset_union_right
    have hiL : ∀ k, Set.InjOn (A.rank k) (A.left k : Set α) :=
      fun k => (A.injective k).mono (hsL k)
    have hiR : ∀ k, Set.InjOn (A.rank k) (A.right k : Set α) :=
      fun k => (A.injective k).mono (hsR k)
    have htL := inter_half_sub A i j A.left hsL
    have htR := inter_half_sub A i j A.right hsR
    apply half_pair_bound
    · apply signedIntersection_le _ _ _ _ (hiL i) (hiL j)
      intro a ha b hb c hc
      exact h i j hij a (htL ha) b (htL hb) c (htL hc)
    · apply signedIntersection_le _ _ _ _ (hiR i) (hiR j)
      intro a ha b hb c hc
      exact h i j hij a (htR ha) b (htR hb) c (htR hc)
    · intro hp hq
      have hL : (A.left i ∩ A.left j).Nonempty := Finset.card_pos.mp <|
        Nat.pos_of_ne_zero (fun he => hp (by simp [he]))
      have hR : (A.right i ∩ A.right j).Nonempty := Finset.card_pos.mp <|
        Nat.pos_of_ne_zero (fun he => hq (by simp [he]))
      constructor
      · have eqL := signedIntersection_reversed _ _ _ _ (hiL i) (hiL j)
        rw [eqL]
        obtain ⟨c, hc⟩ := hR
        intro a ha b hb hab
        exact h i j hij a (htL ha) b (htL hb) c (htR hc) hab.1 hab.2
          (A.before i b (Finset.mem_inter.mp hb).1 c (Finset.mem_inter.mp hc).1)
          (A.before j b (Finset.mem_inter.mp hb).2 c (Finset.mem_inter.mp hc).2)
      · have eqR := signedIntersection_reversed _ _ _ _ (hiR i) (hiR j)
        rw [eqR]
        obtain ⟨a, ha⟩ := hL
        intro b hb c hc hbc
        exact h i j hij a (htL ha) b (htR hb) c (htR hc)
          (A.before i a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1)
          (A.before j a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2)
          hbc.1 hbc.2

private theorem membership_union_of_disjoint (s t : Finset α) (h : Disjoint s t) (a : α) :
    membership (s ∪ t) a = membership s a + membership t a := by
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t
  · exact (Finset.disjoint_left.mp h hs ht).elim
  all_goals simp [membership, hs, ht]

private theorem sum_card_inter (F : ι → Finset α) :
    (∑ i : ι, ∑ j : ι, ((F i ∩ F j).card : ℝ)) =
      ∑ a : α, (∑ i : ι, membership (F i) a) ^ 2 := by
  have hpoint (i j : ι) : ((F i ∩ F j).card : ℝ) =
      ∑ a : α, membership (F i) a * membership (F j) a := by
    simp_rw [membership_inter, sum_membership]
  simp_rw [hpoint]
  calc
    _ = ∑ i : ι, ∑ a : α, ∑ j : ι, membership (F i) a * membership (F j) a := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ a : α, ∑ i : ι, ∑ j : ι, membership (F i) a * membership (F j) a :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem signedIntersection_total_nonneg (F : ι → Finset α) (r : ι → α → ℕ) :
    0 ≤ ∑ i : ι, ∑ j : ι, signedIntersection (F i) (F j) (r i) (r j) := by
  have hg := gram_lower (fun i (p : α × α) => halfSign (F i) (r i) p.1 p.2)
  simp_rw [Fintype.sum_prod_type] at hg
  unfold signedIntersection
  linarith only [hg]



set_option maxHeartbeats 500000 in
/-- The list bound under degree caps. The number of rows and symbols are
allowed to grow to twice the original size during clipping. -/
theorem HalfRows.capped_bound (A : HalfRows ι α) (h : A.NoCommonTriple)
    (n L : ℝ) (hn : 0 < n)
    (hrows : (Fintype.card ι : ℝ) ≤ 2 * n)
    (hsymbols : (Fintype.card α : ℝ) ≤ 2 * n)
    (hM : 3 * n ≤ ∑ i : ι, ((A.row i).card : ℝ))
    (hL : L * n ≤ 2 * ∑ i : ι, ((A.row i).card : ℝ))
    (hrow : ∀ i, ((A.row i).card : ℝ) ≤ L)
    (hsymbol : ∀ a, (∑ i : ι, membership (A.row i) a) ≤ L)
    (hbal : ∀ i, (((A.left i).card : ℝ) - ((A.right i).card : ℝ)) ^ 2 ≤ 1) :
    (∑ i : ι, ((A.row i).card : ℝ)) ^ 2 ≤ 2048 * n ^ 3 := by
  classical
  let l (i : ι) : ℝ := (A.left i).card
  let r (i : ι) : ℝ := (A.right i).card
  let d (i : ι) : ℝ := (A.row i).card
  let M := ∑ i : ι, d i
  let R := ∑ i : ι, l i * r i
  let pl (i j : ι) : ℝ := (A.left i ∩ A.left j).card
  let pr (i j : ι) : ℝ := (A.right i ∩ A.right j).card
  let Q (i j : ι) := signedIntersection (A.left i) (A.left j) (A.rank i) (A.rank j) +
    signedIntersection (A.right i) (A.right j) (A.rank i) (A.rank j)
  let U := ∑ i : ι, ∑ j : ι, pl i j * pr i j
  have hd (i : ι) : d i = l i + r i := by simp [d, l, r, A.card_row]
  have hDi : 0 ≤ ∑ i : ι, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hD : ∑ i : ι, d i ^ 2 ≤ L * M := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hrow i) (by positivity)
  have hcoord (a : α) : (∑ i : ι, membership (A.row i) a) =
      (∑ i : ι, membership (A.left i) a) + (∑ i : ι, membership (A.right i) a) := by
    simp only [HalfRows.row, membership_union_of_disjoint _ _ (A.disjoint _), Finset.sum_add_distrib]
  have hP : (∑ i : ι, ∑ j : ι, pl i j) + (∑ i : ι, ∑ j : ι, pr i j) ≤ L * M := by
    simp only [pl, pr, sum_card_inter, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ a : α, (∑ i : ι, membership (A.row i) a) ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        rw [hcoord]
        nlinarith only [mul_nonneg
          (Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ => membership_nonneg (A.left i) a)
          (Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ => membership_nonneg (A.right i) a)]
      _ ≤ ∑ a : α, L * ∑ i : ι, membership (A.row i) a := by
        apply Finset.sum_le_sum
        intro a _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hsymbol a)
          (Finset.sum_nonneg fun i _ => membership_nonneg (A.row i) a)
      _ = L * M := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [sum_membership, M, d]
  have hQ0 : 0 ≤ ∑ i : ι, ∑ j : ι, Q i j := by
    simp only [Q, Finset.sum_add_distrib]
    exact add_nonneg (signedIntersection_total_nonneg A.left A.rank)
      (signedIntersection_total_nonneg A.right A.rank)
  have hQ : (∑ i : ι, ∑ j : ι, Q i j) ≤
      (∑ i : ι, ∑ j : ι, pl i j) + (∑ i : ι, ∑ j : ι, pr i j) - 2 * U +
        ∑ i : ι, d i ^ 2 := by
    calc
      _ ≤ ∑ i : ι, ∑ j : ι, (pl i j + pr i j - 2 * (pl i j * pr i j) +
            if i = j then d i ^ 2 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa only [Q, pl, pr, d, mul_assoc] using A.correlation_upper h i j
      _ = _ := by
        simp [U, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, eq_comm]
  have hU : U ≤ L * M := by linarith only [hQ0, hQ, hP, hD]
  have hU0 : 0 ≤ U := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => by positivity
  have hR1 : (∑ i : ι, d i ^ 2) ≤ 4 * R + (Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ i : ι, (4 * (l i * r i) + 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hd]
        nlinarith only [hbal i]
      _ = _ := by simp [R, Finset.sum_add_distrib, Finset.mul_sum]
  have hM2 : M ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, d i ^ 2 := by
    simpa [M] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := d))
  have hR2 : M ^ 2 ≤ 16 * n * R := by
    have ha : M ^ 2 ≤ (2 * n) * (4 * R + 2 * n) :=
      hM2.trans (mul_le_mul hrows (by linarith only [hR1, hrows]) hDi (by positivity))
    have hb : (3 * n) ^ 2 ≤ M ^ 2 := by
      have hh := mul_le_mul hM hM (show 0 ≤ 3 * n by positivity)
        (show 0 ≤ M by linarith only [hn, hM])
      nlinarith only [hh]
    nlinarith only [ha, hb]
  let pairCount (p : α × α) : ℝ :=
    ∑ i : ι, membership (A.left i) p.1 * membership (A.right i) p.2
  have hpL (i j : ι) : pl i j = ∑ a : α, membership (A.left i) a * membership (A.left j) a := by
    simp_rw [membership_inter, sum_membership]
    rfl
  have hpR (i j : ι) : pr i j = ∑ a : α, membership (A.right i) a * membership (A.right j) a := by
    simp_rw [membership_inter, sum_membership]
    rfl
  have hmass : (∑ p : α × α, pairCount p) = R := by
    rw [Fintype.sum_prod_type]
    simpa only [pairCount, R, l, r, sum_membership] using
      (half_product_mass (fun i a => membership (A.left i) a)
        (fun i a => membership (A.right i) a)).symm
  have hmom : (∑ p : α × α, pairCount p ^ 2) = U := by
    rw [Fintype.sum_prod_type]
    simpa only [pairCount, U, hpL, hpR] using
      (half_product_moment (fun i a => membership (A.left i) a)
        (fun i a => membership (A.right i) a)).symm
  have hcs0 : R ^ 2 ≤ (Fintype.card (α × α) : ℝ) * U := by
    simpa only [Finset.mem_univ, Finset.card_univ, hmass, hmom] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (α × α))) (f := pairCount))
  have hcard : (Fintype.card (α × α) : ℝ) ≤ 4 * n ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul]
    nlinarith only [mul_le_mul hsymbols hsymbols (by positivity)
      (show 0 ≤ 2 * n by positivity)]
  have hcs : R ^ 2 ≤ 4 * n ^ 2 * (L * M) :=
    hcs0.trans (mul_le_mul hcard hU hU0 (by positivity))
  exact count_bound_total M n L R hn hM hL hR2 hR0 hcs

end Capped



section Buckets

variable {α ι : Type*} [DecidableEq α]

/-- The position among the retained symbols of a row. -/
def position {β : Type*} [LinearOrder β] (s : Finset α) (r : α → β) (a : α) : ℕ :=
  (s.filter fun b => r b < r a).card

theorem position_le {β : Type*} [LinearOrder β] (s : Finset α) (r : α → β) (a : α) :
    position s r a ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem position_lt {β : Type*} [LinearOrder β] {s : Finset α} (r : α → β) {a : α} (ha : a ∈ s) :
    position s r a < s.card := by
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
    ⟨a, ha, by simp⟩

theorem position_lt_of_lt {β : Type*} [LinearOrder β] {s : Finset α} {r : α → β} {a b : α}
    (ha : a ∈ s) (h : r a < r b) :
    position s r a < position s r b := by
  apply Finset.card_lt_card
  have hsub : s.filter (fun c => r c < r a) ⊆ s.filter (fun c => r c < r b) := by
    intro c hc
    have hm := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.trans h⟩
  exact (Finset.ssubset_iff_of_subset hsub).2 ⟨a, by simp [ha, h], by simp⟩

theorem position_injOn {β : Type*} [LinearOrder β] (s : Finset α) (r : α → β) (h : Set.InjOn r (s : Set α)) :
    Set.InjOn (position s r) (s : Set α) := by
  intro a ha b hb he
  rcases lt_trichotomy (r a) (r b) with hl | he' | hl
  · exact (ne_of_lt (position_lt_of_lt ha hl) he).elim
  · exact h ha hb he'
  · exact (ne_of_gt (position_lt_of_lt hb hl) he).elim

def bucketIndex (s : Finset α) (r : α → ℕ) (B : ℕ) (a : α) :
    Fin (s.card / B + 1) :=
  ⟨position s r a / B, Nat.lt_succ_of_le (Nat.div_le_div_right (position_le s r a))⟩

def bucket (s : Finset α) (r : α → ℕ) (B : ℕ) (k : Fin (s.card / B + 1)) : Finset α :=
  s.filter fun a => bucketIndex s r B a = k

theorem mem_bucket {s : Finset α} {r : α → ℕ} {B : ℕ} {k : Fin (s.card / B + 1)}
    {a : α} :
    a ∈ bucket s r B k ↔ a ∈ s ∧ bucketIndex s r B a = k :=
  Finset.mem_filter

theorem card_bucket_le (s : Finset α) (r : α → ℕ) (B : ℕ) (hB : 0 < B)
    (hr : Set.InjOn r (s : Set α)) (k : Fin (s.card / B + 1)) :
    (bucket s r B k).card ≤ B := by
  refine (le_trans ?_ (Finset.card_range B).le)
  apply Finset.card_le_card_of_injOn (fun a => position s r a % B)
  · intro a _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hB)
  · intro a ha b hb he
    have ha' := mem_bucket.mp ha
    have hb' := mem_bucket.mp hb
    have hdiv : position s r a / B = position s r b / B :=
      congrArg Fin.val (ha'.2.trans hb'.2.symm)
    apply position_injOn s r hr ha'.1 hb'.1
    calc
      _ = position s r a % B + B * (position s r a / B) := (Nat.mod_add_div ..).symm
      _ = position s r b % B + B * (position s r b / B) := by
        rw [hdiv]
        exact congrArg (fun x => x + B * (position s r b / B)) he
      _ = _ := Nat.mod_add_div ..

theorem sum_card_bucket (s : Finset α) (r : α → ℕ) (B : ℕ) :
    (∑ k : Fin (s.card / B + 1), (bucket s r B k).card) = s.card := by
  simpa [bucket] using (Finset.sum_fiberwise_of_maps_to
    (s := s) (t := Finset.univ) (g := bucketIndex s r B)
    (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ)))

abbrev BucketIndex (F : ι → Finset α) (B : ℕ) :=
  Σ i : ι, Fin ((F i).card / B + 1)

theorem card_bucketIndex_mul [Fintype ι] (F : ι → Finset α) (B : ℕ) :
    Fintype.card (BucketIndex F B) * B ≤ (∑ i : ι, (F i).card) + Fintype.card ι * B := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_mul, Nat.add_mul, Nat.one_mul]
  calc
    _ ≤ ∑ i : ι, ((F i).card + B) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        (∑ _ : ι, B) = ∑ _ : ι, (1 : ℕ) * B := by simp
        _ = _ := by rw [← Finset.sum_mul]; simp

end Buckets



section OrderedRows

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- A finite row with distinct symbols and an injective numerical ranking
on those symbols. -/
structure OrderedRows (ι α : Type*) where
  row : ι → Finset α
  rank : ι → α → ℕ
  injective : ∀ i, Set.InjOn (rank i) (row i : Set α)

def OrderedRows.NoCommonTriple (A : OrderedRows ι α) : Prop :=
  ∀ i j, i ≠ j →
    ∀ a ∈ A.row i ∩ A.row j, ∀ b ∈ A.row i ∩ A.row j, ∀ c ∈ A.row i ∩ A.row j,
      A.rank i a < A.rank i b → A.rank j a < A.rank j b →
      A.rank i b < A.rank i c → A.rank j b < A.rank j c → False

def OrderedRows.mass (A : OrderedRows ι α) : ℕ := ∑ i : ι, (A.row i).card

def OrderedRows.rowSplit (A : OrderedRows ι α) (B : ℕ) :
    OrderedRows (BucketIndex A.row B) α where
  row k := bucket (A.row k.1) (A.rank k.1) B k.2
  rank k := A.rank k.1
  injective k := (A.injective k.1).mono (Finset.filter_subset _ _)

theorem OrderedRows.mass_rowSplit (A : OrderedRows ι α) (B : ℕ) :
    (A.rowSplit B).mass = A.mass := by
  unfold mass
  simp only [Fintype.sum_sigma, rowSplit, sum_card_bucket]

theorem OrderedRows.noTriple_rowSplit (A : OrderedRows ι α) (B : ℕ)
    (h : A.NoCommonTriple) :
    (A.rowSplit B).NoCommonTriple := by
  intro i j hij a ha b hb c hc
  have hbase : i.1 ≠ j.1 := by
    intro he
    obtain ⟨i, k⟩ := i
    obtain ⟨j, l⟩ := j
    change i = j at he
    subst j
    have heq : bucketIndex (A.row i) (A.rank i) B a = k :=
      (mem_bucket.mp (Finset.mem_inter.mp ha).1).2
    have heq' : bucketIndex (A.row i) (A.rank i) B a = l :=
      (mem_bucket.mp (Finset.mem_inter.mp ha).2).2
    exact hij (congrArg (fun k => Sigma.mk i k) (heq.symm.trans heq'))
  have hold {a : α} (hm : a ∈ (A.rowSplit B).row i ∩ (A.rowSplit B).row j) :
      a ∈ A.row i.1 ∩ A.row j.1 :=
    Finset.mem_inter.mpr ⟨(mem_bucket.mp (Finset.mem_inter.mp hm).1).1,
      (mem_bucket.mp (Finset.mem_inter.mp hm).2).1⟩
  exact h i.1 j.1 hbase a (hold ha) b (hold hb) c (hold hc)

def OrderedRows.col (A : OrderedRows ι α) (a : α) : Finset ι :=
  Finset.univ.filter (fun i => a ∈ A.row i)

theorem OrderedRows.mem_col (A : OrderedRows ι α) (a : α) (i : ι) :
    i ∈ A.col a ↔ a ∈ A.row i := by simp [col]

theorem OrderedRows.card_col_eq_sum (A : OrderedRows ι α) (a : α) :
    ((A.col a).card : ℝ) = ∑ i : ι, membership (A.row i) a := by
  rw [← sum_membership]
  simp only [membership, mem_col]

theorem OrderedRows.sum_card_col (A : OrderedRows ι α) :
    (∑ a : α, (A.col a).card) = A.mass := by
  have hr : (∑ a : α, ((A.col a).card : ℝ)) = (A.mass : ℝ) := by
    simp_rw [A.card_col_eq_sum]
    rw [Finset.sum_comm]
    simp [sum_membership, mass]
  exact_mod_cast hr

noncomputable def OrderedRows.colRank (i : ι) : ℕ := ((Fintype.equivFin ι) i).val

theorem OrderedRows.colRank_injective : Function.Injective (OrderedRows.colRank : ι → ℕ) := by
  intro i j h
  exact (Fintype.equivFin ι).injective (Fin.ext h)

noncomputable def OrderedRows.colCopy (A : OrderedRows ι α) (B : ℕ)
    (i : ι) (a : α) : BucketIndex A.col B :=
  ⟨a, bucketIndex (A.col a) colRank B i⟩

theorem OrderedRows.colCopy_injective (A : OrderedRows ι α) (B : ℕ) (i : ι) :
    Function.Injective (A.colCopy B i) := fun _ _ h => congrArg Sigma.fst h

noncomputable def OrderedRows.colSplit (A : OrderedRows ι α) (B : ℕ) :
    OrderedRows ι (BucketIndex A.col B) where
  row i := (A.row i).image (A.colCopy B i)
  rank i a := A.rank i a.1
  injective i := by
    intro a ha b hb hr
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (A.colCopy B i) (A.injective i ha' hb' hr)

theorem OrderedRows.mem_colSplit (A : OrderedRows ι α) (B : ℕ)
    (i : ι) (a : BucketIndex A.col B) :
    a ∈ (A.colSplit B).row i ↔ a.1 ∈ A.row i ∧ bucketIndex (A.col a.1) colRank B i = a.2 := by
  change a ∈ (A.row i).image (A.colCopy B i) ↔ _
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hb, rfl⟩
  · obtain ⟨a, k⟩ := a
    rintro ⟨ha, hk⟩
    exact Finset.mem_image.mpr ⟨a, ha, by simp only [colCopy, hk]⟩

theorem OrderedRows.card_colSplit_row (A : OrderedRows ι α) (B : ℕ) (i : ι) :
    ((A.colSplit B).row i).card = (A.row i).card :=
  Finset.card_image_of_injective _ (A.colCopy_injective B i)

theorem OrderedRows.mass_colSplit (A : OrderedRows ι α) (B : ℕ) :
    (A.colSplit B).mass = A.mass := by
  simp [mass, card_colSplit_row]

theorem OrderedRows.col_colSplit (A : OrderedRows ι α) (B : ℕ)
    (a : BucketIndex A.col B) :
    (A.colSplit B).col a = bucket (A.col a.1) colRank B a.2 := by
  ext i
  rw [mem_col, mem_colSplit, mem_bucket, mem_col]

theorem OrderedRows.noTriple_colSplit (A : OrderedRows ι α) (B : ℕ)
    (h : A.NoCommonTriple) : (A.colSplit B).NoCommonTriple := by
  intro i j hij a ha b hb c hc
  have hold {a : BucketIndex A.col B}
      (hm : a ∈ (A.colSplit B).row i ∩ (A.colSplit B).row j) :
      a.1 ∈ A.row i ∩ A.row j :=
    Finset.mem_inter.mpr ⟨((A.mem_colSplit B i a).mp (Finset.mem_inter.mp hm).1).1,
      ((A.mem_colSplit B j a).mp (Finset.mem_inter.mp hm).2).1⟩
  exact h i j hij a.1 (hold ha) b.1 (hold hb) c.1 (hold hc)



def OrderedRows.early (A : OrderedRows ι α) (i : ι) (a : α) : Prop :=
  position (A.row i) (A.rank i) a < (A.row i).card / 2

instance OrderedRows.earlyDecidable (A : OrderedRows ι α) (i : ι) (a : α) :
    Decidable (A.early i a) := by
  unfold OrderedRows.early
  infer_instance

def OrderedRows.halves (A : OrderedRows ι α) : HalfRows ι α where
  left i := (A.row i).filter (A.early i)
  right i := (A.row i).filter (fun a => ¬ A.early i a)
  rank := A.rank
  disjoint i := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  injective i := by
    intro a ha b hb he
    apply A.injective i _ _ he
    · exact (Finset.mem_union.mp ha).elim
        (fun hx => (Finset.mem_filter.mp hx).1) (fun hx => (Finset.mem_filter.mp hx).1)
    · exact (Finset.mem_union.mp hb).elim
        (fun hx => (Finset.mem_filter.mp hx).1) (fun hx => (Finset.mem_filter.mp hx).1)
  before i a ha b hb := by
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hpos : position (A.row i) (A.rank i) a < position (A.row i) (A.rank i) b :=
      lt_of_lt_of_le ha'.2 (Nat.le_of_not_gt hb'.2)
    rcases lt_trichotomy (A.rank i a) (A.rank i b) with h | h | h
    · exact h
    · exact (ne_of_lt hpos (by simp [position, h])).elim
    · exact (lt_asymm hpos (position_lt_of_lt hb'.1 h)).elim

theorem OrderedRows.halves_row (A : OrderedRows ι α) (i : ι) :
    A.halves.row i = A.row i := by
  ext a
  simp only [HalfRows.row, halves, Finset.mem_union, Finset.mem_filter]
  tauto

theorem OrderedRows.halves_noTriple (A : OrderedRows ι α) (h : A.NoCommonTriple) :
    A.halves.NoCommonTriple := by
  intro i j hij a ha b hb c hc
  simp only [A.halves_row] at ha hb hc
  exact h i j hij a ha b hb c hc

theorem OrderedRows.halves_left_bound (A : OrderedRows ι α) (i : ι) :
    (A.halves.left i).card ≤ (A.row i).card / 2 := by
  rw [← Finset.card_range ((A.row i).card / 2)]
  apply Finset.card_le_card_of_injOn (position (A.row i) (A.rank i))
  · intro a ha
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  · exact (position_injOn _ _ (A.injective i)).mono (Finset.filter_subset _ _)

theorem OrderedRows.halves_right_bound (A : OrderedRows ι α) (i : ι) :
    (A.halves.right i).card ≤ (A.row i).card - (A.row i).card / 2 := by
  rw [← Finset.card_range ((A.row i).card - (A.row i).card / 2)]
  apply Finset.card_le_card_of_injOn (fun a =>
    position (A.row i) (A.rank i) a - (A.row i).card / 2)
  · intro a ha
    have h := Finset.mem_filter.mp ha
    have ht := position_lt (A.rank i) h.1
    have hs : (A.row i).card / 2 ≤ position (A.row i) (A.rank i) a := Nat.le_of_not_gt h.2
    apply Finset.mem_range.mpr
    change position (A.row i) (A.rank i) a - (A.row i).card / 2 <
      (A.row i).card - (A.row i).card / 2
    omega
  · intro a ha b hb he
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hx : (A.row i).card / 2 ≤ position (A.row i) (A.rank i) a := Nat.le_of_not_gt ha'.2
    have hy : (A.row i).card / 2 ≤ position (A.row i) (A.rank i) b := Nat.le_of_not_gt hb'.2
    change position (A.row i) (A.rank i) a - (A.row i).card / 2 =
      position (A.row i) (A.rank i) b - (A.row i).card / 2 at he
    exact position_injOn _ _ (A.injective i) ha'.1 hb'.1 (by omega)

theorem OrderedRows.halves_balanced (A : OrderedRows ι α) (i : ι) :
    (((A.halves.left i).card : ℝ) - ((A.halves.right i).card : ℝ)) ^ 2 ≤ 1 := by
  have hd := A.halves.card_row i
  rw [A.halves_row] at hd
  have hleft := A.halves_left_bound i
  have hright := A.halves_right_bound i
  have h₀ : (A.halves.left i).card ≤ (A.halves.right i).card := by omega
  have h₁ : (A.halves.right i).card ≤ (A.halves.left i).card + 1 := by omega
  have h₀' : ((A.halves.left i).card : ℝ) ≤ ((A.halves.right i).card : ℝ) := by exact_mod_cast h₀
  have h₁' : ((A.halves.right i).card : ℝ) ≤ ((A.halves.left i).card : ℝ) + 1 := by exact_mod_cast h₁
  nlinarith only [h₀', h₁', mul_nonneg (sub_nonneg.mpr h₀') (sub_nonneg.mpr h₁')]


/-- A family of at most n ordered lists on at most n symbols with no
common ordered triple has total length at most sqrt(2048) * n^(3/2).
The squared form avoids real square roots in the proof and applications. -/
theorem OrderedRows.mass_sq_le (A : OrderedRows ι α) (h : A.NoCommonTriple)
    (n : ℕ) (hn : 0 < n) (hi : Fintype.card ι ≤ n) (ha : Fintype.card α ≤ n) :
    (A.mass : ℝ) ^ 2 ≤ 2048 * (n : ℝ) ^ 3 := by
  classical
  let M := A.mass
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hM : 3 * n ≤ M
  · let B := M / n + 1
    have hB : 0 < B := Nat.succ_pos _
    have hMB : M ≤ n * B := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hn |>.mp (Nat.lt_succ_self _)).le
    have hBM : B * n ≤ 2 * M := by
      have hdiv := Nat.div_mul_le_self M n
      dsimp only [B]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    let B₁ := A.rowSplit B
    let B₂ := B₁.colSplit B
    have hm₁ : B₁.mass = M := A.mass_rowSplit B
    have hm₂ : B₂.mass = M := (B₁.mass_colSplit B).trans hm₁
    have hn₁ : Fintype.card (BucketIndex A.row B) ≤ 2 * n := by
      apply Nat.le_of_mul_le_mul_right _ hB
      calc
        _ ≤ M + Fintype.card ι * B := card_bucketIndex_mul _ _
        _ ≤ n * B + n * B := Nat.add_le_add hMB (Nat.mul_le_mul_right _ hi)
        _ = _ := by ring
    have hn₂ : Fintype.card (BucketIndex B₁.col B) ≤ 2 * n := by
      apply Nat.le_of_mul_le_mul_right _ hB
      calc
        _ ≤ (∑ a : α, (B₁.col a).card) + Fintype.card α * B :=
          card_bucketIndex_mul _ _
        _ = M + Fintype.card α * B := by rw [B₁.sum_card_col, hm₁]
        _ ≤ n * B + n * B := Nat.add_le_add hMB (Nat.mul_le_mul_right _ ha)
        _ = _ := by ring
    have hor : B₂.NoCommonTriple :=
      B₁.noTriple_colSplit B (A.noTriple_rowSplit B h)
    have hRow (i : BucketIndex A.row B) : (B₂.row i).card ≤ B := by
      change ((B₁.colSplit B).row i).card ≤ B
      rw [B₁.card_colSplit_row]
      exact card_bucket_le _ _ B hB (A.injective i.1) i.2
    have hCol (a : BucketIndex B₁.col B) : (B₂.col a).card ≤ B := by
      change ((B₁.colSplit B).col a).card ≤ B
      rw [B₁.col_colSplit]
      exact card_bucket_le _ _ B hB OrderedRows.colRank_injective.injOn a.2
    have hmass : (∑ i : BucketIndex A.row B, ((B₂.halves.row i).card : ℝ)) = (M : ℝ) := by
      simp_rw [B₂.halves_row]
      exact_mod_cast hm₂
    have hout := B₂.halves.capped_bound (B₂.halves_noTriple hor) (n : ℝ) (B : ℝ) hn'
      (by exact_mod_cast hn₁) (by exact_mod_cast hn₂)
      (by rw [hmass]; exact_mod_cast hM)
      (by rw [hmass]; exact_mod_cast hBM)
      (fun i => by rw [B₂.halves_row]; exact_mod_cast hRow i)
      (fun a => by simp_rw [B₂.halves_row]; rw [← B₂.card_col_eq_sum]; exact_mod_cast hCol a)
      B₂.halves_balanced
    simpa only [hmass] using hout
  · have hle : (M : ℝ) ≤ 3 * (n : ℝ) := by
      exact_mod_cast (le_of_lt (lt_of_not_ge hM))
    have h₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
    have hM₀ : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hh := mul_le_mul hle hle hM₀ (show (0 : ℝ) ≤ 3 * n by positivity)
    change (M : ℝ) ^ 2 ≤ _
    nlinarith only [hh, mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr h₁), sq_nonneg (n : ℝ)]

/-- A convenient formulation with no lower bound on the chosen size
parameter besides the two cardinality bounds. -/
theorem ordered_list_bound (A : OrderedRows ι α) (h : A.NoCommonTriple)
    (n : ℕ) (hi : Fintype.card ι ≤ n) (ha : Fintype.card α ≤ n) :
    (A.mass : ℝ) ^ 2 ≤ 2048 * (n : ℝ) ^ 3 := by
  by_cases hn : 0 < n
  · exact A.mass_sq_le h n hn hi ha
  · have hn0 : n = 0 := by omega
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp [OrderedRows.mass, hn0]


end OrderedRows



section Keys

variable {α ι β : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  [LinearOrder β]

theorem key_lt_of_position_lt (s : Finset α) (key : α → β) {a b : α}
    (h : position s key a < position s key b) : key a < key b := by
  apply lt_of_not_ge
  intro hk
  have hsub : s.filter (fun c => key c < key b) ⊆ s.filter (fun c => key c < key a) := by
    intro c hc
    have hm := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.trans_le hk⟩
  exact (not_lt_of_ge (Finset.card_le_card hsub)) h

/-- The ordered list estimate for arbitrary linearly ordered keys.
In particular, real midpoint coordinates can serve directly as keys. -/
theorem ordered_key_bound (F : ι → Finset α) (key : ι → α → β)
    (hinj : ∀ i, Set.InjOn (key i) (F i : Set α))
    (h : ∀ i j, i ≠ j →
      ∀ a ∈ F i ∩ F j, ∀ b ∈ F i ∩ F j, ∀ c ∈ F i ∩ F j,
        key i a < key i b → key j a < key j b → key i b < key i c → key j b < key j c → False)
    (n : ℕ) (hi : Fintype.card ι ≤ n) (ha : Fintype.card α ≤ n) :
    (∑ i : ι, ((F i).card : ℝ)) ^ 2 ≤ 2048 * (n : ℝ) ^ 3 := by
  let A : OrderedRows ι α :=
    ⟨F, fun i => position (F i) (key i), fun i => position_injOn (F i) (key i) (hinj i)⟩
  have ht : A.NoCommonTriple := by
    intro i j hij a ha b hb c hc habi habj hbci hbcj
    exact h i j hij a ha b hb c hc
      (key_lt_of_position_lt (F i) (key i) habi)
      (key_lt_of_position_lt (F j) (key j) habj)
      (key_lt_of_position_lt (F i) (key i) hbci)
      (key_lt_of_position_lt (F j) (key j) hbcj)
  simpa [OrderedRows.mass, A] using ordered_list_bound A ht n hi ha

end Keys


end GoldbachAverageReverseOrders
#print axioms GoldbachAverageReverseOrders.ordered_key_bound
