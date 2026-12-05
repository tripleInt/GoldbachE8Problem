import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

namespace GoldbachAverageRangeNet

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def hits (ranges : Finset (Finset α)) (p : α) : ℕ :=
  (ranges.filter fun R => p ∈ R).card

def missed (ranges : Finset (Finset α)) (sample : Finset α) : Finset (Finset α) :=
  ranges.filter fun R => Disjoint sample R

theorem sum_hits (points : Finset α) (ranges : Finset (Finset α))
    (hsub : ∀ R ∈ ranges, R ⊆ points) :
    ∑ p ∈ points, hits ranges p = ∑ R ∈ ranges, R.card := by
  calc
    _ = ∑ p ∈ points, ∑ R ∈ ranges, if p ∈ R then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp [hits]
    _ = ∑ R ∈ ranges, ∑ p ∈ points, if p ∈ R then 1 else 0 := Finset.sum_comm
    _ = ∑ R ∈ ranges, R.card := by
      apply Finset.sum_congr rfl
      intro R hR
      rw [← Finset.sum_filter]
      have h : points.filter (· ∈ R) = R := by
        ext p
        exact ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp =>
          Finset.mem_filter.mpr ⟨hsub R hR hp, hp⟩⟩
      simp [h]

theorem exists_greedy_point {points : Finset α} (hp : points.Nonempty)
    {ranges : Finset (Finset α)} {r : ℕ}
    (hsub : ∀ R ∈ ranges, R ⊆ points)
    (hlarge : ∀ R ∈ ranges, points.card ≤ r * R.card) :
    ∃ p ∈ points, ranges.card ≤ r * hits ranges p := by
  by_contra! H
  obtain ⟨p, hpmem⟩ := hp
  have hlt :=
    Finset.sum_lt_sum (s := points)
      (f := fun p => r * hits ranges p) (g := fun _ => ranges.card)
      (fun p hp => (H p hp).le) ⟨p, hpmem, H p hpmem⟩
  have hle := Finset.sum_le_sum (s := ranges) (f := fun _ => points.card)
    (g := fun R => r * R.card) hlarge
  rw [← Finset.mul_sum, sum_hits points ranges hsub, Finset.sum_const, nsmul_eq_mul] at hlt
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hle
  exact (not_lt_of_ge (by simpa [Nat.mul_comm ranges.card points.card] using hle)) hlt

theorem missed_insert (ranges : Finset (Finset α)) (sample : Finset α) (p : α) :
    missed ranges (insert p sample) = (missed ranges sample).filter (fun R => p ∉ R) := by
  ext R
  simp only [missed, Finset.mem_filter]
  constructor
  · rintro ⟨hR, hd⟩
    refine ⟨⟨hR, Finset.disjoint_left.mpr (fun a ha =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem ha))⟩, ?_⟩
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
  · rintro ⟨⟨hR, hd⟩, hp⟩
    refine ⟨hR, Finset.disjoint_left.mpr ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hp
    · exact Finset.disjoint_left.mp hd ha

theorem missed_empty (ranges : Finset (Finset α)) : missed ranges ∅ = ranges := by
  simp [missed]

theorem missed_union (ranges : Finset (Finset α)) (s t : Finset α) :
    missed ranges (s ∪ t) = missed (missed ranges s) t := by
  ext R
  simp [missed, Finset.disjoint_left, and_assoc]

private theorem greedy_prefix {points : Finset α} (hp : points.Nonempty)
    (ranges : Finset (Finset α)) (r : ℕ)
    (hsub : ∀ R ∈ ranges, R ⊆ points)
    (hlarge : ∀ R ∈ ranges, points.card ≤ r * R.card) (j : ℕ) :
    ∃ sample ⊆ points, sample.card ≤ j ∧
      (2 * (missed ranges sample).card ≤ ranges.card ∨
        2 * r * (missed ranges sample).card + j * ranges.card ≤ 2 * r * ranges.card) := by
  induction j with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, Or.inr (by simp [missed_empty])⟩
  | succ j ih =>
    obtain ⟨sample, hsample, hbudget, hpotential⟩ := ih
    rcases hpotential with hhalf | hpotential
    · exact ⟨sample, hsample, hbudget.trans (Nat.le_succ _), Or.inl hhalf⟩
    let old := missed ranges sample
    by_cases hhalf : 2 * old.card ≤ ranges.card
    · exact ⟨sample, hsample, hbudget.trans (Nat.le_succ _), Or.inl hhalf⟩
    obtain ⟨p, hp', hgreedy⟩ :=
      exists_greedy_point hp (ranges := old) (r := r)
        (fun R hR => hsub R (Finset.mem_filter.mp hR).1)
        (fun R hR => hlarge R (Finset.mem_filter.mp hR).1)
    let fresh := missed ranges (insert p sample)
    have hcard : fresh.card + hits old p = old.card := by
      dsimp [fresh]
      rw [missed_insert]
      exact (Nat.add_comm _ _).trans
        (Finset.card_filter_add_card_filter_not (s := old) (p := fun R => p ∈ R))
    have hcost : ranges.card ≤ 2 * r * hits old p := by
      exact (le_of_not_ge hhalf).trans (by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hgreedy)
    refine ⟨insert p sample, Finset.insert_subset_iff.mpr ⟨hp', hsample⟩,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hbudget), Or.inr ?_⟩
    change 2 * r * fresh.card + (j + 1) * ranges.card ≤ 2 * r * ranges.card
    change 2 * r * old.card + j * ranges.card ≤ 2 * r * ranges.card at hpotential
    calc
      _ = 2 * r * fresh.card + j * ranges.card + ranges.card := by ring
      _ ≤ 2 * r * fresh.card + j * ranges.card + 2 * r * hits old p :=
        Nat.add_le_add_left hcost _
      _ = 2 * r * (fresh.card + hits old p) + j * ranges.card := by ring
      _ ≤ _ := hcard ▸ hpotential

theorem exists_half_net {points : Finset α} (hp : points.Nonempty)
    (ranges : Finset (Finset α)) {r : ℕ} (hr : 0 < r)
    (hsub : ∀ R ∈ ranges, R ⊆ points)
    (hlarge : ∀ R ∈ ranges, points.card ≤ r * R.card) :
    ∃ sample ⊆ points, sample.card ≤ r ∧ 2 * (missed ranges sample).card ≤ ranges.card := by
  obtain ⟨sample, hsample, hbudget, hhalf | hpotential⟩ :=
    greedy_prefix hp ranges r hsub hlarge r
  · exact ⟨sample, hsample, hbudget, hhalf⟩
  refine ⟨sample, hsample, hbudget, (Nat.le_of_mul_le_mul_left ?_ hr)⟩
  have hpot : r * (2 * (missed ranges sample).card) + r * ranges.card ≤
      r * ranges.card + r * ranges.card := by
    convert hpotential using 1 <;> ring
  omega

/-- A deterministic finite range net. If every range contains at least the
    1/r fraction of the universe and there are fewer than 2^k ranges, at most
    r*k sampled points hit every range. -/
theorem exists_net {points : Finset α} (hp : points.Nonempty)
    (ranges : Finset (Finset α)) {r k : ℕ} (hr : 0 < r)
    (hsub : ∀ R ∈ ranges, R ⊆ points)
    (hlarge : ∀ R ∈ ranges, points.card ≤ r * R.card)
    (hk : ranges.card < 2 ^ k) :
    ∃ sample ⊆ points, sample.card ≤ r * k ∧ ∀ R ∈ ranges, ¬ Disjoint sample R := by
  have estimate (l : ℕ) : ∃ sample ⊆ points, sample.card ≤ r * l ∧
      2 ^ l * (missed ranges sample).card ≤ ranges.card := by
    induction l with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp [missed_empty]⟩
    | succ l ih =>
      obtain ⟨s, hs, hsbound, hsc⟩ := ih
      obtain ⟨t, ht, htbound, htc⟩ := exists_half_net hp (missed ranges s) hr
        (fun R hR => hsub R (Finset.mem_filter.mp hR).1)
        (fun R hR => hlarge R (Finset.mem_filter.mp hR).1)
      refine ⟨s ∪ t, Finset.union_subset hs ht, ?_, ?_⟩
      · exact (Finset.card_union_le _ _).trans (by rw [Nat.mul_succ]; omega)
      · rw [missed_union, pow_succ, Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ htc).trans hsc
  obtain ⟨sample, hs, hbudget, hc⟩ := estimate k
  refine ⟨sample, hs, hbudget, fun R hR hd => ?_⟩
  have hmem : R ∈ missed ranges sample := Finset.mem_filter.mpr ⟨hR, hd⟩
  have hone : 1 ≤ (missed ranges sample).card :=
    Finset.card_pos.mpr ⟨R, hmem⟩
  have : 2 ^ k ≤ ranges.card :=
    (by simpa using Nat.mul_le_mul_left (2 ^ k) hone :
      2 ^ k ≤ 2 ^ k * (missed ranges sample).card).trans hc
  omega

end GoldbachAverageRangeNet

#print axioms GoldbachAverageRangeNet.exists_net

