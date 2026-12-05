import GoldbachAverageIncidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace GoldbachAverageBoundary

open scoped BigOperators
open GoldbachAverageIncidence (Quadratic value card_agreements_le_two)

/-- A short parabolic path in a dual probe plane can avoid all the affine
    lines cut out on it by finitely many other planes. The score of each
    line along the path is a nonzero quadratic, stored in S. -/
theorem exists_avoiding_quadratics (S : Finset Quadratic) (T : Finset ℝ)
    (hS : (0, 0, 0) ∉ S) (hT : 2 * S.card < T.card) :
    ∃ t ∈ T, ∀ q ∈ S, value q t ≠ 0 := by
  classical
  let bad := S.biUnion (fun q => T.filter (fun t => value q t = 0))
  have hcap (q : Quadratic) (hq : q ∈ S) :
      (T.filter (fun t => value q t = 0)).card ≤ 2 := by
    have hn : q ≠ (0, 0, 0) := fun e => hS (e ▸ hq)
    have hzero (t : ℝ) : value (0, 0, 0) t = 0 := by simp [value]
    have heq : T.filter (fun t => value q t = value (0, 0, 0) t) =
        T.filter (fun t => value q t = 0) := by
      ext t
      simp only [Finset.mem_filter, hzero]
    rw [← heq]
    exact card_agreements_le_two q (0, 0, 0) hn T
  have hbad : bad.card ≤ 2 * S.card := by
    calc
      _ ≤ ∑ q ∈ S, (T.filter fun t => value q t = 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum hcap
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨t, ht, htb⟩ := Finset.exists_mem_notMem_of_card_lt_card (hbad.trans_lt hT)
  refine ⟨t, ht, ?_⟩
  intro q hq hz
  exact htb (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨ht, hz⟩⟩)

/-- Cardinal bound for boundary instances charged to a cell and one of
    that cell's at most v vertices. Each cell accepts at most b probes. -/
theorem card_boundary_charge {σ α β : Type*} [DecidableEq α] [DecidableEq β]
    (cells : Finset σ) (verts : σ → Finset α) (probes : σ → Finset β)
    (B : Finset (α × β)) {v b : ℕ}
    (hv : ∀ s ∈ cells, (verts s).card ≤ v)
    (hb : ∀ s ∈ cells, (probes s).card ≤ b)
    (hcharge : ∀ p ∈ B, ∃ s ∈ cells, p.1 ∈ verts s ∧ p.2 ∈ probes s) :
    B.card ≤ cells.card * (v * b) := by
  classical
  have hsub : B ⊆ cells.biUnion (fun s => (verts s).product (probes s)) := by
    intro p hp
    obtain ⟨s, hs, hpv, hpb⟩ := hcharge p hp
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_product.mpr ⟨hpv, hpb⟩⟩
  calc
    B.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ cells, ((verts s).product (probes s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ cells, v * b := Finset.sum_le_sum fun s hs => by
      change ((verts s) ×ˢ (probes s)).card ≤ v * b
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hv s hs) (hb s hs)
    _ = _ := by simp

end GoldbachAverageBoundary

#print axioms GoldbachAverageBoundary.exists_avoiding_quadratics
#print axioms GoldbachAverageBoundary.card_boundary_charge

