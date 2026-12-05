import GoldbachAverageRangeNet
import GoldbachAverageIncidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GoldbachAverageConflicts

open scoped BigOperators
open GoldbachAverageIncidence (Quadratic value)

noncomputable section

variable {ι V : Type*} [DecidableEq ι]

/-- The probes having opposite strict signs at vertices of a simplex.
    Four vertex slots suffice in dimension three, allowing repetitions. -/
def conflicts (probes : Finset ι) (score : ι → V → ℝ) (v : Fin 4 → V) : Finset ι := by
  classical
  exact probes.filter (fun p => (∃ i, score p (v i) < 0) ∧ ∃ j, 0 < score p (v j))

/-- Sampling at most r*k probes is enough if fewer than 2^k ordered
    quadruples of vertices are possible. -/
theorem sample_conflicts {probes : Finset ι} (hp : probes.Nonempty)
    (vertices : Finset V) (score : ι → V → ℝ) {r k : ℕ} (hr : 0 < r)
    (hk : vertices.card ^ 4 < 2 ^ k) :
    ∃ sample ⊆ probes, sample.card ≤ r * k ∧
      ∀ v : Fin 4 → ↥vertices,
        Disjoint sample (conflicts probes score fun i => (v i).val) →
        r * (conflicts probes score fun i => (v i).val).card < probes.card := by
  classical
  let data := fun v : Fin 4 → ↥vertices => conflicts probes score fun i => (v i).val
  let candidates := (Finset.univ : Finset (Fin 4 → ↥vertices)).image data
  let heavy := candidates.filter (fun R => probes.card ≤ r * R.card)
  have hheavy : ∀ R ∈ heavy, probes.card ≤ r * R.card :=
    fun R hR => (Finset.mem_filter.mp hR).2
  have hsub : ∀ R ∈ heavy, R ⊆ probes := by
    intro R hR
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
    exact Finset.filter_subset _ _
  have hcard : heavy.card < 2 ^ k := by
    have h₁ : heavy.card ≤ candidates.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h₂ : candidates.card ≤ vertices.card ^ 4 := by
      simpa [candidates, Fintype.card_fun] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin 4 → ↥vertices))) (f := data))
    exact (h₁.trans h₂).trans_lt hk
  obtain ⟨sample, hs, hbudget, hhit⟩ :=
    GoldbachAverageRangeNet.exists_net hp heavy hr hsub hheavy hcard
  refine ⟨sample, hs, hbudget, fun v hdisjoint => ?_⟩
  by_contra! h
  have hmem : data v ∈ heavy := Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem data (Finset.mem_univ v), h⟩
  exact (hhit (data v) hmem) hdisjoint

/-- A plane through a strict barycenter either contains every vertex or
    separates two vertices with strict opposite signs. -/
theorem zero_or_mixed_sign {β : Type*} (V : Finset β) (f w : β → ℝ)
    (hpos : ∀ v ∈ V, 0 < w v) (hzero : ∑ v ∈ V, w v * f v = 0) :
    (∀ v ∈ V, f v = 0) ∨
      (∃ v ∈ V, f v < 0) ∧ (∃ v ∈ V, 0 < f v) := by
  classical
  by_cases hneg : ∃ v ∈ V, f v < 0
  · by_cases hp : ∃ v ∈ V, 0 < f v
    · exact Or.inr ⟨hneg, hp⟩
    · push Not at hp
      obtain ⟨z, hz, hzf⟩ := hneg
      have hmono v hv : 0 ≤ w v * (-f v) := mul_nonneg (hpos v hv).le (neg_nonneg.mpr (hp v hv))
      have hlt : 0 < w z * (-f z) := mul_pos (hpos z hz) (neg_pos.mpr hzf)
      have hle := Finset.single_le_sum hmono hz
      simp only [mul_neg, Finset.sum_neg_distrib, hzero, neg_zero] at hle
      exact False.elim ((not_lt_of_ge hle) (by simpa only [mul_neg] using hlt))
  · push Not at hneg
    left
    intro v hv
    apply le_antisymm _ (hneg v hv)
    have hmono z hz : 0 ≤ w z * f z := mul_nonneg (hpos z hz).le (hneg z hz)
    have hle := Finset.single_le_sum hmono hv
    rw [hzero] at hle
    exact le_of_not_gt fun h => (not_lt_of_ge hle) (mul_pos (hpos v hv) h)

/-- Two distinct coefficient vectors can lie simultaneously on at most two
    probe planes y = a*t² + b*t + c. Thus no coefficient-space line is
    contained in more than two different probe planes. -/
theorem card_common_probe_planes_le_two (probes : Finset (ℝ × ℝ))
    {a b : Quadratic} (hab : a ≠ b) :
    (probes.filter fun p => value a p.1 = p.2 ∧ value b p.1 = p.2).card ≤ 2 := by
  classical
  let family := probes.filter fun p => value a p.1 = p.2 ∧ value b p.1 = p.2
  have hinj : Set.InjOn Prod.fst (family : Set (ℝ × ℝ)) := by
    intro p hp q hq heq
    have hp₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
    have hq₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
    rw [heq, hq₀] at hp₀
    exact Prod.ext heq hp₀.symm
  have hsub : family.image Prod.fst ⊆ (probes.image Prod.fst).filter (fun t => value a t = value b t) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp', ha, hb⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp', ha.trans hb.symm⟩
  change family.card ≤ 2
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans
    (GoldbachAverageIncidence.card_agreements_le_two a b hab (probes.image Prod.fst))

end

end GoldbachAverageConflicts

#print axioms GoldbachAverageConflicts.sample_conflicts
#print axioms GoldbachAverageConflicts.zero_or_mixed_sign
#print axioms GoldbachAverageConflicts.card_common_probe_planes_le_two

