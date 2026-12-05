import GoldbachAverageConflicts
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GoldbachAverageCellIncidences

open scoped BigOperators
open GoldbachAverageIncidence (Quadratic value)
open GoldbachAverageConflicts (conflicts zero_or_mixed_sign card_common_probe_planes_le_two)

noncomputable section

abbrev Probe := Σ _ : ℝ, ℝ

def score (p : Probe) (q : Quadratic) : ℝ := value q p.1 - p.2

private theorem card_common_probes_le_two (U : Finset Probe) {a b : Quadratic} (hab : a ≠ b) :
    (U.filter fun p => value a p.1 = p.2 ∧ value b p.1 = p.2).card ≤ 2 := by
  classical
  let e : Probe ↪ (ℝ × ℝ) := ⟨fun p => (p.1,p.2), by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    cases congrArg Prod.fst h
    cases congrArg Prod.snd h
    rfl⟩
  let D := U.filter fun p => value a p.1 = p.2 ∧ value b p.1 = p.2
  have hsub : D.map e ⊆ (U.map e).filter fun p => value a p.1 = p.2 ∧ value b p.1 = p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hqU, hqV⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨q, hqU, rfl⟩, hqV⟩
  exact (Finset.card_map e).symm.le.trans <| (Finset.card_le_card hsub).trans <|
    card_common_probe_planes_le_two (U.map e) hab

def Barycenter (q : Quadratic) (v : Fin 4 → Quadratic) (w : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
  (∑ i, w i * (v i).1) = q.1 ∧
  (∑ i, w i * (v i).2.1) = q.2.1 ∧
  (∑ i, w i * (v i).2.2) = q.2.2

theorem Barycenter.sum_score {q : Quadratic} {v : Fin 4 → Quadratic} {w : Fin 4 → ℝ}
    (h : Barycenter q v w) (p : Probe) : ∑ i, w i * score p (v i) = score p q := by
  obtain ⟨_, hsum, ha, hb, hc⟩ := h
  have hterm (i : Fin 4) : w i * score p (v i) =
      w i * (v i).1 * p.1^2 + w i * (v i).2.1 * p.1 + w i * (v i).2.2 - w i * p.2 := by
    unfold score value
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ha, hb, hc, hsum, one_mul, score, value]

private theorem sum_positive_support {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : Fin 4 → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i * g i = ∑ i, w i * g i := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · rw [le_antisymm (le_of_not_gt hi) (hw i), zero_mul]

/-- At a covered point which is not one of the cell's vertices, every
incident plane not in the conflict list contains two distinct vertices. -/
theorem incident_subset_of_nonvertex (U : Finset Probe) {q : Quadratic}
    {v : Fin 4 → Quadratic} {w : Fin 4 → ℝ} (hw : Barycenter q v w)
    (hq : ∀ i, q ≠ v i) :
    ∃ i j, v i ≠ v j ∧
      U.filter (fun p => value q p.1 = p.2) ⊆
        conflicts U score v ∪ U.filter (fun p => value (v i) p.1 = p.2 ∧ value (v j) p.1 = p.2) := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < w i)
  have hS (i : Fin 4) : i ∈ S ↔ 0 < w i := by simp [S]
  have hsum : ∑ i ∈ S, w i = 1 := by
    simpa only [S, mul_one, hw.2.1] using sum_positive_support hw.1 (fun _ => 1)
  have hne : S.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨i, hi⟩ := hne
  have hex : ∃ j ∈ S, v j ≠ v i := by
    by_contra! hall
    have hfixed (g : Quadratic → ℝ) : ∑ j, w j * g (v j) = g (v i) := by
      rw [← sum_positive_support hw.1 (fun j => g (v j))]
      calc
        _ = ∑ j ∈ S, w j * g (v i) := Finset.sum_congr rfl fun j hj => by rw [hall j hj]
        _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
    apply hq i
    exact Prod.ext ((hfixed Prod.fst).symm.trans hw.2.2.1).symm <|
      Prod.ext ((hfixed (fun u => u.2.1)).symm.trans hw.2.2.2.1).symm
        ((hfixed (fun u => u.2.2)).symm.trans hw.2.2.2.2).symm
  obtain ⟨j, hj, hji⟩ := hex
  refine ⟨i, j, hji.symm, ?_⟩
  intro p hp
  obtain ⟨hpU, hincident⟩ := Finset.mem_filter.mp hp
  have hz : ∑ i ∈ S, w i * score p (v i) = 0 := by
    rw [sum_positive_support hw.1, hw.sum_score p]
    exact sub_eq_zero.mpr hincident
  rcases zero_or_mixed_sign S (fun i => score p (v i)) w (fun u hu => (hS u).1 hu) hz with
    hz | ⟨⟨i', _, hneg⟩, ⟨j', _, hpos⟩⟩
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hpU, sub_eq_zero.mp (hz i hi), sub_eq_zero.mp (hz j hj)⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpU, ⟨i', hneg⟩, ⟨j', hpos⟩⟩)

/-- The cell conflict list accounts for all but two planes through a
covered nonvertex point. -/
theorem incident_card_le_conflict_add_two (U : Finset Probe) {q : Quadratic}
    {v : Fin 4 → Quadratic} {w : Fin 4 → ℝ} (hw : Barycenter q v w)
    (hq : ∀ i, q ≠ v i) :
    (U.filter (fun p => value q p.1 = p.2)).card ≤
      ((conflicts U score v).filter (fun p => value q p.1 = p.2)).card + 2 := by
  classical
  obtain ⟨i, j, hij, hsub⟩ := incident_subset_of_nonvertex U hw hq
  let C := (conflicts U score v).filter (fun p => value q p.1 = p.2)
  let D := U.filter (fun p => value (v i) p.1 = p.2 ∧ value (v j) p.1 = p.2)
  have hsub' : U.filter (fun p => value q p.1 = p.2) ⊆ C ∪ D := by
    intro p hp
    rcases Finset.mem_union.mp (hsub hp) with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hp).2⟩)
    · exact Finset.mem_union_right _ hb
  exact (Finset.card_le_card hsub').trans <| (Finset.card_union_le C D).trans <|
    Nat.add_le_add_left (card_common_probes_le_two U hij) _

end

end GoldbachAverageCellIncidences

#print axioms GoldbachAverageCellIncidences.incident_card_le_conflict_add_two
