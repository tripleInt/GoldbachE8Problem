import GoldbachAveragePolynomial

/-! The literal translated support and the ordinary ordered four-versus-four
collision count on that support. -/

namespace GoldbachAverageLiteralShift

open scoped BigOperators

noncomputable section

/-- The finite real support obtained by translating each original integer by
the same real parameter. -/
def shiftedSupport (B : Finset ℤ) (t : ℝ) : Finset ℝ :=
  B.image (fun z : ℤ => (z : ℝ) + t)

theorem mem_shiftedSupport {B : Finset ℤ} {t x : ℝ} :
    x ∈ shiftedSupport B t ↔ ∃ z ∈ B, (z : ℝ) + t = x :=
  Finset.mem_image

/-- Ordered choices with repetition are functions from the four slots to the
subtype of the real support. -/
abbrev RealTuple (A : Finset ℝ) := Fin 4 → ↥A

/-- The ordinary eight-variable collision count on a finite real support.
Both sides of the equation are ordered four-tuples. -/
def orderedCount (P : Polynomial ℝ) (A : Finset ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun xy : RealTuple A × RealTuple A =>
    (∑ i, P.eval (xy.1 i : ℝ)) = ∑ i, P.eval (xy.2 i : ℝ)).card

/-- Adding t identifies the original support with the literal real support. -/
def shiftedInputEquiv (B : Finset ℤ) (t : ℝ) : ↥B ≃ ↥(shiftedSupport B t) :=
  Equiv.ofBijective
    (fun z : ↥B => ⟨(z : ℤ) + t, mem_shiftedSupport.mpr ⟨z, z.property, rfl⟩⟩)
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        exact Int.cast_injective (add_right_cancel (congrArg Subtype.val h))
      · intro x
        obtain ⟨z, hz, hzx⟩ := mem_shiftedSupport.mp x.property
        exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩)

@[simp] theorem shiftedInputEquiv_apply_val (B : Finset ℤ) (t : ℝ) (x : ↥B) :
    (shiftedInputEquiv B t x : ℝ) = (x : ℤ) + t := rfl

@[simp] theorem card_shiftedSupport (B : Finset ℤ) (t : ℝ) :
    (shiftedSupport B t).card = B.card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (shiftedInputEquiv B t)).symm

/-- The order of all eight slots is preserved under the support bijection. -/
theorem count_eq_orderedCount_shiftedSupport (P : Polynomial ℝ) (B : Finset ℤ) (t : ℝ) :
    GoldbachAveragePolynomial.count P B t = orderedCount P (shiftedSupport B t) := by
  classical
  let e : GoldbachAverageTrajectory.Tuple B ≃ RealTuple (shiftedSupport B t) :=
    Equiv.piCongrRight (fun _ => shiftedInputEquiv B t)
  let E := Equiv.prodCongr e e
  let p : GoldbachAverageTrajectory.Tuple B × GoldbachAverageTrajectory.Tuple B → Prop :=
    fun xy => (∑ i, P.eval ((xy.1 i : ℤ) + t)) = ∑ i, P.eval ((xy.2 i : ℤ) + t)
  let q : RealTuple (shiftedSupport B t) × RealTuple (shiftedSupport B t) → Prop :=
    fun xy => (∑ i, P.eval (xy.1 i : ℝ)) = ∑ i, P.eval (xy.2 i : ℝ)
  have h : ∀ xy, p xy ↔ q (E xy) := fun _ => Iff.rfl
  change (Finset.univ.filter p).card = (Finset.univ.filter q).card
  rw [← Fintype.card_subtype p, ← Fintype.card_subtype q]
  exact Fintype.card_congr (E.subtypeEquiv h)

/-- Replacing the original-index count by the direct count on the translated
support leaves every finite real translation mean equal. -/
theorem mean_eq_orderedCount_shiftedSupport (P : Polynomial ℝ) (B : Finset ℤ)
    (T : Finset ℝ) :
    (∑ t ∈ T, (GoldbachAveragePolynomial.count P B t : ℝ)) / T.card =
      (∑ t ∈ T, (orderedCount P (shiftedSupport B t) : ℝ)) / T.card := by
  simp only [count_eq_orderedCount_shiftedSupport]

end

end GoldbachAverageLiteralShift

#print axioms GoldbachAverageLiteralShift.count_eq_orderedCount_shiftedSupport
#print axioms GoldbachAverageLiteralShift.mean_eq_orderedCount_shiftedSupport
