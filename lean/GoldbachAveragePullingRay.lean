import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GoldbachAveragePullingRay

def region {ι E : Type*} (walls : Finset ι) (score : ι → E → ℝ) : Set E :=
  {x | ∀ a ∈ walls, score a x ≤ 0}

/-- Choose a minimal subsystem of the halfspace constraints. Every retained
    constraint has a witness that satisfies the others but violates it. -/
theorem exists_indispensable_walls {ι E : Type*} [DecidableEq ι]
    (walls : Finset ι) (score : ι → E → ℝ) :
    ∃ support ⊆ walls, region support score = region walls score ∧
      ∀ a ∈ support, ∃ x ∈ region (support.erase a) score, 0 < score a x := by
  classical
  let candidates := walls.powerset.filter (fun W => region W score = region walls score)
  have hc : candidates.Nonempty := by
    exact ⟨walls, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), rfl⟩⟩
  obtain ⟨support, hs, hleast⟩ := Finset.exists_min_image candidates Finset.card hc
  obtain ⟨hsp, hreg⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hsp
  refine ⟨support, hsub, hreg, fun a ha => ?_⟩
  by_contra! H
  have heq : region (support.erase a) score = region support score := by
    ext x
    constructor
    · intro hx b hb
      by_cases he : b = a
      · subst b
        exact H x hx
      · exact hx b (Finset.mem_erase.mpr ⟨he, hb⟩)
    · exact fun hx b hb => hx b (Finset.mem_of_mem_erase hb)
  have hmem : support.erase a ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), heq.trans hreg⟩
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem ha)) (hleast _ hmem)

/-- In a chamber with strictly feasible point p, an indispensable constraint
    supports a genuine facet. Interpolate p and a point violating only that
    constraint to obtain a point where all other retained walls are strict. -/
theorem exists_wall_relative_interior {ι E : Type*} [DecidableEq ι]
    [AddCommMonoid E] [Module ℝ E] (walls : Finset ι) (score : ι → E → ℝ)
    (haff : ∀ a t x y, score a ((1-t) • x + t • y) =
      (1-t)*score a x + t*score a y)
    {a : ι} {p z : E} (hp : ∀ b ∈ walls, score b p < 0) (ha : a ∈ walls)
    (hz : z ∈ region (walls.erase a) score) (hza : 0 < score a z) :
    ∃ x, score a x = 0 ∧ ∀ b ∈ walls, b ≠ a → score b x < 0 := by
  let t := -score a p / (score a z - score a p)
  have hden : 0 < score a z - score a p := by linarith [hp a ha]
  have ht0 : 0 < t := div_pos (neg_pos.mpr (hp a ha)) hden
  have ht1 : t < 1 := (div_lt_iff₀ hden).2 (by linarith)
  refine ⟨(1-t) • p+t • z, ?_, ?_⟩
  · rw [haff]
    have hx : t*(score a z-score a p) = -score a p := by
      dsimp [t]
      exact div_mul_cancel₀ _ (ne_of_gt hden)
    linear_combination hx
  · intro b hb hne
    rw [haff]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht1) (hp b hb))
      (mul_nonpos_of_nonneg_of_nonpos ht0.le (hz b (Finset.mem_erase.mpr ⟨hne, hb⟩)))

/-- Scalar form of the bounded ray step in pulling triangulation.
The constraints have values f at the apex and g at a second point, both
nonpositive. Along the ray their values are f + t(g-f).
If at least one slope is positive (as for a ray in a bounded cube),
the first terminal constraint is active there and strict at the apex. -/
theorem finite_ray_terminal {ι : Type*} [DecidableEq ι] (walls : Finset ι)
    (f g : ι → ℝ) (_hf : ∀ a ∈ walls, f a ≤ 0) (hg : ∀ a ∈ walls, g a ≤ 0)
    (hray : ∃ a ∈ walls, 0 < g a - f a) :
    ∃ t : ℝ, 1 ≤ t ∧ (∀ a ∈ walls, f a + t * (g a - f a) ≤ 0) ∧
      ∃ a ∈ walls, f a < 0 ∧ f a + t * (g a - f a) = 0 := by
  classical
  let positiveSlopes := walls.filter fun a => 0 < g a - f a
  let ratio := fun a => -f a / (g a - f a)
  have hne : positiveSlopes.Nonempty := by
    obtain ⟨a, ha, hpos⟩ := hray
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hpos⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image positiveSlopes ratio hne
  obtain ⟨haw, has⟩ := Finset.mem_filter.mp ha
  have htime : 1 ≤ ratio a := by
    apply (le_div_iff₀ has).2
    linarith [hg a haw]
  refine ⟨ratio a, htime, ?_, ⟨a, haw, ?_, ?_⟩⟩
  · intro b hb
    by_cases hbs : 0 < g b - f b
    · have ht := (le_div_iff₀ hbs).1 (hmin b (Finset.mem_filter.mpr ⟨hb, hbs⟩))
      linarith only [ht]
    · have ht := mul_le_mul_of_nonpos_right htime (le_of_not_gt hbs)
      linarith [hg b hb]
  · linarith [hg a haw]
  · dsimp [ratio]
    rw [div_mul_cancel₀ _ (ne_of_gt has)]
    ring

end GoldbachAveragePullingRay

#print axioms GoldbachAveragePullingRay.finite_ray_terminal
#print axioms GoldbachAveragePullingRay.exists_indispensable_walls
#print axioms GoldbachAveragePullingRay.exists_wall_relative_interior

