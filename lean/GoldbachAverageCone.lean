import GoldbachAveragePullingRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

namespace GoldbachAverageCone

open GoldbachAveragePullingRay (region finite_ray_terminal exists_indispensable_walls)

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A domain closed under real affine interpolation, including parameters
outside `[0,1]`. The whole space and intersections of affine planes satisfy
this condition. -/
def AffineDomain (D : Set E) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, (1-t) • x + t • y ∈ D

def IsAffineScore (score : ι → E → ℝ) : Prop :=
  ∀ a t x y, score a ((1-t) • x + t • y) = (1-t)*score a x + t*score a y

/-- Perturb within the affine domain. A wall not vanishing identically along
the chosen direction acquires a strict sign, consistent with the starting
point's weak sign. Scores already strict at the starting point keep their sign. -/
theorem exists_strict_nearby_signs [DecidableEq ι] (D : Set E) (hD : AffineDomain D)
    (walls : Finset ι) (score : ι → E → ℝ) (haff : IsAffineScore score)
    {x z : E} (hx : x ∈ D) (hz : z ∈ D)
    (hdir : ∀ a ∈ walls, score a x = 0 → score a z ≠ 0) :
    ∃ y ∈ D, ∀ a ∈ walls, score a y ≠ 0 ∧
      (score a y < 0 → score a x ≤ 0) ∧ (0 < score a y → 0 ≤ score a x) := by
  classical
  let R (a : ι) := if score a x = 0 then 1 else |score a x| / (|score a z-score a x|+1)
  have hR (a : ι) : 0 < R a := by
    by_cases h : score a x = 0
    · simp [R, h]
    · simpa only [R, ite_eq_right h] using div_pos (abs_pos.mpr h) (by positivity : 0 < |score a z-score a x|+1)
  obtain ⟨t, ht, hmin⟩ : ∃ t : ℝ, 0 < t ∧ ∀ a ∈ walls, t ≤ R a := by
    by_cases hn : walls.Nonempty
    · obtain ⟨a, _, ha⟩ := Finset.exists_min_image walls R hn
      exact ⟨R a, hR a, ha⟩
    · exact ⟨1, zero_lt_one, by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩
  refine ⟨(1-t) • x+t • z, hD x hx z hz _, fun a ha => ?_⟩
  rw [haff]
  by_cases h0 : score a x = 0
  · simp only [h0, mul_zero, zero_add, le_refl, implies_true, and_self, and_true]
    exact mul_ne_zero ht.ne' (hdir a ha h0)
  · have h := hmin a ha
    simp only [R, ite_eq_right h0] at h
    have hmul := (le_div_iff₀ (show 0 < |score a z - score a x|+1 by positivity)).mp h
    have hlt : t*|score a z - score a x| < |score a x| := by linarith
    have huv := mul_le_mul_of_nonneg_left (le_abs_self (score a z - score a x)) ht.le
    have hlu := mul_le_mul_of_nonneg_left (neg_le_abs (score a z - score a x)) ht.le
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg hneg] at hlt
      have h' : (1-t)*score a x+t*score a z < 0 := by linarith
      exact ⟨h'.ne, fun _ => hneg.le, fun hh => False.elim (not_lt_of_ge h'.le hh)⟩
    · rw [abs_of_pos hpos] at hlt
      have h' : 0 < (1-t)*score a x+t*score a z := by linarith
      exact ⟨h'.ne', fun hh => False.elim (not_lt_of_ge h'.le hh), fun _ => hpos.le⟩

/-- From a point of a bounded chamber, every ray to another point ends on a
wall that is strict at the starting point. The same proof applies inside an
affine supporting plane. -/
theorem ray_to_wall [DecidableEq ι] (D : Set E) (hD : AffineDomain D)
    (walls : Finset ι) (score : ι → E → ℝ) (haff : IsAffineScore score)
    {p x : E} (hp : p ∈ D ∩ region walls score) (hx : x ∈ D ∩ region walls score)
    (hescape : ∃ t : ℝ, 0 ≤ t ∧ (1-t) • p+t • x ∉ D ∩ region walls score) :
    ∃ (a : ι) (y : E) (t : ℝ), a ∈ walls ∧ y ∈ D ∩ region walls score ∧
      score a p < 0 ∧ score a y = 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t) • p+t • y := by
  classical
  obtain ⟨s, hs, hescape⟩ := hescape
  have hneg : (1-s) • p+s • x ∉ region walls score := fun h =>
    hescape ⟨hD p hp.1 x hx.1 s, h⟩
  have hneg' : ¬ ∀ a ∈ walls, score a ((1-s) • p+s • x) ≤ 0 := hneg
  push Not at hneg'
  obtain ⟨a, ha, hpos⟩ := hneg'
  have hslope : 0 < score a x - score a p := by
    by_contra! hn
    rw [haff] at hpos
    linarith [mul_nonpos_of_nonneg_of_nonpos hs hn, hp.2 a ha]
  obtain ⟨l, hl, hscore, b, hb, hstrict, hwall⟩ :=
    finite_ray_terminal walls (fun a => score a p) (fun a => score a x)
      hp.2 hx.2 ⟨a, ha, hslope⟩
  let y := (1-l) • p+l • x
  let t := l⁻¹
  have hl0 : 0 < l := by linarith
  have ht0 : 0 ≤ t := inv_nonneg.mpr hl0.le
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hl
  have hyt (u : ι) : score u y = score u p + l*(score u x-score u p) := by
    dsimp [y]
    rw [haff]
    ring
  refine ⟨b, y, t, hb, ⟨hD p hp.1 x hx.1 _, fun u hu => (hyt u).trans_le (hscore u hu)⟩,
    hstrict, (hyt b).trans hwall, ht0, ht1, ?_⟩
  have htl : t*l = 1 := inv_mul_cancel₀ hl0.ne'
  have hcoef : 1-t+t*(1-l) = 0 := by linarith
  dsimp only [y]
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hcoef, htl, zero_smul,
    zero_add, one_smul]

omit [AddCommGroup E] [Module ℝ E] in
/-- Choose a minimal halfspace description relative to the current affine
domain. This makes the wall hit by a terminal ray an actual facet of that
description. -/
theorem exists_relative_support [DecidableEq ι] (D : Set E)
    (walls : Finset ι) (score : ι → E → ℝ) :
    ∃ support ⊆ walls, D ∩ region support score = D ∩ region walls score ∧
      ∀ a ∈ support, ∃ x ∈ D ∩ region (support.erase a) score, 0 < score a x := by
  let scoreD := fun a (x : ↥D) => score a x.val
  obtain ⟨support, hsub, heq, hbad⟩ := exists_indispensable_walls walls scoreD
  refine ⟨support, hsub, ?_, fun a ha => ?_⟩
  · ext x
    by_cases hx : x ∈ D
    · have h : (⟨x,hx⟩ : ↥D) ∈ region support scoreD ↔ (⟨x,hx⟩ : ↥D) ∈ region walls scoreD := by
        rw [heq]
      change x ∈ region support score ↔ x ∈ region walls score at h
      simpa only [Set.mem_inter_iff, hx, true_and] using h
    · simp [hx]
  · obtain ⟨x, hx, hs⟩ := hbad a ha
    exact ⟨x.val, ⟨x.property, hx⟩, hs⟩

end GoldbachAverageCone

#print axioms GoldbachAverageCone.ray_to_wall
#print axioms GoldbachAverageCone.exists_relative_support
#print axioms GoldbachAverageCone.exists_strict_nearby_signs
