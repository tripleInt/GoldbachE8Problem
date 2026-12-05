import GoldbachAverageSignedVertices
import GoldbachAverageCone
import GoldbachAverageBoundary
import GoldbachAverageCellIncidences
import Mathlib.Data.Fin.VecNotation

namespace GoldbachAverageDualWalls

open scoped RealInnerProductSpace BigOperators
open GoldbachAveragePolytopeVertices (CoeffSpace signedScore)
open GoldbachAverageIncidence (Quadratic value)
open GoldbachAverageCellIncidences (Probe Barycenter score)
open GoldbachAverageCone (AffineDomain IsAffineScore exists_strict_nearby_signs)
open GoldbachAveragePullingRay (region)

noncomputable section

def toSpace (q : Quadratic) : CoeffSpace := WithLp.toLp 2 ![q.1, q.2.1, q.2.2]

def fromSpace (v : CoeffSpace) : Quadratic := (v 0, v 1, v 2)

theorem fromSpace_toSpace (q : Quadratic) : fromSpace (toSpace q) = q := by
  rcases q with ⟨a,b,c⟩
  rfl

theorem toSpace_fromSpace (x : CoeffSpace) : toSpace (fromSpace x) = x := by
  ext i
  fin_cases i <;> rfl

theorem induced_barycenter {v : Fin 4 → CoeffSpace} {w : Fin 4 → ℝ} {x : CoeffSpace}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hx : ∑ i, w i • v i = x) :
    Barycenter (fromSpace x) (fun i => fromSpace (v i)) w := by
  refine ⟨hw, hsum, ?_, ?_, ?_⟩
  all_goals
    simp only [fromSpace]
    rw [← hx]
    simp [Fin.sum_univ_four]

abbrev Wall := Probe ⊕ (Fin 3 × Bool)

def walls (U : Finset Probe) : Finset Wall :=
  U.disjSum (Finset.univ : Finset (Fin 3 × Bool))

theorem card_walls (U : Finset Probe) : (walls U).card = U.card + 6 := by
  simp [walls]

def sign (b : Bool) : ℝ := if b then 1 else -1

def norm : Wall → CoeffSpace
  | .inl p => toSpace (p.1^2,p.1,1)
  | .inr (i, b) => WithLp.toLp 2 (fun j => if i = j then sign b else 0)

def bound (R : ℝ) : Wall → ℝ
  | .inl p => p.2
  | .inr _ => R

theorem score_probe (R : ℝ) (p : Probe) (x : CoeffSpace) :
    signedScore (norm (.inl p)) (bound R (.inl p)) x = score p (fromSpace x) := by
  simp [signedScore, norm, bound, score, value, fromSpace, toSpace,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

theorem score_cube (R : ℝ) (i : Fin 3) (b : Bool) (x : CoeffSpace) :
    signedScore (norm (.inr (i,b))) (bound R (.inr (i,b))) x = sign b*x i-R := by
  simp [signedScore, norm, bound, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem normal_ne_zero (a : Wall) : norm a ≠ 0 := by
  rcases a with p | ⟨i,b⟩
  · intro h
    have H := congrArg (fun x : CoeffSpace => x 2) h
    norm_num [norm, toSpace] at H
  · intro h
    have H := congrArg (fun x : CoeffSpace => x i) h
    cases b <;> norm_num [norm, sign] at H

def wallScore (R : ℝ) (a : Wall) := signedScore (norm a) (bound R a)

theorem wallScore_affine (R : ℝ) : IsAffineScore (wallScore R) := by
  intro a t x y
  exact GoldbachAveragePolytopeVertices.signedScore_segment _ _ _ _ _ _ (by ring)

/-- If a wall vanishes on a supporting plane, the two scores are nonzero
multiples, so their strictly feasible signs are determined by one bit. -/
theorem wallScore_proportional_of_zero_on_plane (R : ℝ) (a b : Wall)
    (h : ∀ x, wallScore R a x = 0 → wallScore R b x = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ x, wallScore R b x = k*wallScore R a x := by
  let d := ⟪norm a, norm a⟫
  have hd : d ≠ 0 := fun he => normal_ne_zero a (inner_self_eq_zero.mp he)
  let k := ⟪norm b, norm a⟫ / d
  have hk : ∀ x, wallScore R b x = k*wallScore R a x := by
    intro x
    let t := wallScore R a x / d
    have h₀ : wallScore R a (x-t • norm a) = 0 := by
      change ⟪norm a, x-t • norm a⟫ - bound R a = 0
      rw [inner_sub_right, real_inner_smul_right]
      change ⟪norm a, x⟫ - t*d-bound R a = 0
      have hh : t*d = wallScore R a x := div_mul_cancel₀ _ hd
      rw [hh]
      unfold wallScore signedScore
      ring
    have H := h (x-t • norm a) h₀
    change ⟪norm b, x-t • norm a⟫ - bound R b = 0 at H
    rw [inner_sub_right, real_inner_smul_right] at H
    unfold wallScore signedScore k
    dsimp [t, wallScore, signedScore] at H
    apply sub_eq_zero.mp
    convert H using 1 <;> ring
  refine ⟨k, ?_, hk⟩
  intro hzero
  have hconst x : wallScore R b x = 0 := by simpa [hzero] using hk x
  have h₀ := hconst 0
  have h₁ := hconst (norm b)
  simp only [wallScore, signedScore, inner_zero_right, zero_sub, neg_eq_zero] at h₀
  have hself : ⟪norm b, norm b⟫ = 0 := by simpa [wallScore, signedScore, h₀] using h₁
  exact normal_ne_zero b (inner_self_eq_zero.mp hself)

private theorem direction_eval (n : CoeffSpace) (t : ℝ) :
    ⟪n, toSpace (t^2,t,1)⟫ = value (fromSpace n) t := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, fromSpace, toSpace, value,
    Fin.sum_univ_three, mul_comm]

/-- Every point inside the cube has the weak signs of a strictly feasible
chamber of the sample arrangement. -/
theorem exists_sample_chamber (S : Finset Probe) (R : ℝ) (x : CoeffSpace)
    (hx : ∀ i, |x i| < R) :
    ∃ σ : Wall → Bool, (∀ i b, σ (.inr (i,b)) = true) ∧
      (∀ a ∈ walls S, sign (σ a)*wallScore R a x ≤ 0) ∧
      ∃ y : CoeffSpace, ∀ a ∈ walls S, sign (σ a)*wallScore R a y < 0 := by
  classical
  let C := (walls S).image (fun a => fromSpace (norm a))
  have hC : (0,0,0) ∉ C := by
    intro hc
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hc
    have hh := congrArg toSpace ha
    rw [toSpace_fromSpace] at hh
    have h0 : toSpace (0,0,0) = 0 := by ext i; fin_cases i <;> rfl
    exact normal_ne_zero a (hh.trans h0)
  let e : ℕ ↪ ℝ := ⟨fun n : ℕ => (n : ℝ), Nat.cast_injective⟩
  let T := (Finset.range (2*C.card+1)).map e
  have hT : 2*C.card < T.card := by simp [T]
  obtain ⟨t, _, ht⟩ := GoldbachAverageBoundary.exists_avoiding_quadratics C T hC hT
  let z := x + toSpace (t^2,t,1)
  have hz (a : Wall) (ha : a ∈ walls S) (hax : wallScore R a x = 0) : wallScore R a z ≠ 0 := by
    have he : wallScore R a z = value (fromSpace (norm a)) t := by
      simp only [wallScore, signedScore, z, inner_add_right, direction_eval] at hax ⊢
      linarith only [hax]
    rw [he]
    exact ht _ (Finset.mem_image_of_mem _ ha)
  obtain ⟨y, _, hy⟩ := exists_strict_nearby_signs (Set.univ : Set CoeffSpace)
    (fun _ _ _ _ _ => trivial) (walls S) (wallScore R) (wallScore_affine R) (by trivial) (by trivial) hz
  let σ (a : Wall) := decide (wallScore R a y < 0)
  refine ⟨σ, ?_, ?_, y, ?_⟩
  · intro i b
    have hw : Sum.inr (i,b) ∈ walls S := by simp [walls]
    have hneg : wallScore R (.inr (i,b)) x < 0 := by
      unfold wallScore
      rw [score_cube]
      cases b <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul] <;>
        linarith [(abs_lt.mp (hx i)).1, (abs_lt.mp (hx i)).2]
    by_contra! H
    have hpos : 0 < wallScore R (.inr (i,b)) y :=
      lt_of_le_of_ne (le_of_not_gt (by simpa [σ] using H)) (hy _ hw).1.symm
    exact (not_le_of_gt hneg) ((hy _ hw).2.2 hpos)
  · intro a ha
    by_cases h : wallScore R a y < 0
    · simpa [σ, sign, h] using (hy a ha).2.1 h
    · have h' := (hy a ha).2.2 (lt_of_le_of_ne (le_of_not_gt h) (hy a ha).1.symm)
      simpa [σ, sign, h] using neg_nonpos.mpr h'
  · intro a ha
    by_cases h : wallScore R a y < 0
    · simpa [σ, sign, h] using h
    · have h' := lt_of_le_of_ne (le_of_not_gt h) (hy a ha).1.symm
      simpa [σ, sign, h] using neg_neg_of_pos h'

def chamber (S : Finset Probe) (R : ℝ) (σ : Wall → Bool) : Set CoeffSpace :=
  GoldbachAveragePolytopeVertices.halfspaceIntersection (walls S)
    (fun a => sign (σ a) • norm a) (fun a => sign (σ a) * bound R a)

theorem mem_chamber {S : Finset Probe} {R : ℝ} {σ : Wall → Bool} {x : CoeffSpace} :
    x ∈ chamber S R σ ↔ ∀ a ∈ walls S, sign (σ a)*wallScore R a x ≤ 0 := by
  unfold chamber GoldbachAveragePolytopeVertices.halfspaceIntersection
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  simp only [real_inner_smul_left, wallScore, signedScore, mul_sub, sub_nonpos]

theorem abs_le_of_mem_chamber {S : Finset Probe} {R : ℝ} {σ : Wall → Bool}
    (hσ : ∀ i b, σ (.inr (i,b)) = true) {x : CoeffSpace} (hx : x ∈ chamber S R σ) :
    ∀ i, |x i| ≤ R := by
  intro i
  have hside b := mem_chamber.mp hx (.inr (i,b)) (by simp [walls])
  simp only [hσ, sign, ite_true, one_mul, wallScore, score_cube] at hside
  have h₀ := hside false
  have h₁ := hside true
  simp only [Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul] at h₀ h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem isCompact_chamber {S : Finset Probe} {R : ℝ} {σ : Wall → Bool}
    (hσ : ∀ i b, σ (.inr (i,b)) = true) : IsCompact (chamber S R σ) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact GoldbachAveragePolytopeVertices.isClosed_halfspaceIntersection ..
  · refine Metric.isBounded_closedBall.subset (t := Metric.closedBall (0 : CoeffSpace) (Real.sqrt (3*R^2))) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have hR : 0 ≤ R := (abs_nonneg (x 0)).trans (abs_le_of_mem_chamber hσ hx 0)
    simp only [Real.norm_eq_abs, Fin.sum_univ_three]
    have hs (i : Fin 3) := pow_le_pow_left₀ (abs_nonneg (x i)) (abs_le_of_mem_chamber hσ hx i) 2
    linarith only [hs 0, hs 1, hs 2]

theorem exists_cube_radius (F : Finset Quadratic) :
    ∃ R : ℝ, 0 < R ∧ ∀ q ∈ F, ∀ i, |toSpace q i| < R := by
  let cost (q : Quadratic) := ∑ j : Fin 3, |toSpace q j|
  let R := 1+(∑ q ∈ F, cost q)
  have hcost (q : Quadratic) : 0 ≤ cost q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnonneg : 0 ≤ ∑ q ∈ F, cost q := Finset.sum_nonneg fun q _ => hcost q
  refine ⟨R, by dsimp [R]; linarith, ?_⟩
  intro q hq i
  have hs : |toSpace q i| ≤ cost q := Finset.single_le_sum (fun j _ => abs_nonneg (toSpace q j)) (Finset.mem_univ i)
  have ht : cost q ≤ ∑ q' ∈ F, cost q' := Finset.single_le_sum (fun q' _ => hcost q') hq
  dsimp [R]
  linarith only [hs, ht]

end

end GoldbachAverageDualWalls

#print axioms GoldbachAverageDualWalls.induced_barycenter
#print axioms GoldbachAverageDualWalls.score_probe
#print axioms GoldbachAverageDualWalls.score_cube
#print axioms GoldbachAverageDualWalls.exists_sample_chamber
#print axioms GoldbachAverageDualWalls.isCompact_chamber
