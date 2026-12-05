import GoldbachAveragePolytopeVertices
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Affine coordinates for sections defined by independent normal equations. -/

namespace GoldbachAveragePlaneCoordinates

open GoldbachAveragePolytopeVertices
open scoped BigOperators RealInnerProductSpace

noncomputable def normalMap {k : ℕ} (n : Fin k → CoeffSpace) :
    CoeffSpace →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 (fun i => ⟪n i, x⟫)
  map_add' x y := by
    ext i
    exact inner_add_right (n i) x y
  map_smul' c x := by
    ext i
    exact real_inner_smul_right (n i) x c

@[simp] theorem normalMap_apply {k : ℕ} (n : Fin k → CoeffSpace) (x : CoeffSpace)
    (i : Fin k) : normalMap n x i = ⟪n i, x⟫ := rfl

private theorem inner_normalMap {k : ℕ} (n : Fin k → CoeffSpace)
    (y : EuclideanSpace ℝ (Fin k)) (x : CoeffSpace) :
    ⟪y, normalMap n x⟫ = ∑ i, y i * ⟪n i, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem normalMap_surjective {k : ℕ} {n : Fin k → CoeffSpace}
    (hn : LinearIndependent ℝ n) : Function.Surjective (normalMap n) := by
  rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  let u : CoeffSpace := ∑ i, y i • n i
  have hinner : ⟪u, u⟫ = 0 := by
    have h := Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self (normalMap n) u) hy
    rw [inner_normalMap] at h
    simpa only [u, sum_inner, real_inner_smul_left] using h
  have hcoord := (Fintype.linearIndependent_iff.mp hn) (fun i => y i) (inner_self_eq_zero.mp hinner)
  ext i
  exact hcoord i

theorem finrank_ker_normalMap {k : ℕ} {n : Fin k → CoeffSpace}
    (hn : LinearIndependent ℝ n) : Module.finrank ℝ (normalMap n).ker = 3 - k := by
  have hr := (normalMap n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (normalMap_surjective hn), finrank_top,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hr
  omega

noncomputable abbrev normalSlice {k : ℕ} (n : Fin k → CoeffSpace) (p : CoeffSpace) :
    AffineSubspace ℝ CoeffSpace := AffineSubspace.mk' p (normalMap n).ker

theorem mem_normalSlice_iff {k : ℕ} (n : Fin k → CoeffSpace) (p x : CoeffSpace) :
    x ∈ normalSlice n p ↔ ∀ i, ⟪n i, x⟫ = ⟪n i, p⟫ := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
  constructor
  · intro h i
    exact congrArg (fun y : EuclideanSpace ℝ (Fin k) => y i) h
  · intro h
    ext i
    exact h i

theorem normalSlice_eq_equations {k : ℕ} (n : Fin k → CoeffSpace)
    (b : Fin k → ℝ) {p : CoeffSpace} (hp : ∀ i, ⟪n i, p⟫ = b i) :
    (normalSlice n p : Set CoeffSpace) = {x | ∀ i, ⟪n i, x⟫ = b i} := by
  ext x
  simp only [SetLike.mem_coe, mem_normalSlice_iff, Set.mem_ofPred_eq, hp]

/-- Affine coordinates on the original normal equations through the point p. -/
noncomputable def sliceCoordinates {k : ℕ} {n : Fin k → CoeffSpace}
    (hn : LinearIndependent ℝ n) (p : CoeffSpace) :
    (Fin (3 - k) → ℝ) ≃ᵃ[ℝ] ↥(normalSlice n p) := by
  let e : (Fin (3 - k) → ℝ) ≃ₗ[ℝ] ↥(normalSlice n p).direction :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_fin_fun, AffineSubspace.direction_mk', finrank_ker_normalMap hn])
  exact e.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ ⟨p, AffineSubspace.self_mem_mk' _ _⟩)

def singleNormal (n : CoeffSpace) : Fin 1 → CoeffSpace := fun _ => n

theorem singleNormal_independent {n : CoeffSpace} (hn : n ≠ 0) :
    LinearIndependent ℝ (singleNormal n) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  rw [Fin.sum_univ_one] at hw
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  exact (smul_eq_zero.mp hw).resolve_right hn

/-- A single nontrivial plane has two real coordinates. -/
noncomputable def planeCoordinates {n : CoeffSpace} (hn : n ≠ 0) (p : CoeffSpace) :
    (Fin 2 → ℝ) ≃ᵃ[ℝ] ↥(normalSlice (singleNormal n) p) :=
  sliceCoordinates (singleNormal_independent hn) p

/-- The intersection of two independent normal equations is an affine real line. -/
noncomputable def lineCoordinates {n : Fin 2 → CoeffSpace}
    (hn : LinearIndependent ℝ n) (p : CoeffSpace) :
    ℝ ≃ᵃ[ℝ] ↥(normalSlice n p) :=
  ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toAffineEquiv).trans (sliceCoordinates hn p)

/-- Composing an affine chart with the inclusion gives an affine map into
ambient coefficient coordinates, so generic line-map lemmas apply directly. -/
noncomputable def ambientParameterization {k : ℕ} {n : Fin k → CoeffSpace}
    (hn : LinearIndependent ℝ n) (p : CoeffSpace) :
    (Fin (3 - k) → ℝ) →ᵃ[ℝ] CoeffSpace :=
  (normalSlice n p).subtype.comp (sliceCoordinates hn p).toAffineMap

theorem ambientParameterization_range {k : ℕ} {n : Fin k → CoeffSpace}
    (hn : LinearIndependent ℝ n) (p : CoeffSpace) :
    Set.range (ambientParameterization hn p) = (normalSlice n p : Set CoeffSpace) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact (sliceCoordinates hn p u).property
  · intro hx
    obtain ⟨u, hu⟩ := (sliceCoordinates hn p).surjective ⟨x, hx⟩
    exact ⟨u, congrArg Subtype.val hu⟩

theorem ambientParameterization_lineMap {k : ℕ} {n : Fin k → CoeffSpace}
    (hn : LinearIndependent ℝ n) (p : CoeffSpace) (u v : Fin (3 - k) → ℝ) (t : ℝ) :
    ambientParameterization hn p (AffineMap.lineMap u v t) =
      AffineMap.lineMap (ambientParameterization hn p u) (ambientParameterization hn p v) t :=
  (ambientParameterization hn p).apply_lineMap u v t

/-- The restriction of any original score to any affine planar chart is
represented by these three coefficients, including its constant term. -/
noncomputable def planarTraceCoefficients (f : (Fin 2 → ℝ) →ᵃ[ℝ] CoeffSpace)
    (m : CoeffSpace) (b : ℝ) : ℝ × ℝ × ℝ :=
  (⟪m, f.linear (Pi.single 0 1)⟫, ⟪m, f.linear (Pi.single 1 1)⟫, ⟪m, f 0⟫ - b)

theorem planarTraceCoefficients_eval (f : (Fin 2 → ℝ) →ᵃ[ℝ] CoeffSpace)
    (m : CoeffSpace) (b : ℝ) (u : Fin 2 → ℝ) :
    let q := planarTraceCoefficients f m b
    ⟪m, f u⟫ - b = q.1 * u 0 + q.2.1 * u 1 + q.2.2 := by
  have hf : f u = f.linear u + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd (0 : Fin 2 → ℝ) u
  have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply]
  dsimp only [planarTraceCoefficients]
  rw [hf, inner_add_right]
  conv_lhs => rw [hu, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

end GoldbachAveragePlaneCoordinates
