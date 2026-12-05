import GoldbachAverageChamberConvexHull

namespace GoldbachAveragePolytopeVertices

open scoped RealInnerProductSpace

variable {ι : Type*}

/-- All chambers use the same candidate set. Reversing a halfspace changes
the sign of both sides of its equation and does not change the underlying plane. -/
theorem extremePoints_signed_subset_vertexCandidates {S W : Finset ι} (hSW : S ⊆ W)
    (n : ι → CoeffSpace) (b s : ι → ℝ) (hs : ∀ i ∈ S, s i ≠ 0) :
    (halfspaceIntersection S (fun i => s i • n i) (fun i => s i * b i)).extremePoints ℝ ⊆
      (vertexCandidates W n b : Set CoeffSpace) := by
  classical
  intro x hx
  obtain ⟨j, hj, _, huniq⟩ := extremePoint_unique_active_triple hx
  have hplane (y : CoeffSpace) (k : Fin 3) :
      ⟪s (j k) • n (j k), y⟫ = s (j k) * b (j k) ↔ ⟪n (j k), y⟫ = b (j k) := by
    rw [real_inner_smul_left]
    exact ⟨mul_left_cancel₀ (hs (j k) (hj k)), congrArg (s (j k) * ·)⟩
  have H (y : CoeffSpace) : (∀ k, ⟪n (j k), y⟫ = b (j k)) ↔ y = x := by
    rw [← huniq y]
    exact forall_congr' fun k => (hplane y k).symm
  have h : ∃! y : CoeffSpace, ∀ k, ⟪n (j k), y⟫ = b (j k) :=
    ⟨x, (H x).mpr rfl, fun y hy => (H y).mp hy⟩
  change x ∈ vertexCandidates W n b
  unfold vertexCandidates
  apply Finset.mem_image.mpr
  refine ⟨fun k => ⟨j k, hSW (hj k)⟩, Finset.mem_univ _, ?_⟩
  dsimp only
  rw [dite_eq_left h]
  exact (H _).mp (Classical.choose_spec h).1

end GoldbachAveragePolytopeVertices

#print axioms GoldbachAveragePolytopeVertices.extremePoints_signed_subset_vertexCandidates
