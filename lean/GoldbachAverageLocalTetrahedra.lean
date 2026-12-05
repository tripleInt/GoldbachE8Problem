import GoldbachAverageConingCover
import GoldbachAveragePlaneCoordinates
import Mathlib.Data.Fin.VecNotation

/-! A local cover by tetrahedra indexed by original facet/edge flags. -/

namespace GoldbachAverageLocalTetrahedra

open GoldbachAverageCone GoldbachAverageConingCover GoldbachAveragePlaneCoordinates
open GoldbachAveragePolytopeVertices
open GoldbachAveragePullingRay (region)
open scoped RealInnerProductSpace BigOperators

variable {ι : Type*}

private theorem strict_crossing {A : Set CoeffSpace} (hA : AffineDomain A)
    (f : ι → CoeffSpace → ℝ) (hf : IsAffineScore f)
    {W : Finset ι} {i : ι} {p z : CoeffSpace} (hp : p ∈ A) (hz : z ∈ A)
    (hpi : f i p < 0) (hzi : 0 < f i z)
    (hpW : ∀ j ∈ W, f j p < 0) (hzW : ∀ j ∈ W, f j z ≤ 0) :
    ∃ y ∈ A, f i y = 0 ∧ ∀ j ∈ W, f j y < 0 := by
  let d := f i z-f i p
  let t := -f i p/d
  have hd : 0 < d := by dsimp [d]; linarith
  have ht₀ : 0 < t := div_pos (neg_pos.mpr hpi) hd
  have ht₁ : t < 1 := (div_lt_iff₀ hd).mpr (by dsimp [d]; linarith)
  have ht : t*d = -f i p := div_mul_cancel₀ _ hd.ne'
  refine ⟨(1-t) • p+t • z, hA p hp z hz t, ?_, ?_⟩
  · rw [hf]
    dsimp only [d] at ht
    linarith only [ht]
  · intro j hj
    rw [hf]
    have h1 : 0 < 1-t := sub_pos.mpr ht₁
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h1 (hpW j hj))
      (mul_nonpos_of_nonneg_of_nonpos ht₀.le (hzW j hj))

/-- Strict feasibility in an affine domain gives a second feasible point
provided the affine domain has another point. -/
private theorem strict_point_has_neighbor {A : Set CoeffSpace} (hA : AffineDomain A)
    (W : Finset ι) (f : ι → CoeffSpace → ℝ) (hf : IsAffineScore f)
    {p z : CoeffSpace} (hp : p ∈ A) (hz : z ∈ A) (hne : z ≠ p)
    (hstrict : ∀ i ∈ W, f i p < 0) :
    ∃ y ∈ A ∩ region W f, y ≠ p := by
  classical
  let r (i : ι) := -f i p / (|f i z - f i p|+1)
  have hr (i : ι) (hi : i ∈ W) : 0 < r i :=
    div_pos (neg_pos.mpr (hstrict i hi)) (by positivity)
  obtain ⟨t, ht, htb⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ W, t ≤ r i := by
    by_cases hW : W.Nonempty
    · obtain ⟨i, hi, hle⟩ := Finset.exists_min_image W r hW
      exact ⟨r i, hr i hi, hle⟩
    · exact ⟨1, zero_lt_one, by simp [Finset.not_nonempty_iff_eq_empty.mp hW]⟩
  refine ⟨(1-t) • p+t • z, ⟨hA p hp z hz t, ?_⟩, ?_⟩
  · intro i hi
    rw [hf]
    have hmul := (le_div_iff₀ (by positivity : 0 < |f i z-f i p|+1)).mp (htb i hi)
    have hval := mul_le_mul_of_nonneg_left (le_abs_self (f i z-f i p)) ht.le
    linarith only [hmul, hval, ht]
  · intro he
    have hv : t • (z-p) = (1-t) • p+t • z - p := by module
    rw [he, sub_self] at hv
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left ht.ne'))

theorem first_face_strict_point [DecidableEq ι] (W : Finset ι)
    (n : ι → CoeffSpace) (b : ι → ℝ) {p : CoeffSpace}
    (hstrict : ∀ i ∈ W, signedScore (n i) (b i) p < 0)
    {i : ι} (hi : i ∈ W)
    (hbad : ∃ z ∈ region (W.erase i) (fun i => signedScore (n i) (b i)),
      0 < signedScore (n i) (b i) z) :
    ∃ y ∈ supportingFace (halfspaceIntersection W n b) (n i) (b i),
      ∀ j ∈ W.erase i, signedScore (n j) (b j) y < 0 := by
  let f := fun i => signedScore (n i) (b i)
  obtain ⟨z, hz, hzi⟩ := hbad
  obtain ⟨y, _, hyi, hyW⟩ := strict_crossing (A := Set.univ) (by simp [AffineDomain])
    f (signedScores_are_affine n b) (Set.mem_univ p) (Set.mem_univ z)
    (hstrict i hi) hzi (fun j hj => hstrict j (Finset.mem_of_mem_erase hj)) hz
  refine ⟨y, ⟨?_, hyi⟩, hyW⟩
  intro j hj
  apply sub_nonpos.mp
  by_cases he : j = i
  · subst j
    exact hyi.le
  · exact (hyW j (Finset.mem_erase.mpr ⟨he, hj⟩)).le

private theorem slice_has_other {k : ℕ} {f : Fin k → CoeffSpace}
    (hf : LinearIndependent ℝ f) (p : CoeffSpace) (hl : 0 < 3-k)
    (x : CoeffSpace) :
    ∃ y ∈ normalSlice f p, y ≠ x := by
  let chart := sliceCoordinates hf p
  let a : Fin (3-k) → ℝ := fun _ => 0
  let b : Fin (3-k) → ℝ := fun _ => 1
  have hab : a ≠ b := by
    intro h
    have h' := congrFun h (⟨0, hl⟩ : Fin (3-k))
    exact zero_ne_one h'
  have hneq : (chart a : CoeffSpace) ≠ chart b :=
    fun h => hab (chart.injective (Subtype.ext h))
  by_cases h : (chart a : CoeffSpace) = x
  · exact ⟨_, (chart b).property, fun h' => hneq (h.trans h'.symm)⟩
  · exact ⟨_, (chart a).property, h⟩

/-- A nonempty supporting double slice with independent original normals is
a closed segment whose endpoints are extreme points of the full chamber. -/
theorem doubleSlice_segment {C : Set CoeffSpace} (hcompact : IsCompact C)
    (hconvex : Convex ℝ C) (hfinite : (C.extremePoints ℝ).Finite)
    {n m : CoeffSpace} {b c : ℝ} (hind : LinearIndependent ℝ ![n, m])
    (hn : ∀ x ∈ C, signedScore n b x ≤ 0) (hm : ∀ x ∈ C, signedScore m c x ≤ 0)
    {p : CoeffSpace} (hp : p ∈ C) (hpn : signedScore n b p = 0)
    (hpm : signedScore m c p = 0) :
    ∃ u v : CoeffSpace, u ∈ C.extremePoints ℝ ∧ v ∈ C.extremePoints ℝ ∧
      supportingFace C n b ∩ supportingFace C m c = segment ℝ u v := by
  classical
  let A := supportingFace C n b ∩ supportingFace C m c
  have hAext : IsExtreme ℝ C A :=
    (isExtreme_supportingFace hn).inter (isExtreme_supportingFace hm)
  have hAfin : (A.extremePoints ℝ).Finite := hfinite.subset hAext.extremePoints_subset_extremePoints
  have hcn : IsClosed (signedScore n b ⁻¹' ({0} : Set ℝ)) :=
    isClosed_singleton.preimage (continuous_signedScore n b)
  have hcm : IsClosed (signedScore m c ⁻¹' ({0} : Set ℝ)) :=
    isClosed_singleton.preimage (continuous_signedScore m c)
  have hAcomp : IsCompact A :=
    (hcompact.inter_right hcn).inter_right (hcompact.isClosed.inter hcm)
  have hAcon : Convex ℝ A := by
    intro x hx y hy a d ha hd had
    have hC := hconvex hx.1.1 hy.1.1 ha hd had
    have hN := signedScore_segment n b a d x y had
    have hM := signedScore_segment m c a d x y had
    have hxn : signedScore n b x = 0 := hx.1.2
    have hyn : signedScore n b y = 0 := hy.1.2
    have hxm : signedScore m c x = 0 := hx.2.2
    have hym : signedScore m c y = 0 := hy.2.2
    exact ⟨⟨hC, by simpa [hxn, hyn] using hN⟩, ⟨hC, by simpa [hxm, hym] using hM⟩⟩
  have hHull : convexHull ℝ (A.extremePoints ℝ) = A := by
    have h := closure_convexHull_extremePoints hAcomp hAcon
    rwa [(hAfin.isClosed_convexHull ℝ).closure_eq] at h
  let chart := lineCoordinates hind p
  let F : ℝ →ᵃ[ℝ] CoeffSpace := (normalSlice ![n, m] p).subtype.comp chart.toAffineMap
  have hF : Function.Injective F := fun _ _ he => chart.injective (Subtype.ext he)
  have hslice (x : CoeffSpace) (hx : x ∈ A) : x ∈ normalSlice ![n, m] p := by
    rw [mem_normalSlice_iff]
    intro i
    have hxn : signedScore n b x = 0 := hx.1.2
    have hxm : signedScore m c x = 0 := hx.2.2
    fin_cases i
    · change ⟪n, x⟫ = ⟪n, p⟫
      linarith only [show ⟪n, x⟫ - b = 0 from hxn, show ⟪n, p⟫ - b = 0 from hpn]
    · change ⟪m, x⟫ = ⟪m, p⟫
      linarith only [show ⟪m, x⟫ - c = 0 from hxm, show ⟪m, p⟫ - c = 0 from hpm]
  let B := (hAfin.preimage hF.injOn).toFinset
  have hB (u : ℝ) : u ∈ B ↔ F u ∈ A.extremePoints ℝ := Set.Finite.mem_toFinset _
  have hrep (x : CoeffSpace) (hx : x ∈ A.extremePoints ℝ) : ∃ t ∈ B, F t = x := by
    obtain ⟨t, ht⟩ := chart.surjective ⟨x, hslice x (extremePoints_subset hx)⟩
    have hFx : F t = x := congrArg Subtype.val ht
    exact ⟨t, (hB t).mpr (hFx ▸ hx), hFx⟩
  obtain ⟨x, hx⟩ := hAcomp.extremePoints_nonempty ⟨p, ⟨hp, hpn⟩, ⟨hp, hpm⟩⟩
  obtain ⟨t, ht, _⟩ := hrep x hx
  let hBne : B.Nonempty := ⟨t, ht⟩
  let a := B.min' hBne
  let d := B.max' hBne
  have ha : a ∈ B := Finset.min'_mem _ _
  have hd : d ∈ B := Finset.max'_mem _ _
  have had : a ≤ d := Finset.le_max' _ _ ha
  have hu := (hB a).mp ha
  have hv := (hB d).mp hd
  refine ⟨F a, F d, hAext.extremePoints_subset_extremePoints hu,
    hAext.extremePoints_subset_extremePoints hv, ?_⟩
  change A = segment ℝ (F a) (F d)
  apply Set.Subset.antisymm
  · rw [← hHull]
    apply convexHull_min _ (convex_segment _ _)
    intro x' hx'
    obtain ⟨r, hr, rfl⟩ := hrep x' hx'
    rw [← image_segment, segment_eq_Icc had]
    exact ⟨r, ⟨Finset.min'_le _ _ hr, Finset.le_max' _ _ hr⟩, rfl⟩
  · exact hAcon.segment_subset (extremePoints_subset hu) (extremePoints_subset hv)


private theorem face_region_erase_eq [DecidableEq ι] (W : Finset ι)
    (n : ι → CoeffSpace) (b : ι → ℝ) (i : ι) :
    {x | signedScore (n i) (b i) x = 0} ∩
      region (W.erase i) (fun j => signedScore (n j) (b j)) =
      supportingFace (halfspaceIntersection W n b) (n i) (b i) := by
  ext x
  constructor
  · rintro ⟨hi, hx⟩
    have hi' : signedScore (n i) (b i) x = 0 := hi
    refine ⟨?_, hi'⟩
    intro j hj
    apply sub_nonpos.mp
    by_cases he : j = i
    · subst j
      exact hi'.le
    · exact hx j (Finset.mem_erase.mpr ⟨he, hj⟩)
  · intro hx
    refine ⟨hx.2, ?_⟩
    intro j hj
    exact sub_nonpos.mpr (hx.1 j (Finset.mem_of_mem_erase hj))

/-- One specified apex per chamber and facet, one endpoint pair per original
facet/edge flag, and a convex-combination cover by those quadruples. -/
structure LocalCover [DecidableEq ι] (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ) where
  facets : Finset ι
  edges : ι → Finset ι
  apex : CoeffSpace
  facetApex : ι → CoeffSpace
  endpoint₀ : ι → ι → CoeffSpace
  endpoint₁ : ι → ι → CoeffSpace
  facets_subset : facets ⊆ S
  edges_subset : ∀ i ∈ facets, edges i ⊆ facets.erase i
  facets_define_chamber : halfspaceIntersection facets n b = halfspaceIntersection S n b
  facet_strict : ∀ i ∈ facets,
    ∃ x ∈ supportingFace (halfspaceIntersection S n b) (n i) (b i),
      ∀ j ∈ facets.erase i, signedScore (n j) (b j) x < 0
  facet_indispensable : ∀ i ∈ facets,
    ∃ x ∈ region (facets.erase i) (fun j => signedScore (n j) (b j)), 0 < signedScore (n i) (b i) x
  edges_define_facet : ∀ i ∈ facets, {x | signedScore (n i) (b i) x = 0} ∩
    region (edges i) (fun j => signedScore (n j) (b j)) =
      supportingFace (halfspaceIntersection S n b) (n i) (b i)
  edge_indispensable : ∀ i ∈ facets, ∀ j ∈ edges i,
    ∃ x ∈ {x | signedScore (n i) (b i) x = 0} ∩
      region ((edges i).erase j) (fun k => signedScore (n k) (b k)), 0 < signedScore (n j) (b j) x
  pair_independent : ∀ i ∈ facets, ∀ j ∈ edges i, LinearIndependent ℝ ![n i, n j]
  edge_segment : ∀ i ∈ facets, ∀ j ∈ edges i,
    supportingFace (halfspaceIntersection S n b) (n i) (b i) ∩
      supportingFace (halfspaceIntersection S n b) (n j) (b j) =
        segment ℝ (endpoint₀ i j) (endpoint₁ i j)
  edge_nondegenerate : ∀ i ∈ facets, ∀ j ∈ edges i, endpoint₀ i j ≠ endpoint₁ i j
  vertices_extreme : ∀ i ∈ facets, ∀ j ∈ edges i, ∀ k : Fin 4,
    ![apex, facetApex i, endpoint₀ i j, endpoint₁ i j] k ∈
      (halfspaceIntersection S n b).extremePoints ℝ
  covers : ∀ x ∈ halfspaceIntersection S n b,
    ∃ i ∈ facets, ∃ j ∈ edges i, ∃ w : Fin 4 → ℝ,
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∑ k, w k • ![apex, facetApex i, endpoint₀ i j, endpoint₁ i j] k = x)

theorem exists_localCover [DecidableEq ι] (S : Finset ι) (n : ι → CoeffSpace) (b : ι → ℝ)
    (hcompact : IsCompact (halfspaceIntersection S n b))
    {p₀ : CoeffSpace} (hp₀ : ∀ i ∈ S, signedScore (n i) (b i) p₀ < 0) :
    Nonempty (LocalCover S n b) := by
  classical
  let C := halfspaceIntersection S n b
  let f := fun i => signedScore (n i) (b i)
  let D (i : ι) : Set CoeffSpace := {x | f i x = 0}
  let A (i : ι) := supportingFace C (n i) (b i)
  have hC (i : ι) (hi : i ∈ S) (x : CoeffSpace) (hx : x ∈ C) : f i x ≤ 0 :=
    sub_nonpos.mpr (hx i hi)
  have hpC : p₀ ∈ C := fun i hi => sub_nonpos.mp (hp₀ i hi).le
  have hAff := signedScores_are_affine n b
  have hD i : AffineDomain (D i) := affineDomain_signedScore_zero (n i) (b i)
  have hUniv : AffineDomain (Set.univ : Set CoeffSpace) := by simp [AffineDomain]
  obtain ⟨U, hUS, hUe, hUb⟩ := GoldbachAveragePullingRay.exists_indispensable_walls S f
  have hUeq : halfspaceIntersection U n b = C := by
    rw [← region_signedScore_eq, hUe, region_signedScore_eq]
  have hUfull : Set.univ ∩ region U f = C := by rw [Set.univ_inter, region_signedScore_eq, hUeq]
  have hAe i : D i ∩ region (U.erase i) f = A i := by
    rw [face_region_erase_eq, hUeq]
  obtain ⟨p, hp⟩ := hcompact.extremePoints_nonempty ⟨p₀, hpC⟩
  have hp' : p ∈ C := extremePoints_subset hp
  have hCother (x : CoeffSpace) : ∃ y ∈ C, y ≠ x := by
    by_cases he : p₀ = x
    · obtain ⟨z, hz⟩ := exists_ne p₀
      obtain ⟨y, hy, hn⟩ := strict_point_has_neighbor hUniv S f hAff
        (Set.mem_univ p₀) (Set.mem_univ z) hz hp₀
      have hyC : y ∈ C := by
        have hs : region S f = C := region_signedScore_eq S n b
        exact hs ▸ hy.2
      exact ⟨y, hyC, by rwa [← he]⟩
    · exact ⟨p₀, hpC, he⟩
  have hfacet (i : ι) :
      ∃ (q a : CoeffSpace) (V : Finset ι), i ∈ U →
        q ∈ (A i).extremePoints ℝ ∧ a ∈ A i ∧
        (∀ j ∈ U.erase i, f j a < 0) ∧
        (∀ x : CoeffSpace, ∃ y ∈ A i, y ≠ x) ∧
        V ⊆ U.erase i ∧ D i ∩ region V f = A i ∧
        (∀ j ∈ V, ∃ z ∈ D i ∩ region (V.erase j) f, 0 < f j z) := by
    by_cases hi : i ∈ U
    · obtain ⟨a, ha, has⟩ := first_face_strict_point U n b (fun i hi => hp₀ i (hUS hi)) hi (hUb i hi)
      rw [hUeq] at ha
      have hain : a ∈ A i := ha
      obtain ⟨q, _, hq, _⟩ := exists_supportingFace_candidate hcompact (hC i (hUS hi)) ⟨a, hain⟩
      have hn : n i ≠ 0 := by
        intro hzero
        have h := hp₀ i (hUS hi)
        have h' : signedScore (n i) (b i) a = 0 := hain.2
        rw [hzero] at h h'
        simp only [signedScore, inner_zero_left, zero_sub] at h h'
        linarith only [h, h']
      obtain ⟨z, hz, hza⟩ := slice_has_other (singleNormal_independent hn) a (by decide) a
      have hzD : z ∈ D i := by
        have hz0 := (mem_normalSlice_iff _ _ _).mp hz 0
        change ⟪n i, z⟫ = ⟪n i, a⟫ at hz0
        change f i z = 0
        have ha0 : f i a = 0 := hain.2
        simpa only [f, signedScore, hz0] using ha0
      obtain ⟨a', ha', haa'⟩ := strict_point_has_neighbor (hD i) (U.erase i) f hAff
        (show a ∈ D i from hain.2) hzD hza has
      rw [hAe] at ha'
      obtain ⟨V, hVs, hVe, hVb⟩ := exists_relative_support (D i) (U.erase i) f
      refine ⟨q, a, V, fun _ => ⟨hq, hain, has, ?_, hVs, (hVe.trans (hAe i)), hVb⟩⟩
      intro x
      by_cases he : a = x
      · exact ⟨a', ha', by rwa [← he]⟩
      · exact ⟨a, hain, he⟩
    · exact ⟨p, p, ∅, fun h => (hi h).elim⟩
  choose q a V hV using hfacet
  have hCfinite : (C.extremePoints ℝ).Finite :=
    (vertexCandidates S n b).finite_toSet.subset (extremePoints_subset_vertexCandidates S n b)
  have hedges (i j : ι) :
      ∃ u v : CoeffSpace, i ∈ U → j ∈ V i →
        LinearIndependent ℝ ![n i, n j] ∧
        u ∈ C.extremePoints ℝ ∧ v ∈ C.extremePoints ℝ ∧ u ≠ v ∧
        A i ∩ A j = segment ℝ u v := by
    by_cases hi : i ∈ U
    · by_cases hj : j ∈ V i
      · obtain ⟨hq, ha, has, _, hVs, hVe, hVb⟩ := hV i hi
        obtain ⟨z, hz, hzf⟩ := hVb j hj
        have hjS : j ∈ S := hUS (Finset.mem_of_mem_erase (hVs hj))
        obtain ⟨y, hyD, hyj, hyV⟩ := strict_crossing (hD i) f hAff
          (show a i ∈ D i from ha.2) hz.1 (has j (hVs hj)) hzf
          (fun k hk => has k (hVs (Finset.mem_of_mem_erase hk))) hz.2
        have hyV' : y ∈ region (V i) f := by
          intro k hk
          by_cases he : k = j
          · subst k
            exact hyj.le
          · exact (hyV k (Finset.mem_erase.mpr ⟨he, hk⟩)).le
        have hyA : y ∈ A i := hVe ▸ ⟨hyD, hyV'⟩
        have hy0 : f i y = 0 := hyD
        have hind : LinearIndependent ℝ ![n i, n j] :=
          independent_normals_of_two_ray_hits (hp₀ i (hUS hi))
            (show f i (a i) = 0 from ha.2) (show f i (a i) = 0 from ha.2) hy0
            (has j (hVs hj)) hyj
        obtain ⟨u, v, hu, hv, hseg⟩ := doubleSlice_segment hcompact
          (convex_halfspaceIntersection S n b) hCfinite hind (hC i (hUS hi)) (hC j hjS)
          (show y ∈ C from hyA.1) hy0 hyj
        let DD := D i ∩ D j
        have hDD : AffineDomain DD := fun x hx y hy t =>
          ⟨hD i x hx.1 y hy.1 t, hD j x hx.2 y hy.2 t⟩
        obtain ⟨z', hz', hzy⟩ := slice_has_other hind y (by decide) y
        have hzDD : z' ∈ DD := by
          have hv := (mem_normalSlice_iff _ _ _).mp hz'
          have hi' : ⟪n i, z'⟫ = ⟪n i, y⟫ := hv 0
          have hj' : ⟪n j, z'⟫ = ⟪n j, y⟫ := hv 1
          constructor
          · change f i z' = 0
            simpa only [f, signedScore, hi'] using hy0
          · change f j z' = 0
            simpa only [f, signedScore, hj'] using hyj
        obtain ⟨y', hy', hy'ne⟩ := strict_point_has_neighbor hDD ((V i).erase j) f hAff
          (show y ∈ DD from ⟨hyD, hyj⟩) hzDD hzy hyV
        have hy'j : f j y' = 0 := hy'.1.2
        have hy'V : y' ∈ region (V i) f := by
          intro k hk
          by_cases he : k = j
          · subst k
            exact hy'j.le
          · exact hy'.2 k (Finset.mem_erase.mpr ⟨he, hk⟩)
        have hy'A : y' ∈ A i := hVe ▸ ⟨hy'.1.1, hy'V⟩
        have hune : u ≠ v := by
          intro huv
          have h1 : y ∈ segment ℝ u v := hseg ▸ ⟨hyA, ⟨hyA.1, hyj⟩⟩
          have h2 : y' ∈ segment ℝ u v := hseg ▸ ⟨hy'A, ⟨hy'A.1, hy'j⟩⟩
          simp [huv] at h1 h2
          exact hy'ne (h2.trans h1.symm)
        exact ⟨u, v, fun _ _ => ⟨hind, hu, hv, hune, hseg⟩⟩
      · exact ⟨p, p, fun _ h => (hj h).elim⟩
    · exact ⟨p, p, fun h => (hi h).elim⟩
  choose u v huv using hedges
  refine ⟨⟨U, V, p, q, u, v, hUS, ?_, hUeq, ?_, hUb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i hi => (hV i hi).2.2.2.2.1
  · exact fun i hi => ⟨a i, (hV i hi).2.1, (hV i hi).2.2.1⟩
  · exact fun i hi => (hV i hi).2.2.2.2.2.1
  · exact fun i hi => (hV i hi).2.2.2.2.2.2
  · exact fun i hi j hj => (huv i j hi hj).1
  · exact fun i hi j hj => (huv i j hi hj).2.2.2.2
  · exact fun i hi j hj => (huv i j hi hj).2.2.2.1
  · intro i hi j hj k
    have hq : q i ∈ C.extremePoints ℝ :=
      extremePoints_supportingFace_subset (hC i (hUS hi)) (hV i hi).1
    have hu := (huv i j hi hj).2.1
    have hv := (huv i j hi hj).2.2.1
    fin_cases k <;> assumption
  · intro x hx
    have hfirst (w : CoeffSpace) (hw : w ∈ C) (hne : w ≠ p) :
        ∃ i ∈ U, ∃ y ∈ A i, ∃ t ∈ Set.Icc (0 : ℝ) 1, w = (1-t) • p+t • y := by
      have hb : Bornology.IsBounded (Set.univ ∩ region U f) := by rw [hUfull]; exact hcompact.isBounded
      obtain ⟨i, y, t, hi, hy, _, hiy, ht₀, ht₁, hwt⟩ :=
        ray_to_wall Set.univ hUniv U f hAff (by rwa [hUfull]) (by rwa [hUfull])
          (ray_escapes_bounded hb hne)
      have hyC : y ∈ C := hUfull ▸ hy
      exact ⟨i, hi, y, ⟨hyC, hiy⟩, t, ⟨ht₀, ht₁⟩, hwt⟩
    have hfirst' : ∃ i ∈ U, ∃ y ∈ A i, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = (1-t) • p+t • y := by
      by_cases he : x = p
      · obtain ⟨w, hw, hwp⟩ := hCother p
        obtain ⟨i, hi, y, hy, _, _, _⟩ := hfirst w hw hwp
        exact ⟨i, hi, y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simpa using he⟩
      · exact hfirst x hx he
    obtain ⟨i, hi, y, hy, t, ht, hxform⟩ := hfirst'
    obtain ⟨hq, _, _, hAother, _, hVe, _⟩ := hV i hi
    have hq' : q i ∈ A i := extremePoints_subset hq
    have hsecond (w : CoeffSpace) (hw : w ∈ A i) (hne : w ≠ q i) :
        ∃ j ∈ V i, ∃ z ∈ A i ∩ A j, ∃ s ∈ Set.Icc (0 : ℝ) 1,
          w = (1-s) • q i+s • z := by
      have hb : Bornology.IsBounded (D i ∩ region (V i) f) := by
        rw [hVe]
        exact hcompact.isBounded.subset Set.inter_subset_left
      obtain ⟨j, z, s, hj, hz, _, hwall, hs₀, hs₁, hwt⟩ :=
        ray_to_wall (D i) (hD i) (V i) f hAff (by rwa [hVe]) (by rwa [hVe])
          (ray_escapes_bounded hb hne)
      have hzA : z ∈ A i := hVe ▸ hz
      exact ⟨j, hj, z, ⟨hzA, ⟨hzA.1, hwall⟩⟩, s, ⟨hs₀, hs₁⟩, hwt⟩
    have hsecond' : ∃ j ∈ V i, ∃ z ∈ A i ∩ A j, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        y = (1-s) • q i+s • z := by
      by_cases he : y = q i
      · obtain ⟨w, hw, hwq⟩ := hAother (q i)
        obtain ⟨j, hj, z, hz, _, _, _⟩ := hsecond w hw hwq
        exact ⟨j, hj, z, hz, 0, ⟨le_rfl, zero_le_one⟩, by simpa using he⟩
      · exact hsecond y hy he
    obtain ⟨j, hj, z, hz, s, hs, hyform⟩ := hsecond'
    rw [(huv i j hi hj).2.2.2.2, segment_eq_image_lineMap] at hz
    obtain ⟨r, hr, hzform⟩ := hz
    rw [AffineMap.lineMap_apply_module] at hzform
    obtain ⟨ha, hb, hc, hd, hsum, hx'⟩ :=
      coning_segment_weights ht hs hr hxform hyform hzform.symm
    refine ⟨i, hi, j, hj, ![1-t, t*(1-s), t*s*(1-r), t*s*r], ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> assumption
    · rw [Fin.sum_univ_four]
      exact hsum
    · rw [Fin.sum_univ_four]
      exact hx'.symm


theorem LocalCover.region_facets_eq [DecidableEq ι] {S : Finset ι}
    {n : ι → CoeffSpace} {b : ι → ℝ} (L : LocalCover S n b) :
    region L.facets (fun i => signedScore (n i) (b i)) = region S (fun i => signedScore (n i) (b i)) := by
  rw [region_signedScore_eq, region_signedScore_eq, L.facets_define_chamber]

/-- The finite cover as a set of vertex quadruples, allowing repetitions. -/
noncomputable def LocalCover.tetrahedra [DecidableEq ι] {S : Finset ι}
    {n : ι → CoeffSpace} {b : ι → ℝ} (L : LocalCover S n b) : Finset (Fin 4 → CoeffSpace) := by
  classical
  exact (L.facets.sigma L.edges).image fun ij =>
    ![L.apex, L.facetApex ij.1, L.endpoint₀ ij.1 ij.2, L.endpoint₁ ij.1 ij.2]

theorem LocalCover.card_tetrahedra_le [DecidableEq ι] {S : Finset ι}
    {n : ι → CoeffSpace} {b : ι → ℝ} (L : LocalCover S n b) :
    L.tetrahedra.card ≤ ∑ i ∈ L.facets, (L.edges i).card := by
  classical
  unfold tetrahedra
  exact Finset.card_image_le.trans (Finset.card_sigma _ _).le

theorem LocalCover.tetrahedra_extreme [DecidableEq ι] {S : Finset ι}
    {n : ι → CoeffSpace} {b : ι → ℝ} (L : LocalCover S n b)
    {v : Fin 4 → CoeffSpace} (hv : v ∈ L.tetrahedra) :
    ∀ k : Fin 4, v k ∈ (halfspaceIntersection S n b).extremePoints ℝ := by
  classical
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hij
  exact L.vertices_extreme i hi j hj

theorem LocalCover.tetrahedra_cover [DecidableEq ι] {S : Finset ι}
    {n : ι → CoeffSpace} {b : ι → ℝ} (L : LocalCover S n b)
    {x : CoeffSpace} (hx : x ∈ halfspaceIntersection S n b) :
    ∃ v ∈ L.tetrahedra, ∃ w : Fin 4 → ℝ, (∀ k, 0 ≤ w k) ∧
      (∑ k, w k = 1) ∧ ∑ k, w k • v k = x := by
  classical
  obtain ⟨i, hi, j, hj, w, hn, hs, hsum⟩ := L.covers x hx
  refine ⟨_, Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩, rfl⟩, w, hn, hs, hsum⟩

end GoldbachAverageLocalTetrahedra
