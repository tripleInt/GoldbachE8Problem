import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Ring

namespace GoldbachAverageArrangement


/-- The coordinate parameters of the intersection of an affine line and a
closed cube. The direction need only have one nonzero coordinate. -/
def cubeTrace {ι : Type*} (base direction : ι → ℝ) (R : ℝ) : Set ℝ :=
  {t | ∀ i, |base i + direction i * t| ≤ R}

theorem cubeTrace_eq_Icc {ι : Type*} (base direction : ι → ℝ) (R : ℝ)
    (hn : ∃ i, direction i ≠ 0) (hne : (cubeTrace base direction R).Nonempty) :
    cubeTrace base direction R =
      Set.Icc (sInf (cubeTrace base direction R)) (sSup (cubeTrace base direction R)) := by
  let S := cubeTrace base direction R
  obtain ⟨i, hi⟩ := hn
  let D := (R + |base i|) / |direction i|
  have habs (t : ℝ) (ht : t ∈ S) : |t| ≤ D := by
    apply (le_div_iff₀ (abs_pos.mpr hi)).mpr
    calc
      |t| * |direction i| = |direction i * t| := by rw [abs_mul, mul_comm]
      _ = |(base i + direction i * t) - base i| := by ring_nf
      _ ≤ |base i + direction i * t| + |base i| := abs_sub _ _
      _ ≤ R + |base i| := add_le_add (ht i) le_rfl
  have hlo : BddBelow S := ⟨-D, fun t ht => (abs_le.mp (habs t ht)).1⟩
  have hhi : BddAbove S := ⟨D, fun t ht => (abs_le.mp (habs t ht)).2⟩
  have hclosed : IsClosed S := by
    have he : S = ⋂ i, {t : ℝ | |base i + direction i * t| ≤ R} := by
      ext t
      simp [S, cubeTrace]
    rw [he]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const.add (continuous_const.mul continuous_id)).abs continuous_const
  have hconnected : Set.OrdConnected S := by
    rw [Set.ordConnected_def]
    intro a ha b hb t ht j
    have ha' := abs_le.mp (ha j)
    have hb' := abs_le.mp (hb j)
    by_cases hd : 0 ≤ direction j
    · have hl := mul_le_mul_of_nonneg_left ht.1 hd
      have hu := mul_le_mul_of_nonneg_left ht.2 hd
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hl := mul_le_mul_of_nonpos_left ht.1 (le_of_not_ge hd)
      have hu := mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge hd)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (subset_Icc_csInf_csSup hlo hhi).antisymm
    (hconnected.out (hclosed.csInf_mem hne hlo) (hclosed.csSup_mem hne hhi))

/-- The endpoint pairs of consecutive pieces on a line, ordered by a linear
coordinate on that line. -/
def consecutiveSegments {α : Type*} [LinearOrder α] (vertices : Finset α) :
    Finset (α × α) :=
  ((vertices.sort).zip (vertices.sort).tail).toFinset

theorem card_consecutiveSegments_le {α : Type*} [LinearOrder α] (vertices : Finset α) :
    (consecutiveSegments vertices).card ≤ vertices.card - 1 := by
  unfold consecutiveSegments
  calc
    _ ≤ ((vertices.sort).zip (vertices.sort).tail).length := List.toFinset_card_le _
    _ ≤ (vertices.sort).tail.length := by rw [List.length_zip]; exact min_le_right _ _
    _ = _ := by rw [List.length_tail, Finset.length_sort]


/-- No vertex of the sorted subdivision lies strictly between the endpoints
of one of its consecutive segments. -/
theorem notMem_of_between_consecutiveSegments {α : Type*} [LinearOrder α]
    (vertices : Finset α) {a b t : α}
    (hab : (a,b) ∈ consecutiveSegments vertices) (hat : a < t) (htb : t < b) :
    t ∉ vertices := by
  let L := vertices.sort
  have he : (a,b) ∈ L.zip L.tail := List.mem_toFinset.mp hab
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp he
  have hi' : i < L.length := by
    rw [List.length_zip] at hi
    omega
  have hi'' : i+1 < L.length := by
    rw [List.length_zip, List.length_tail] at hi
    omega
  have hea : L[i] = a := by
    simpa [List.getElem_zip] using congrArg Prod.fst hei
  have heb : L[i+1] = b := by
    simpa [List.getElem_zip, List.getElem_tail] using congrArg Prod.snd hei
  intro ht
  have ht' : t ∈ L := by simpa [L] using ht
  obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp ht'
  have hp : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hmono k n (hk : k < L.length) (hn : n < L.length) (h : k ≤ n) :
      L[k] ≤ L[n] := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact (List.pairwise_iff_getElem.mp hp) k n hk hn h
    · rfl
  by_cases hji : j ≤ i
  · have hh := hmono j i hj hi' hji
    rw [hea, hej] at hh
    exact (not_lt_of_ge hh) hat
  · have hh := hmono (i+1) j hi'' hj (by omega)
    rw [heb, hej] at hh
    exact (not_lt_of_ge hh) htb

/-- Clipping contributes at most two endpoints. Each other trace contributes
at most one cut, so m traces give at most m segments on each trace. -/
theorem card_clippedTraceSegments_le {α : Type*} [LinearOrder α]
    (cuts boundary : Finset α) (m : ℕ)
    (hm : 0 < m) (hcuts : cuts.card ≤ m - 1) (hboundary : boundary.card ≤ 2) :
    (consecutiveSegments (cuts ∪ boundary)).card ≤ m := by
  have h := card_consecutiveSegments_le (cuts ∪ boundary)
  have hu := Finset.card_union_le cuts boundary
  omega



/-- In an affine coordinate along a trace, retain the unique zero of every
nonconstant restriction of another trace equation. Coincident restrictions
are removed by the nonzero slope condition. -/
def traceCuts {ι α : Type*} [Field α] [DecidableEq α]
    (other : Finset ι) (slope offset : ι → α) : Finset α :=
  (other.filter fun l => slope l ≠ 0).image fun l => -offset l / slope l

theorem mem_traceCuts {ι α : Type*} [Field α] [DecidableEq α]
    (other : Finset ι) (slope offset : ι → α) (t : α) :
    t ∈ traceCuts other slope offset ↔
      ∃ l ∈ other, slope l ≠ 0 ∧ slope l*t + offset l = 0 := by
  simp only [traceCuts, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨l, ⟨hl, hn⟩, rfl⟩
    refine ⟨l, hl, hn, ?_⟩
    rw [mul_comm (slope l), div_mul_cancel₀ _ hn, neg_add_cancel]
  · rintro ⟨l, hl, hn, hz⟩
    refine ⟨l, ⟨hl, hn⟩, (div_eq_iff hn).2 ?_⟩
    linear_combination -hz

theorem card_traceCuts_le {ι α : Type*} [Field α] [DecidableEq α]
    (other : Finset ι) (slope offset : ι → α) :
    (traceCuts other slope offset).card ≤ other.card :=
  Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))


/-- The clipped trace subdivided by the transverse intersections strictly
between its endpoints. Tangent clipping yields one endpoint and no segment. -/
noncomputable def subdividedTrace {ι : Type*} (other : Finset ι)
    (slope offset : ι → ℝ) (lo hi : ℝ) : Finset (ℝ × ℝ) :=
  consecutiveSegments
    (((traceCuts other slope offset).filter fun t => lo < t ∧ t < hi) ∪ {lo, hi})

theorem card_subdividedTrace_le {ι : Type*} (other : Finset ι)
    (slope offset : ι → ℝ) (lo hi : ℝ) :
    (subdividedTrace other slope offset lo hi).card ≤ other.card + 1 := by
  apply card_clippedTraceSegments_le _ _ (other.card + 1) (by omega)
  · have h := Finset.card_le_card (Finset.filter_subset
      (fun t => lo < t ∧ t < hi) (traceCuts other slope offset))
    have hc := card_traceCuts_le other slope offset
    omega
  · exact (Finset.card_insert_le _ _).trans (by simp)

/-- Each support plane contributes at most as many edges as there are
distinct traces times the maximum number of segments on a trace. -/
theorem card_plane_edges_le {ι κ : Type*}
    (traces : Finset ι) (segments : ι → Finset κ) (m : ℕ)
    (htraces : traces.card ≤ m) (hsegments : ∀ l ∈ traces, (segments l).card ≤ m) :
    (traces.sigma segments).card ≤ m^2 := by
  rw [Finset.card_sigma, pow_two]
  calc
    _ ≤ ∑ _l ∈ traces, m := Finset.sum_le_sum hsegments
    _ = traces.card * m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ htraces


/-- An open face in one support hyperplane has at most two adjacent chambers
if all other hyperplane signs are fixed there. -/
theorem card_adjacentSides_le {Cell Index : Type*} (cells : Finset Cell) (active : Index)
    (signs : Cell → Index → Bool) (hinj : Set.InjOn signs (↑cells : Set Cell))
    (hagree : ∀ a ∈ cells, ∀ b ∈ cells, ∀ i, i ≠ active → signs a i = signs b i) :
    cells.card ≤ 2 := by
  classical
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
    (fun c => signs c active) (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb he
      apply hinj ha hb
      funext i
      by_cases hi : i = active
      · simpa [hi] using he
      · exact hagree a ha b hb i hi)
  simpa using h


abbrev PlanarForm := ℝ × ℝ × ℝ

/-- An affine form on coordinates in a support plane. -/
def planarEval (f : PlanarForm) (x : ℝ × ℝ) : ℝ :=
  f.1 * x.1 + f.2.1 * x.2 + f.2.2

/-- Restriction slope along a line orthogonal to the normal of the active trace. -/
def traceSlope (active f : PlanarForm) : ℝ :=
  -f.1 * active.2.1 + f.2.1 * active.1

/-- A second affine form has the same zero line, or is identically zero,
if it vanishes at a point of the active trace and has zero slope along it. -/
lemma planarEval_proportional_of_transverseSlope_eq_zero
    (active f : PlanarForm) (x : ℝ × ℝ) (hactive : active.1 ≠ 0 ∨ active.2.1 ≠ 0)
    (hx : planarEval active x = 0) (hy : planarEval f x = 0)
    (hs : traceSlope active f = 0) :
    ∃ c : ℝ, ∀ z, planarEval f z = c * planarEval active z := by
  by_cases ha : active.1 = 0
  · have hb := hactive.resolve_left (fun h => h ha)
    have hf : f.1 = 0 := by
      unfold traceSlope at hs
      rw [ha, mul_zero, add_zero, neg_mul, neg_eq_zero, mul_eq_zero] at hs
      exact hs.resolve_right hb
    let c := f.2.1 / active.2.1
    have hcb : c * active.2.1 = f.2.1 := div_mul_cancel₀ _ hb
    have hcd : c * active.2.2 = f.2.2 := by
      unfold planarEval at hx hy
      rw [ha, zero_mul, zero_add] at hx
      rw [hf, zero_mul, zero_add] at hy
      linear_combination c * hx - hy - x.2 * hcb
    refine ⟨c, fun z => ?_⟩
    unfold planarEval
    simp only [ha, hf, zero_mul, zero_add]
    linear_combination -z.2 * hcb - hcd
  · let c := f.1 / active.1
    have hca : c * active.1 = f.1 := div_mul_cancel₀ _ ha
    have hcb : c * active.2.1 = f.2.1 := by
      apply mul_right_cancel₀ ha
      unfold traceSlope at hs
      linear_combination active.2.1 * hca - hs
    have hcd : c * active.2.2 = f.2.2 := by
      unfold planarEval at hx hy
      linear_combination c * hx - hy - x.1 * hca - x.2 * hcb
    refine ⟨c, fun z => ?_⟩
    unfold planarEval
    linear_combination -z.1 * hca - z.2 * hcb - hcd

/-- A planar atom away from transverse cuts has only two possible strict
facet sign vectors in its closure. The equations may repeat the active
trace with either orientation. The relative positions of their signs
are forced by the common zero line. -/
theorem card_planarFacetSigns_le {Index : Type*}
    (forms : Index → PlanarForm) (active : Index) (p : ℝ × ℝ)
    (hactive : (forms active).1 ≠ 0 ∨ (forms active).2.1 ≠ 0)
    (hzero : planarEval (forms active) p = 0)
    (hatom : ∀ i, planarEval (forms i) p = 0 → traceSlope (forms active) (forms i) = 0)
    (facets : Finset (Index → Bool))
    (strictWitness : ∀ code ∈ facets,
      ∃ x : ℝ × ℝ, ∀ i, if code i then 0 < planarEval (forms i) x else planarEval (forms i) x < 0)
    (weakAtAtom : ∀ code ∈ facets,
      ∀ i, if code i then 0 ≤ planarEval (forms i) p else planarEval (forms i) p ≤ 0) :
    facets.card ≤ 2 := by
  classical
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
    (fun c : Index → Bool => c active) (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb hab
      obtain ⟨x, hx⟩ := strictWitness a ha
      obtain ⟨y, hy⟩ := strictWitness b hb
      funext i
      by_cases hz : planarEval (forms i) p = 0
      · obtain ⟨k, hk⟩ := planarEval_proportional_of_transverseSlope_eq_zero
          (forms active) (forms i) p hactive hzero hz (hatom i hz)
        have ha' := hx active
        have hb' := hy active
        have hi := hx i
        have hj := hy i
        change a active = b active at hab
        rw [← hab] at hb'
        rw [hk x] at hi
        rw [hk y] at hj
        cases haa : a active <;> cases hai : a i <;> cases hbi : b i <;>
          simp only [haa, hai, hbi, Bool.false_eq_true, ↓reduceIte] at ha' hb' hi hj ⊢
        all_goals
          exfalso
          simp only [mul_pos_iff, mul_neg_iff] at hi hj
          rcases hi with hi | hi <;> rcases hj with hj | hj <;> linarith
      · have ha' := weakAtAtom a ha i
        have hb' := weakAtAtom b hb i
        cases haa : a i <;> cases hbb : b i <;>
          simp only [haa, hbb, Bool.false_eq_true, ↓reduceIte] at ha' hb' ⊢
        all_goals
          exfalso
          apply hz
          linarith)
  simpa using h


/-- Affine coordinate on the active planar trace through p. -/
def planarTracePoint (active : PlanarForm) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (p.1 - active.2.1*t, p.2 + active.1*t)

lemma planarEval_tracePoint (active f : PlanarForm) (p : ℝ × ℝ) (t : ℝ) :
    planarEval f (planarTracePoint active p t) =
      traceSlope active f * t + planarEval f p := by
  unfold planarEval planarTracePoint traceSlope
  ring

/-- Every parameter in the relative interior of a trace atom avoids the cut
parameters. Its possible incident planar cell sign codes therefore number at most two. -/
theorem card_planarFacetSigns_le_of_notMem_cuts {Index : Type*} [Fintype Index]
    (forms : Index → PlanarForm) (active : Index) (p : ℝ × ℝ) (t : ℝ)
    (hactive : (forms active).1 ≠ 0 ∨ (forms active).2.1 ≠ 0)
    (hzero : planarEval (forms active) p = 0)
    (hcut : t ∉ traceCuts Finset.univ (fun i => traceSlope (forms active) (forms i))
      (fun i => planarEval (forms i) p))
    (facets : Finset (Index → Bool))
    (strictWitness : ∀ code ∈ facets,
      ∃ x : ℝ × ℝ, ∀ i, if code i then 0 < planarEval (forms i) x else planarEval (forms i) x < 0)
    (weakAtAtom : ∀ code ∈ facets, ∀ i,
      if code i then 0 ≤ planarEval (forms i) (planarTracePoint (forms active) p t)
      else planarEval (forms i) (planarTracePoint (forms active) p t) ≤ 0) :
    facets.card ≤ 2 := by
  apply card_planarFacetSigns_le forms active _ hactive _ _ facets strictWitness weakAtAtom
  · rw [planarEval_tracePoint, hzero, add_zero]
    have hh : traceSlope (forms active) (forms active) = 0 := by unfold traceSlope; ring
    rw [hh, zero_mul]
  · intro i hi
    by_contra hne
    rw [planarEval_tracePoint] at hi
    exact hcut ((mem_traceCuts _ _ _ _).2 ⟨i, Finset.mem_univ i, hne, hi⟩)


/-- A real arrangement segment produced from the clipped trace subdivision
supports at most two strict planar sign codes. -/
theorem card_planarFacetSigns_le_on_subdividedTrace {Index : Type*} [Fintype Index]
    (forms : Index → PlanarForm) (active : Index) (p : ℝ × ℝ) (lo hi a b t : ℝ)
    (hactive : (forms active).1 ≠ 0 ∨ (forms active).2.1 ≠ 0)
    (hzero : planarEval (forms active) p = 0)
    (hsegment : (a,b) ∈ subdividedTrace Finset.univ
      (fun i => traceSlope (forms active) (forms i)) (fun i => planarEval (forms i) p) lo hi)
    (hat : a < t) (htb : t < b) (hlo : lo < t) (hhi : t < hi)
    (facets : Finset (Index → Bool))
    (strictWitness : ∀ code ∈ facets,
      ∃ x : ℝ × ℝ, ∀ i, if code i then 0 < planarEval (forms i) x else planarEval (forms i) x < 0)
    (weakAtAtom : ∀ code ∈ facets, ∀ i,
      if code i then 0 ≤ planarEval (forms i) (planarTracePoint (forms active) p t)
      else planarEval (forms i) (planarTracePoint (forms active) p t) ≤ 0) :
    facets.card ≤ 2 := by
  apply card_planarFacetSigns_le_of_notMem_cuts forms active p t hactive hzero _
    facets strictWitness weakAtAtom
  intro hc
  exact (notMem_of_between_consecutiveSegments _ hsegment hat htb)
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hlo, hhi⟩))

/-- Count chamber, facet, edge incidences by indexing first by plane, then
trace and segment, then by the planar cells and spatial chambers on their sides. -/
theorem card_chamber_facet_edge_incidence_le
    {Plane Trace Edge Facet Chamber : Type*}
    (planes : Finset Plane)
    (traces : Plane → Finset Trace)
    (segments : Plane → Trace → Finset Edge)
    (facets : Plane → Trace → Edge → Finset Facet)
    (chambers : Plane → Facet → Finset Chamber)
    (m : ℕ)
    (htraces : ∀ p ∈ planes, (traces p).card ≤ m)
    (hsegments : ∀ p ∈ planes, ∀ l ∈ traces p, (segments p l).card ≤ m)
    (hfacets : ∀ p ∈ planes, ∀ l ∈ traces p, ∀ e ∈ segments p l, (facets p l e).card ≤ 2)
    (hchambers : ∀ p ∈ planes, ∀ l ∈ traces p, ∀ e ∈ segments p l,
      ∀ f ∈ facets p l e, (chambers p f).card ≤ 2) :
    (planes.sigma fun p => (traces p).sigma fun l =>
      (segments p l).sigma fun e => (facets p l e).sigma (chambers p)).card ≤
        4 * planes.card * m^2 := by
  simp only [Finset.card_sigma]
  calc
    _ ≤ ∑ _p ∈ planes, (m * (m * (2 * 2))) := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ _l ∈ traces p, (m * (2 * 2)) := by
          apply Finset.sum_le_sum
          intro l hl
          calc
            _ ≤ ∑ _e ∈ segments p l, (2 * 2) := by
              apply Finset.sum_le_sum
              intro e he
              calc
                _ ≤ ∑ _f ∈ facets p l e, 2 := Finset.sum_le_sum (hchambers p hp l hl e he)
                _ = (facets p l e).card * 2 := by simp
                _ ≤ _ := Nat.mul_le_mul_right _ (hfacets p hp l hl e he)
            _ = (segments p l).card * (2 * 2) := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ (hsegments p hp l hl)
        _ = (traces p).card * (m * (2 * 2)) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (htraces p hp)
    _ = _ := by simp [Finset.sum_const, pow_two, mul_comm, mul_left_comm, mul_assoc]

/-- A triangulation in which each tetrahedron is assigned injectively to an
incident chamber, facet and facet edge has the same cubic size bound. -/
theorem card_tetrahedra_le
    {Plane Trace Edge Facet Chamber Tet : Type*}
    [DecidableEq Plane] [DecidableEq Trace] [DecidableEq Edge]
    [DecidableEq Facet] [DecidableEq Chamber]
    (planes : Finset Plane)
    (traces : Plane → Finset Trace)
    (segments : Plane → Trace → Finset Edge)
    (facets : Plane → Trace → Edge → Finset Facet)
    (chambers : Plane → Facet → Finset Chamber)
    (tets : Finset Tet)
    (label : Tet → Σ _ : Plane, Σ _ : Trace, Σ _ : Edge, Σ _ : Facet, Chamber)
    (hlabel : ∀ t ∈ tets, label t ∈ planes.sigma (fun p => (traces p).sigma fun l =>
      (segments p l).sigma fun e => (facets p l e).sigma (chambers p)))
    (hinj : Set.InjOn label (↑tets : Set Tet))
    (htraces : ∀ p ∈ planes, (traces p).card ≤ planes.card-1)
    (hsegments : ∀ p ∈ planes, ∀ l ∈ traces p, (segments p l).card ≤ planes.card-1)
    (hfacets : ∀ p ∈ planes, ∀ l ∈ traces p, ∀ e ∈ segments p l, (facets p l e).card ≤ 2)
    (hchambers : ∀ p ∈ planes, ∀ l ∈ traces p, ∀ e ∈ segments p l,
      ∀ f ∈ facets p l e, (chambers p f).card ≤ 2) :
    tets.card ≤ 4 * planes.card * (planes.card-1)^2 := by
  exact (Finset.card_le_card_of_injOn label hlabel hinj).trans
    (card_chamber_facet_edge_incidence_le planes traces segments facets chambers _
      htraces hsegments hfacets hchambers)

end GoldbachAverageArrangement















