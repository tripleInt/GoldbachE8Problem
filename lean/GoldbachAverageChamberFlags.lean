import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import GoldbachAverageCone
import GoldbachAverageBoundary
import GoldbachAverageArrangement

namespace GoldbachAverageChamberFlags

open GoldbachAverageArrangement

abbrev PlanarPoint := ℝ × ℝ

/-- The plane signs that remain after omitting identically zero restrictions. -/
abbrev Retained {ι : Type*} (forms : ι → PlanarForm) :=
  {i : ι // forms i ≠ (0, 0, 0)}

/-- Spatial codes use true on a negative score. The planar count uses true
on a positive score, so pass to the opposite sign on retained labels. -/
def facetCode {ι : Type*} (forms : ι → PlanarForm) (s : ι → Bool) :
    Retained forms → Bool :=
  fun i => !s i.val

def Strict {ι E : Type*} (score : ι → E → ℝ) (s : ι → Bool) (x : E) : Prop :=
  ∀ i, if s i then score i x < 0 else 0 < score i x

def Weak {ι E : Type*} (score : ι → E → ℝ) (s : ι → Bool) (x : E) : Prop :=
  ∀ i, if s i then score i x ≤ 0 else 0 ≤ score i x

/-- Every chamber code on the finite original wall set is realized strictly. -/
noncomputable def strictChambers {ι E : Type*} [Fintype ι] (score : ι → E → ℝ) :
    Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter fun s => ∃ x, Strict score s x

theorem mem_strictChambers {ι E : Type*} [Fintype ι] (score : ι → E → ℝ) (s : ι → Bool) :
    s ∈ strictChambers score ↔ ∃ x, Strict score s x := by
  classical
  simp [strictChambers]

/-- An actual spatial chamber has a well-defined facet projection when the
facet has a witness strict on every retained equation. At an atom it also
satisfies all original weak inequalities. -/
noncomputable def chambersAtAtom {ι E : Type*} [Fintype ι]
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (chart : PlanarPoint → E)
    (atom : PlanarPoint) : Finset (ι → Bool) := by
  classical
  exact (strictChambers score).filter fun s =>
    (∃ p : PlanarPoint, ∀ i : Retained forms,
      if s i.val then score i.val (chart p) < 0 else 0 < score i.val (chart p)) ∧
    Weak score s (chart atom)

theorem mem_chambersAtAtom {ι E : Type*} [Fintype ι]
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (chart : PlanarPoint → E)
    (atom : PlanarPoint) (s : ι → Bool) :
    s ∈ chambersAtAtom score forms chart atom ↔
      (∃ x, Strict score s x) ∧
      (∃ p : PlanarPoint, ∀ i : Retained forms,
        if s i.val then score i.val (chart p) < 0 else 0 < score i.val (chart p)) ∧
      Weak score s (chart atom) := by
  classical
  simp [chambersAtAtom, mem_strictChambers]

/-- The facet code and the side of the active support determine a strict
spatial chamber. An omitted equation must define the same support plane,
up to a nonzero scale, as the active equation. -/
theorem chamberCode_eq_of_facetCode_eq_of_side_eq {ι E : Type*}
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (active : ι)
    (hzero : ∀ i, forms i = (0, 0, 0) → ∃ k : ℝ, k ≠ 0 ∧ ∀ x, score i x = k*score active x)
    {a b : ι → Bool} {x y : E} (ha : Strict score a x) (hb : Strict score b y)
    (hfacet : facetCode forms a = facetCode forms b) (hside : a active = b active) :
    a = b := by
  funext i
  by_cases hz : forms i = (0, 0, 0)
  · obtain ⟨k, _, hk⟩ := hzero i hz
    have hxa := ha active
    have hya := hb active
    have hxi := ha i
    have hyi := hb i
    rw [← hside] at hya
    rw [hk x] at hxi
    rw [hk y] at hyi
    cases hsa : a active <;> cases hoi : a i <;> cases hoj : b i <;>
      simp only [hsa, hoi, hoj, Bool.false_eq_true, ↓reduceIte] at hxa hya hxi hyi ⊢
    all_goals
      exfalso
      simp only [mul_pos_iff, mul_neg_iff] at hxi hyi
      rcases hxi with hxi | hxi <;> rcases hyi with hyi | hyi <;> linarith
  · have hs := congrFun hfacet ⟨i, hz⟩
    simpa [facetCode] using congrArg Bool.not hs

/-- If the support planes are geometrically distinct, only the active
equation may be identically zero in its plane chart. -/
theorem zero_chart_scaled_of_only_active {ι E : Type*} (score : ι → E → ℝ)
    (forms : ι → PlanarForm) (active : ι)
    (h : ∀ i, forms i = (0, 0, 0) → i = active) :
    ∀ i, forms i = (0, 0, 0) → ∃ k : ℝ, k ≠ 0 ∧ ∀ x, score i x = k*score active x := by
  intro i hi
  have he := h i hi
  subst i
  exact ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩

/-- An actual facet has at most two strict spatial chamber codes above it,
one on each side of the active support plane. -/
theorem card_spatialChambers_with_facetCode_le {ι E : Type*}
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (active : ι)
    (codes : Finset (ι → Bool)) (givenFacet : Retained forms → Bool)
    (hzero : ∀ i, forms i = (0, 0, 0) → ∃ k : ℝ, k ≠ 0 ∧ ∀ x, score i x = k*score active x)
    (hstrict : ∀ s ∈ codes, ∃ x, Strict score s x)
    (hfacet : ∀ s ∈ codes, facetCode forms s = givenFacet) :
    codes.card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
    (fun s : ι → Bool => s active) (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb hs
      obtain ⟨x, hx⟩ := hstrict a ha
      obtain ⟨y, hy⟩ := hstrict b hb
      exact chamberCode_eq_of_facetCode_eq_of_side_eq score forms active hzero hx hy
        ((hfacet a ha).trans (hfacet b hb).symm) hs)
  simpa using h


/-- All planar equations that are not identically zero in the given chart. -/
noncomputable def retainedLabels {ι : Type*} [Fintype ι] (forms : ι → PlanarForm) :
    Finset (Retained forms) :=
  Finset.univ

/-- Actual facets compatible with the atom, obtained as restrictions of
strictly realized original chamber codes. -/
noncomputable def facetsAtAtom {ι E : Type*} [Fintype ι]
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (chart : PlanarPoint → E)
    (atom : PlanarPoint) : Finset (Retained forms → Bool) := by
  classical
  exact (chambersAtAtom score forms chart atom).image (facetCode forms)

theorem card_facetsAtSubdividedTrace_le {ι E : Type*} [Fintype ι]
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (chart : PlanarPoint → E)
    (hchart : ∀ i p, score i (chart p) = planarEval (forms i) p)
    (trace : Retained forms) (p : PlanarPoint) (lo hi a b t : ℝ)
    (htrace : (forms trace.val).1 ≠ 0 ∨ (forms trace.val).2.1 ≠ 0)
    (hzero : planarEval (forms trace.val) p = 0)
    (hsegment : (a,b) ∈ subdividedTrace (retainedLabels forms)
      (fun i => traceSlope (forms trace.val) (forms i.val))
      (fun i => planarEval (forms i.val) p) lo hi)
    (hat : a < t) (htb : t < b) (hlo : lo < t) (hhi : t < hi) :
    (facetsAtAtom score forms chart (planarTracePoint (forms trace.val) p t)).card ≤ 2 := by
  classical
  let atom := planarTracePoint (forms trace.val) p t
  apply card_planarFacetSigns_le_on_subdividedTrace (fun i : Retained forms => forms i.val)
    trace p lo hi a b t htrace hzero hsegment hat htb hlo hhi
    (facetsAtAtom score forms chart atom)
  · intro f hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨_, ⟨z, hz⟩, _⟩ := (mem_chambersAtAtom score forms chart atom s).mp hs
    refine ⟨z, fun i => ?_⟩
    have hs' := hz i
    rw [hchart] at hs'
    change if !s i.val then 0 < planarEval (forms i.val) z else planarEval (forms i.val) z < 0
    cases h : s i.val <;> simpa [h] using hs'
  · intro f hf i
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨_, _, hw⟩ := (mem_chambersAtAtom score forms chart atom s).mp hs
    have hs' := hw i.val
    rw [hchart] at hs'
    change if !s i.val then 0 ≤ planarEval (forms i.val) atom else planarEval (forms i.val) atom ≤ 0
    cases h : s i.val <;> simpa [h] using hs'

/-- The fibre of the facet projection at a trace atom has cardinality at
most two. -/
theorem card_chambersAtAtom_of_facet_le {ι E : Type*} [Fintype ι]
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (chart : PlanarPoint → E)
    (atom : PlanarPoint) (active : ι) (f : Retained forms → Bool)
    (hzero : ∀ i, forms i = (0, 0, 0) → ∃ k : ℝ, k ≠ 0 ∧ ∀ x, score i x = k*score active x) :
    (open Classical in (chambersAtAtom score forms chart atom).filter (fun s => facetCode forms s = f)).card ≤ 2 := by
  classical
  apply card_spatialChambers_with_facetCode_le score forms active _ f hzero
  · intro s hs
    exact ((mem_chambersAtAtom score forms chart atom s).mp (Finset.mem_filter.mp hs).1).1
  · intro s hs
    exact (Finset.mem_filter.mp hs).2


/-- Omitting one zero-slope equation from the cut list does not change the
subdivision. In particular one can omit the trace's own label. -/
theorem subdividedTrace_erase_zeroSlope {ι : Type*} [DecidableEq ι]
    (L : Finset ι) (slope offset : ι → ℝ) (i : ι) (hi : slope i = 0) (lo up : ℝ) :
    subdividedTrace (L.erase i) slope offset lo up = subdividedTrace L slope offset lo up := by
  have hcuts : traceCuts (L.erase i) slope offset = traceCuts L slope offset := by
    ext t
    rw [mem_traceCuts, mem_traceCuts]
    constructor
    · rintro ⟨j, hj, hs, ht⟩
      exact ⟨j, (Finset.mem_erase.mp hj).2, hs, ht⟩
    · rintro ⟨j, hj, hs, ht⟩
      have hj' : j ≠ i := fun he => hs (he ▸ hi)
      exact ⟨j, Finset.mem_erase.mpr ⟨hj', hj⟩, hs, ht⟩
  simp only [subdividedTrace, hcuts]

/-- On a trace with a retained label, there are at most as many atomic
segments as there are retained planar labels. -/
theorem card_subdividedTrace_retained_le {ι : Type*} [Fintype ι]
    (forms : ι → PlanarForm) (trace : Retained forms) (p : PlanarPoint) (lo up : ℝ) :
    (subdividedTrace (retainedLabels forms)
      (fun i => traceSlope (forms trace.val) (forms i.val))
      (fun i => planarEval (forms i.val) p) lo up).card ≤ (retainedLabels forms).card := by
  classical
  let L := retainedLabels forms
  let slope := fun i : Retained forms => traceSlope (forms trace.val) (forms i.val)
  let offset := fun i : Retained forms => planarEval (forms i.val) p
  have hs : slope trace = 0 := by dsimp [slope, traceSlope]; ring
  have hmem : trace ∈ L := by
    exact Finset.mem_univ _
  change (subdividedTrace L slope offset lo up).card ≤ L.card
  rw [← subdividedTrace_erase_zeroSlope L slope offset trace hs]
  have h := card_subdividedTrace_le (L.erase trace) slope offset lo up
  rw [Finset.card_erase_of_mem hmem] at h
  have hp : 0 < L.card := Finset.card_pos.mpr ⟨trace, hmem⟩
  omega

/-- A nonzero affine equation in the plane cannot vanish on the entire
standard test parabola. One point avoids all finitely many such equations. -/
theorem exists_avoiding_planarForms {ι : Type*} [Fintype ι] (forms : ι → PlanarForm) :
    ∃ p : PlanarPoint, ∀ i : Retained forms, planarEval (forms i.val) p ≠ 0 := by
  classical
  let C := (retainedLabels forms).image (fun i => ((forms i.val).2.1, (forms i.val).1, (forms i.val).2.2))
  have hC : (0,0,0) ∉ C := by
    intro hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
    apply i.property
    have h₁ := congrArg (fun q : PlanarForm => q.2.1) hi
    have h₂ := congrArg (fun q : PlanarForm => q.1) hi
    have h₃ := congrArg (fun q : PlanarForm => q.2.2) hi
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  let e : ℕ ↪ ℝ := ⟨fun n : ℕ => (n : ℝ), Nat.cast_injective⟩
  let T := (Finset.range (2*C.card+1)).map e
  have hT : 2*C.card < T.card := by simp [T]
  obtain ⟨t, _, ht⟩ := GoldbachAverageBoundary.exists_avoiding_quadratics C T hC hT
  refine ⟨(t,t^2), fun i => ?_⟩
  have h := ht _ (Finset.mem_image_of_mem _ (show i ∈ retainedLabels forms from Finset.mem_univ _))
  intro hz
  apply h
  unfold planarEval at hz
  simp only [GoldbachAverageIncidence.value]
  linarith only [hz]

/-- A relative support with a strictly feasible point gives a full facet
witness, provided its strict signs imply all original weak signs. -/
theorem exists_strict_facet_of_relativeSupport {ι : Type*} [Fintype ι]
    (forms : ι → PlanarForm) (needed : Finset (Retained forms)) (s : ι → Bool)
    (hwitness : ∃ p : PlanarPoint, ∀ i ∈ needed,
      if s i.val then planarEval (forms i.val) p < 0 else 0 < planarEval (forms i.val) p)
    (hvalid : ∀ p : PlanarPoint, (∀ i ∈ needed,
      if s i.val then planarEval (forms i.val) p < 0 else 0 < planarEval (forms i.val) p) →
      ∀ i : Retained forms, if s i.val then planarEval (forms i.val) p ≤ 0
        else 0 ≤ planarEval (forms i.val) p) :
    ∃ p : PlanarPoint, ∀ i : Retained forms,
      if s i.val then planarEval (forms i.val) p < 0 else 0 < planarEval (forms i.val) p := by
  classical
  obtain ⟨x, hx⟩ := hwitness
  obtain ⟨z, hz⟩ := exists_avoiding_planarForms forms
  let score := fun (i : Retained forms) (p : PlanarPoint) => planarEval (forms i.val) p
  have haff : GoldbachAverageCone.IsAffineScore score := by
    intro i t p q
    change (forms i.val).1 * ((1-t)*p.1+t*q.1) +
      (forms i.val).2.1 * ((1-t)*p.2+t*q.2) + (forms i.val).2.2 =
      (1-t)*planarEval (forms i.val) p+t*planarEval (forms i.val) q
    unfold planarEval
    ring
  obtain ⟨y, _, hy⟩ := GoldbachAverageCone.exists_strict_nearby_signs
    (Set.univ : Set PlanarPoint) (by simp [GoldbachAverageCone.AffineDomain])
    (retainedLabels forms) score haff (by trivial) (by trivial) (fun i _ _ => hz i)
  have hstrict : ∀ i ∈ needed,
      if s i.val then planarEval (forms i.val) y < 0 else 0 < planarEval (forms i.val) y := by
    intro i hi
    have h := hy i (Finset.mem_univ _)
    have hx' := hx i hi
    change planarEval (forms i.val) y ≠ 0 ∧
      (planarEval (forms i.val) y < 0 → planarEval (forms i.val) x ≤ 0) ∧
      (0 < planarEval (forms i.val) y → 0 ≤ planarEval (forms i.val) x) at h
    cases hs : s i.val <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx' ⊢
    · exact lt_of_not_ge (fun hh => h.1
        (le_antisymm hh (le_of_not_gt (fun hneg => (not_le_of_gt hx') (h.2.1 hneg)))))
    · exact lt_of_not_ge (fun hh => h.1
        (le_antisymm (le_of_not_gt (fun hpos => (not_le_of_gt hx') (h.2.2 hpos))) hh))
  refine ⟨y, fun i => ?_⟩
  have h := hvalid y hstrict i
  have hn : planarEval (forms i.val) y ≠ 0 := (hy i (Finset.mem_univ _)).1
  cases hs : s i.val <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact lt_of_le_of_ne h (fun he => hn he.symm)
  · exact lt_of_le_of_ne h hn


/-- At least the active support equation is erased from the possible trace
labels, so all retained trace and atom counts are at most N−1. -/
theorem card_retainedLabels_le {ι : Type*} [Fintype ι]
    (forms : ι → PlanarForm) (active : ι) (hactive : forms active = (0,0,0)) :
    (retainedLabels forms).card ≤ Fintype.card ι - 1 := by
  classical
  have h := Finset.card_le_card_of_injOn (s := retainedLabels forms) (t := (Finset.univ : Finset ι).erase active)
    (fun i : Retained forms => i.val) (fun i _ => Finset.mem_erase.mpr
      ⟨fun he => i.property (by change i.val = active at he; rw [he]; exact hactive), Finset.mem_univ _⟩) Subtype.val_injective.injOn
  simpa [Finset.card_erase_of_mem (Finset.mem_univ active)] using h

/-- All strictly realizable chamber codes attached to one trace atom, with
each weak containment and each strict facet witness checked, number at
most four. -/
theorem card_chambersAtSubdividedTrace_le {ι E : Type*} [Fintype ι]
    (score : ι → E → ℝ) (forms : ι → PlanarForm) (chart : PlanarPoint → E)
    (hchart : ∀ i p, score i (chart p) = planarEval (forms i) p)
    (active : ι) (trace : Retained forms) (p : PlanarPoint) (lo hi a b t : ℝ)
    (htrace : (forms trace.val).1 ≠ 0 ∨ (forms trace.val).2.1 ≠ 0)
    (hzero : planarEval (forms trace.val) p = 0)
    (hsegment : (a,b) ∈ subdividedTrace (retainedLabels forms)
      (fun i => traceSlope (forms trace.val) (forms i.val))
      (fun i => planarEval (forms i.val) p) lo hi)
    (hat : a < t) (htb : t < b) (hlo : lo < t) (hhi : t < hi)
    (hproportional : ∀ i, forms i = (0, 0, 0) →
      ∃ k : ℝ, k ≠ 0 ∧ ∀ x, score i x = k*score active x) :
    (chambersAtAtom score forms chart (planarTracePoint (forms trace.val) p t)).card ≤ 4 := by
  classical
  let atom := planarTracePoint (forms trace.val) p t
  have hf := card_facetsAtSubdividedTrace_le score forms chart hchart trace p lo hi a b t
    htrace hzero hsegment hat htb hlo hhi
  have hc := Finset.card_le_card_of_injOn
    (t := (facetsAtAtom score forms chart atom) ×ˢ (Finset.univ : Finset Bool))
    (fun s : ι → Bool => (facetCode forms s, s active))
    (fun s hs => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_univ _⟩) (by
      intro a ha b hb h
      obtain ⟨⟨x,hx⟩,_,_⟩ := (mem_chambersAtAtom score forms chart atom a).mp ha
      obtain ⟨⟨y,hy⟩,_,_⟩ := (mem_chambersAtAtom score forms chart atom b).mp hb
      exact chamberCode_eq_of_facetCode_eq_of_side_eq score forms active hproportional hx hy
        (congrArg Prod.fst h) (congrArg Prod.snd h))
  rw [Finset.card_product] at hc
  have hbool : (Finset.univ : Finset Bool).card = 2 := by simp
  rw [hbool] at hc
  exact hc.trans (Nat.mul_le_mul_right 2 hf)


/-- Counting direct (plane, trace, atom, chamber) flags. The planar facet
code need not be stored in the flag, since it is determined by the chamber.
At most four chamber codes meet each atom. -/
theorem card_chamberFlags_le {Plane : Type*} {Trace : Plane → Type*}
    {Atom : (p : Plane) → Trace p → Type*} {Code : (p : Plane) → (l : Trace p) → Atom p l → Type*}
    (planes : Finset Plane) (traces : ∀ p, Finset (Trace p))
    (atoms : ∀ p l, Finset (Atom p l)) (codes : ∀ p l e, Finset (Code p l e))
    (htraces : ∀ p ∈ planes, (traces p).card ≤ planes.card - 1)
    (hatoms : ∀ p ∈ planes, ∀ l ∈ traces p, (atoms p l).card ≤ planes.card - 1)
    (hcodes : ∀ p ∈ planes, ∀ l ∈ traces p, ∀ e ∈ atoms p l, (codes p l e).card ≤ 4) :
    (planes.sigma fun p => (traces p).sigma fun l => (atoms p l).sigma (codes p l)).card ≤
      4 * planes.card * (planes.card - 1)^2 := by
  let m := planes.card - 1
  simp only [Finset.card_sigma]
  calc
    _ ≤ ∑ _p ∈ planes, m * (m * 4) := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ _l ∈ traces p, m * 4 := by
          apply Finset.sum_le_sum
          intro l hl
          calc
            _ ≤ ∑ _e ∈ atoms p l, 4 := Finset.sum_le_sum (hcodes p hp l hl)
            _ = (atoms p l).card * 4 := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ (hatoms p hp l hl)
        _ = (traces p).card * (m * 4) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (htraces p hp)
    _ = _ := by simp [Finset.sum_const, m, pow_two, mul_comm, mul_left_comm, mul_assoc]

end GoldbachAverageChamberFlags









