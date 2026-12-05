import GoldbachAverageWallCharts
import GoldbachAverageTraceEdges
import GoldbachAverageChamberFlags

namespace GoldbachAverageWallAtoms

open scoped RealInnerProductSpace
open GoldbachAveragePolytopeVertices (CoeffSpace)
open GoldbachAverageDualWalls (Wall wallScore sign)
open GoldbachAverageWallCharts
open GoldbachAverageArrangement (planarEval planarTracePoint traceSlope subdividedTrace)
open GoldbachAverageChamberFlags (Weak Strict Retained retainedLabels chambersAtAtom)

noncomputable section

variable {W : Finset Wall}

def chartPair (R : ℝ) (a : Wall) (p : ℝ × ℝ) : CoeffSpace := chart R a ![p.1,p.2]

theorem range_chartPair (R : ℝ) (a : Wall) :
    Set.range (chartPair R a) = {x | wallScore R a x = 0} := by
  rw [← range_chart]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact Set.mem_range_self ![p.1,p.2]
  · rintro ⟨u, rfl⟩
    have hu : ![u 0,u 1] = u := by funext i; fin_cases i <;> rfl
    exact ⟨(u 0,u 1), by simp only [chartPair, hu]⟩

theorem form_self_zero (R : ℝ) (a : Wall) : form R a a = (0,0,0) := by
  have h (p : ℝ × ℝ) : planarEval (form R a a) p = 0 := by
    rw [← form_eval]
    have hm : chartPair R a p ∈ Set.range (chartPair R a) := Set.mem_range_self _
    rwa [range_chartPair] at hm
  have h₀ := h (0,0)
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  simp only [planarEval, mul_zero, mul_one, zero_add, add_zero] at h₀ h₁ h₂
  exact Prod.ext (by linarith) (Prod.ext (by linarith) h₀)

theorem form_zero_proportional (R : ℝ) (a b : Wall) (h : form R a b = (0,0,0)) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ x, wallScore R b x = k*wallScore R a x := by
  apply GoldbachAverageDualWalls.wallScore_proportional_of_zero_on_plane
  intro x hx
  have hm : x ∈ Set.range (chartPair R a) := by rwa [range_chartPair]
  obtain ⟨p, rfl⟩ := hm
  unfold chartPair
  rw [form_eval, h]
  simp [planarEval]

def lo (R : ℝ) (a b : Wall) := sInf (clip R a b)
def hi (R : ℝ) (a b : Wall) := sSup (clip R a b)

def atoms (R : ℝ) (a : ↥W) (b : Retained (fun j : ↥W => form R a.val j.val)) : Finset (ℝ × ℝ) := by
  classical
  let f := form R a.val b.val.val
  let p := traceOrigin f
  let raw := subdividedTrace (retainedLabels (fun j : ↥W => form R a.val j.val))
    (fun j => traceSlope f (form R a.val j.val.val))
    (fun j => planarEval (form R a.val j.val.val) p) (lo R a.val b.val.val) (hi R a.val b.val.val)
  exact raw.filter (fun u => lo R a.val b.val.val ≤ u.1 ∧ u.1 < u.2 ∧ u.2 ≤ hi R a.val b.val.val)

def atomPoint (R : ℝ) (a b : Wall) (e : ℝ × ℝ) : ℝ × ℝ :=
  planarTracePoint (form R a b) (traceOrigin (form R a b)) ((e.1+e.2)/2)

theorem card_atoms_le (R : ℝ) (a : ↥W)
    (b : Retained (fun j : ↥W => form R a.val j.val)) : (atoms R a b).card ≤ W.card-1 := by
  classical
  unfold atoms
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  have h := GoldbachAverageChamberFlags.card_subdividedTrace_retained_le
    (fun j : ↥W => form R a.val j.val) b (traceOrigin (form R a.val b.val.val))
    (lo R a.val b.val.val) (hi R a.val b.val.val)
  have h' := GoldbachAverageChamberFlags.card_retainedLabels_le
    (fun j : ↥W => form R a.val j.val) a (form_self_zero R a.val)
  simpa using h.trans h'

def codesAt (R : ℝ) (a : ↥W) (b : Retained (fun j : ↥W => form R a.val j.val))
    (e : ℝ × ℝ) : Finset (↥W → Bool) :=
  chambersAtAtom (fun j x => wallScore R (j : ↥W).val x)
    (fun j => form R a.val j.val) (chartPair R a.val) (atomPoint R a.val b.val.val e)

theorem card_codesAt_le (R : ℝ) (a : ↥W) (b : Retained (fun j : ↥W => form R a.val j.val))
    (hb : nonconstant (form R a.val b.val.val)) {e : ℝ × ℝ} (he : e ∈ atoms R a b) :
    (codesAt R a b e).card ≤ 4 := by
  classical
  obtain ⟨hslot, hlo, hlt, hhi⟩ := Finset.mem_filter.mp he
  have ht₀ : e.1 < (e.1+e.2)/2 := by linarith
  have ht₁ : (e.1+e.2)/2 < e.2 := by linarith
  exact GoldbachAverageChamberFlags.card_chambersAtSubdividedTrace_le
    (fun j : ↥W => wallScore R j.val) (fun j => form R a.val j.val) (chartPair R a.val)
    (fun i p => form_eval R a.val i.val p) a b (traceOrigin (form R a.val b.val.val))
    (lo R a.val b.val.val) (hi R a.val b.val.val) e.1 e.2 ((e.1+e.2)/2)
    hb (traceOrigin_zero hb) hslot ht₀ ht₁ (hlo.trans_lt ht₀) (ht₁.trans_le hhi)
    (fun j hj => form_zero_proportional R a.val j.val hj)

/-- A nondegenerate interval of the chamber on a trace yields an atom
that counts this actual chamber code. -/
theorem exists_atom_with_code (R : ℝ) (a : ↥W)
    (b : Retained (fun j : ↥W => form R a.val j.val))
    (hb : nonconstant (form R a.val b.val.val)) (s : ↥W → Bool)
    (hrealized : ∃ x, Strict (fun j x => wallScore R (j : ↥W).val x) s x)
    (hfacet : ∃ p : ℝ × ℝ,
      ∀ j : Retained (fun j : ↥W => form R a.val j.val),
        if s j.val then wallScore R j.val.val (chartPair R a.val p) < 0
        else 0 < wallScore R j.val.val (chartPair R a.val p))
    {x₀ x₁ : CoeffSpace} (hne : x₀ ≠ x₁)
    (htrace₀ : wallScore R a.val x₀ = 0 ∧ wallScore R b.val.val x₀ = 0)
    (htrace₁ : wallScore R a.val x₁ = 0 ∧ wallScore R b.val.val x₁ = 0)
    (hclip₀ : ∀ i, |x₀ i| ≤ R) (hclip₁ : ∀ i, |x₁ i| ≤ R)
    (hweak₀ : Weak (fun j x => wallScore R (j : ↥W).val x) s x₀)
    (hweak₁ : Weak (fun j x => wallScore R (j : ↥W).val x) s x₁) :
    ∃ e ∈ atoms R a b, s ∈ codesAt R a b e := by
  classical
  let forms := fun j : ↥W => form R a.val j.val
  let J := retainedLabels forms
  let f := forms b.val
  let z := traceOrigin f
  let scale := fun j : Retained forms => sign (s j.val)
  let slope := fun j : Retained forms => traceSlope f (forms j.val)
  let offset := fun j : Retained forms => planarEval (forms j.val) z
  let l := lo R a.val b.val.val
  let r := hi R a.val b.val.val
  have hscale (j : Retained forms) : scale j ≠ 0 := by
    cases hs : s j.val <;> simp [scale, sign, hs]
  have ht₀ : x₀ ∈ Set.range (trace R a.val b.val.val) := by rw [range_trace hb]; exact htrace₀
  have ht₁ : x₁ ∈ Set.range (trace R a.val b.val.val) := by rw [range_trace hb]; exact htrace₁
  obtain ⟨t₀, rfl⟩ := ht₀
  obtain ⟨t₁, rfl⟩ := ht₁
  have htne : t₀ ≠ t₁ := fun he => hne (by rw [he])
  have hclip : clip R a.val b.val.val = Set.Icc l r := clip_eq_Icc hb ⟨t₀,hclip₀⟩
  have hmem (t : ℝ) (ht : t ∈ clip R a.val b.val.val)
      (hw : Weak (fun j x => wallScore R (j : ↥W).val x) s (trace R a.val b.val.val t)) :
      t ∈ GoldbachAverageTraceEdges.feasibleTrace J (fun j => scale j*slope j)
        (fun j => scale j*offset j) l r := by
    refine ⟨hclip ▸ ht, fun j _ => ?_⟩
    have hh := hw j.val
    simp only [trace, form_eval, GoldbachAverageArrangement.planarEval_tracePoint, forms] at hh
    change if s j.val then slope j*t+offset j ≤ 0 else 0 ≤ slope j*t+offset j at hh
    change scale j*slope j*t+scale j*offset j ≤ 0
    rw [mul_assoc, ← mul_add]
    cases hs : s j.val
    · simp only [hs, Bool.false_eq_true, ite_false] at hh
      simpa only [scale, sign, hs, Bool.false_eq_true, ite_false, neg_one_mul] using neg_nonpos.mpr hh
    · simpa only [scale, sign, hs, ite_true, one_mul] using (show slope j*t+offset j ≤ 0 by simpa only [hs, ite_true] using hh)
  have h₀ := hmem t₀ hclip₀ hweak₀
  have h₁ := hmem t₁ hclip₁ hweak₁
  let t := (min t₀ t₁+max t₀ t₁)/2
  have hmin : min t₀ t₁ ∈ GoldbachAverageTraceEdges.feasibleTrace J (fun j => scale j*slope j)
      (fun j => scale j*offset j) l r := by simpa only [min_def] using (show (if t₀ ≤ t₁ then t₀ else t₁) ∈ _ by split <;> assumption)
  have hmax : max t₀ t₁ ∈ GoldbachAverageTraceEdges.feasibleTrace J (fun j => scale j*slope j)
      (fun j => scale j*offset j) l r := by simpa only [max_def] using (show (if t₀ ≤ t₁ then t₁ else t₀) ∈ _ by split <;> assumption)
  have hlt : min t₀ t₁ < max t₀ t₁ := by
    rcases lt_or_gt_of_ne htne with h|h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  obtain ⟨hl, hr, htstrict⟩ := GoldbachAverageTraceEdges.feasibleTrace_midpoint_strict J
    (fun j => scale j*slope j) (fun j => scale j*offset j) hmin hmax hlt
  have hstrict : ∀ j ∈ J, if slope j = 0 then scale j*offset j ≤ 0
      else scale j*planarEval (forms j.val) (planarTracePoint f z t) < 0 := by
    intro j hj
    have h := htstrict j hj
    rw [GoldbachAverageArrangement.planarEval_tracePoint]
    change (if slope j = 0 then _ else scale j*(slope j*t+offset j) < 0)
    have heq : scale j*slope j = 0 ↔ slope j = 0 := by simp [hscale j]
    simpa only [heq, mul_assoc, ← mul_add] using h
  obtain ⟨l', r', hl', hr', heq, he⟩ := GoldbachAverageTraceEdges.planarEdge_eq_subdividedTrace
    J (fun j => forms j.val) scale f z l r t hl hr (fun j _ => hscale j) hstrict
  have hEdge (u : ℝ) (hu : u ∈ Set.Icc l' r') : u ∈ Set.Icc l r ∧
      ∀ j ∈ J, scale j*planarEval (forms j.val) (planarTracePoint f z u) ≤ 0 := by
    rw [← heq] at hu
    exact hu
  have hL := (hEdge l' ⟨le_rfl, (hl'.trans hr').le⟩).1.1
  have hR := (hEdge r' ⟨(hl'.trans hr').le, le_rfl⟩).1.2
  refine ⟨(l',r'), Finset.mem_filter.mpr ⟨he, hL, hl'.trans hr', hR⟩, ?_⟩
  apply (GoldbachAverageChamberFlags.mem_chambersAtAtom ..).mpr
  refine ⟨hrealized, hfacet, fun j => ?_⟩
  let u := (l'+r')/2
  have hu : u ∈ Set.Icc l' r' := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  change if s j then wallScore R j.val (chartPair R a.val (planarTracePoint f z u)) ≤ 0
    else 0 ≤ wallScore R j.val (chartPair R a.val (planarTracePoint f z u))
  unfold chartPair
  rw [form_eval]
  by_cases hj : forms j = (0,0,0)
  · change if s j then planarEval (forms j) _ ≤ 0 else 0 ≤ planarEval (forms j) _
    rw [hj]
    simp [planarEval]
  · have hh := (hEdge u hu).2 ⟨j,hj⟩ (Finset.mem_univ _)
    cases hs : s j <;> simpa [hs, scale, forms, sign] using hh

end

end GoldbachAverageWallAtoms

#print axioms GoldbachAverageWallAtoms.card_atoms_le
#print axioms GoldbachAverageWallAtoms.card_codesAt_le
#print axioms GoldbachAverageWallAtoms.exists_atom_with_code
