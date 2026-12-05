import GoldbachAverageCutting

/-! Matchings of consecutive quadratic arcs and the weak incidence bound. -/

open scoped BigOperators

namespace GoldbachAverageCutting

open GoldbachAverageTranslation
open GoldbachAverageCrossing (E pt2 pt2_zero pt2_one markedPoints)

def toDrawingPoint (p : PlanePoint) : E := pt2 p.1 p.2

theorem toDrawingPoint_injective : Function.Injective toDrawingPoint := by
  rintro ⟨t,y⟩ ⟨u,z⟩ h
  have h₀ : t = u := by
    simpa only [toDrawingPoint, pt2_zero] using (congrArg (fun p : E => p 0) h)
  have h₁ : y = z := by
    simpa only [toDrawingPoint, pt2_one] using (congrArg (fun p : E => p 1) h)
  subst u
  subst z
  rfl

noncomputable def drawingPoints (U : Finset PlanePoint) : Finset E :=
  open Classical in U.image toDrawingPoint

theorem card_drawingPoints (U : Finset PlanePoint) : (drawingPoints U).card = U.card := by
  classical
  exact Finset.card_image_of_injective _ toDrawingPoint_injective

theorem markedPoints_eq_image (U : Finset PlanePoint) (q : Coefficients) :
    (open Classical in markedPoints (drawingPoints U) (GoldbachAverageIncidence.value q) =
      (U.filter (incident q)).image toDrawingPoint) := by
  classical
  ext p
  simp only [drawingPoints, markedPoints, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨q', hq', rfl⟩, he⟩
    exact ⟨q', ⟨hq', by simpa only [incident, toDrawingPoint, pt2_zero, pt2_one,
      GoldbachAverageIncidence.value] using he.symm⟩, rfl⟩
  · rintro ⟨q', ⟨hq', he⟩, rfl⟩
    exact ⟨⟨q', hq', rfl⟩, by simpa only [incident, toDrawingPoint, pt2_zero, pt2_one,
      GoldbachAverageIncidence.value] using he.symm⟩

theorem incidenceCount_eq_markedPoints (F : Finset Coefficients) (U : Finset PlanePoint) :
    incidenceCount F U = ∑ q ∈ F, ((markedPoints (drawingPoints U)
      (GoldbachAverageIncidence.value q)).card : ℝ) := by
  classical
  unfold incidenceCount
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [markedPoints_eq_image, Finset.card_image_of_injective _ toDrawingPoint_injective]

open Polynomial in
noncomputable def graphMeetTimes (q q' : Coefficients) : Finset ℝ :=
  open Classical in
    (monomial 2 (q.1-q'.1) + monomial 1 (q.2.1-q'.2.1) + monomial 0 (q.2.2-q'.2.2) : ℝ[X]).roots.toFinset

open Polynomial in
theorem graphMeetTimes_spec {q q' : Coefficients} (hne : q ≠ q') :
    (graphMeetTimes q q').card ≤ 2 ∧
      ∀ t, GoldbachAverageIncidence.value q t = GoldbachAverageIncidence.value q' t →
        t ∈ graphMeetTimes q q' := by
  classical
  let p : ℝ[X] := monomial 2 (q.1-q'.1) + monomial 1 (q.2.1-q'.2.1) + monomial 0 (q.2.2-q'.2.2)
  have hp : p ≠ 0 := by
    intro h
    apply hne
    have h₂ := congrArg (fun f : ℝ[X] => f.coeff 2) h
    have h₁ := congrArg (fun f : ℝ[X] => f.coeff 1) h
    have h₀ := congrArg (fun f : ℝ[X] => f.coeff 0) h
    simp [p, coeff_monomial] at h₂ h₁ h₀
    exact Prod.ext (sub_eq_zero.mp h₂) (Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₀))
  have heq (t : ℝ) : t ∈ graphMeetTimes q q' ↔
      GoldbachAverageIncidence.value q t = GoldbachAverageIncidence.value q' t := by
    change t ∈ p.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, mem_roots hp]
    change p.eval t = 0 ↔ _
    simp only [p, eval_add, eval_monomial, GoldbachAverageIncidence.value]
    constructor <;> intro h <;> linear_combination h
  refine ⟨?_, fun t => (heq t).mpr⟩
  have h := GoldbachAverageIncidence.card_agreements_le_two q q' hne (graphMeetTimes q q')
  have hfilter : (graphMeetTimes q q').filter (fun t =>
      GoldbachAverageIncidence.value q t = GoldbachAverageIncidence.value q' t) = graphMeetTimes q q' :=
    Finset.filter_eq_self.mpr fun t ht => (heq t).mp ht
  rwa [hfilter] at h

open GoldbachAverageCrossing in
/-- The remaining combinatorial packing input for the local weak estimate. -/
def QuadraticArcMatching : Prop :=
  ∃ D κ : ℝ, 0 ≤ D ∧ 0 ≤ κ ∧
    ∀ (F : Finset Coefficients) (U : Finset PlanePoint), F.Nonempty → U.Nonempty →
    ∀ M : Finset (ArcIndex Coefficients × ArcIndex Coefficients),
      (∀ e ∈ M,
        e.1 ∈ consecutiveArcs F (curveIncidenceTimes U) ∧
        e.2 ∈ consecutiveArcs F (curveIncidenceTimes U) ∧
        arcConflict GoldbachAverageIncidence.value e.1 e.2) →
      (∀ e ∈ M, ∀ g ∈ M, e ≠ g → open Classical in Disjoint (ends e) (ends g)) →
      (M.card : ℝ) ≤ D*(F.card : ℝ)^(3/2 : ℝ)*(Real.log (2*F.card))^κ

open GoldbachAverageCrossing in
theorem weakQuadraticIncidence_of_arcMatching (hpack : QuadraticArcMatching) :
    WeakQuadraticIncidence := by
  classical
  obtain ⟨D,κ,hD,hκ,hpack⟩ := hpack
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T := (Real.log 2)^κ
  have hT : 0 < T := Real.rpow_pos_of_pos hlog _
  apply weakQuadraticIncidence_of_retained_edges (D := T⁻¹+2*D) (κ := κ) (by positivity) hκ
  intro F U hF hU
  let n := (F.card : ℝ)
  let L := D*n^(3/2 : ℝ)*(Real.log (2*n))^κ
  have hmark : (fun q => markedTimes (drawingPoints U) (GoldbachAverageIncidence.value q)) =
      curveIncidenceTimes U := by
    funext q
    simp only [markedTimes, curveIncidenceTimes, markedPoints_eq_image, Finset.image_image]
    rfl
  have hcontinuous (q : Coefficients) : Continuous (GoldbachAverageIncidence.value q) := by
    unfold GoldbachAverageIncidence.value
    fun_prop
  obtain ⟨e,_,hinc,he⟩ := retained_graph_of_matching_bound F (drawingPoints U)
    GoldbachAverageIncidence.value (fun q _ => hcontinuous q) graphMeetTimes
    (fun _ _ _ _ hne => graphMeetTimes_spec hne) L
    (by rw [hmark]; exact hpack F U hF hU)
  rw [← incidenceCount_eq_markedPoints, add_assoc] at hinc
  refine ⟨e, n+2*L, hinc, ?_, ?_⟩
  · have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Finset.card_pos.mpr hF
    have hn0 : 0 ≤ n := by linarith
    have hlogₙ : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
    have hTₙ : T ≤ (Real.log (2*n))^κ := Real.rpow_le_rpow hlog.le hlogₙ hκ
    have hn3 : n ≤ n^(3/2 : ℝ) := calc
      _ = n^(1 : ℝ) := (Real.rpow_one n).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    have hprod : n*T ≤ n^(3/2 : ℝ)*(Real.log (2*n))^κ :=
      mul_le_mul hn3 hTₙ hT.le (by positivity)
    have hn' := (le_inv_mul_iff₀' hT).mpr hprod
    dsimp only [L]
    change n+2*(D*n^(3/2 : ℝ)*(Real.log (2*n))^κ) ≤ _
    change _ ≤ (T⁻¹+2*D)*n^(3/2 : ℝ)*(Real.log (2*n))^κ
    calc
      _ ≤ T⁻¹*(n^(3/2 : ℝ)*(Real.log (2*n))^κ)+2*(D*n^(3/2 : ℝ)*(Real.log (2*n))^κ) :=
        add_le_add_left hn' _
      _ = _ := by ring
  · intro p hp hp'
    simpa only [card_drawingPoints] using he p hp hp'

theorem quadraticIncidence_of_cuttings_and_arcMatching (hraw : RawQuadraticCuttings)
    (hpack : QuadraticArcMatching) : QuadraticIncidence :=
  quadraticIncidence_of_cuttings hraw (weakQuadraticIncidence_of_arcMatching hpack)

end GoldbachAverageCutting

#print axioms GoldbachAverageCutting.weakQuadraticIncidence_of_arcMatching
#print axioms GoldbachAverageCutting.quadraticIncidence_of_cuttings_and_arcMatching
