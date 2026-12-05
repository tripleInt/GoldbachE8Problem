import GoldbachAverageCellIncidences
import GoldbachAverageCuttingSample
import GoldbachAverageCutting

namespace GoldbachAverageCuttingCover

open scoped BigOperators
open GoldbachAverageCutting (incidenceCount incident RawQuadraticCuttings
  rawQuadraticCuttings_of_logarithmic incidenceCount_le_vertex_bound)
open GoldbachAverageTranslation (Coefficients PlanePoint)
open GoldbachAverageCellIncidences (score Barycenter incident_card_le_conflict_add_two)
open GoldbachAverageConflicts (conflicts)

noncomputable section

/-- The geometric covering theorem uses tetrahedra with at most four distinct
vertices. It needs only a cover and a weak sign on each sampled plane. -/
def CoefficientCover : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Finset Coefficients) (U : Finset PlanePoint),
    ∃ V : Finset Coefficients, V.card ≤ (U.card+6)^3 ∧
      ∀ S ⊆ U, ∃ (k : ℕ) (v : Fin k → Fin 4 → ↥V),
        (k : ℝ) ≤ A*((S.card : ℝ)+6)^3 ∧
        (∀ j, Disjoint S (conflicts U score fun i => (v j i).val)) ∧
        ∀ q ∈ F, ∃ j w, Barycenter q (fun i => (v j i).val) w

/-- Assign each nonvertex point once. Treat all points equal to any chosen
vertex separately, so faces of dimension zero cost a single incidence bound. -/
theorem assign_nonvertices (F : Finset Coefficients) (U : Finset PlanePoint)
    {k : ℕ} (v : Fin k → Fin 4 → Coefficients)
    (hcover : ∀ q ∈ F, ∃ j w, Barycenter q (v j) w) :
    ∃ C : Fin k → Finset Coefficients,
      (∑ j, ((C j).card : ℝ)) ≤ F.card ∧
      incidenceCount F U ≤
        (∑ j, incidenceCount (C j) (conflicts U score (v j))) +
          (2*(F.card : ℝ)+3*(U.card : ℝ)*((4*k : ℕ) : ℝ)^(2/3 : ℝ)) := by
  classical
  let vertices := (Finset.univ : Finset (Fin k × Fin 4)).image (fun i => v i.1 i.2)
  let F₀ := F.filter (fun q => q ∈ vertices)
  let F₁ := F.filter (fun q => q ∉ vertices)
  choose slot w hw using fun q : ↥F₁ => hcover q.val ((Finset.mem_filter.mp q.property).1)
  let C (j : Fin k) := (F₁.attach.filter (fun q => slot q = j)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmembership {q : Coefficients} {j : Fin k} (hq : q ∈ C j) :
      ∃ q₀ : ↥F₁, q₀.val = q ∧ slot q₀ = j := by
    obtain ⟨q₀, hq₀, he⟩ := Finset.mem_map.mp hq
    exact ⟨q₀, he, (Finset.mem_filter.mp hq₀).2⟩
  have hsum (f : Coefficients → ℝ) : ∑ j, ∑ q ∈ C j, f q = ∑ q ∈ F₁, f q := by
    simp only [C, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_fiberwise, Finset.sum_attach]
  have hcard : ∑ j, ((C j).card : ℝ) = F₁.card := by
    simpa using hsum (fun _ => 1)
  have hsplit : incidenceCount F U = incidenceCount F₀ U+incidenceCount F₁ U := by
    exact (Finset.sum_filter_add_sum_filter_not F (fun q => q ∈ vertices) _).symm
  have hcard₀ : F₀.card ≤ 4*k := by
    have hsub : F₀ ⊆ vertices := fun _ h => (Finset.mem_filter.mp h).2
    refine (Finset.card_le_card hsub).trans ?_
    have H := Finset.card_image_le (s := (Finset.univ : Finset (Fin k × Fin 4)))
      (f := fun i => v i.1 i.2)
    simpa [vertices, Fintype.card_prod, Nat.mul_comm] using H
  have h₀ := incidenceCount_le_vertex_bound F₀ U
  have h₀' : incidenceCount F₀ U ≤
      2*(F₀.card : ℝ)+3*(U.card : ℝ)*((4*k : ℕ) : ℝ)^(2/3 : ℝ) := h₀.trans (by
    gcongr)
  have h₁ : incidenceCount F₁ U ≤
      (∑ j, incidenceCount (C j) (conflicts U score (v j)))+2*F₁.card := by
    unfold incidenceCount
    rw [← hsum (fun q => ((U.filter (incident q)).card : ℝ))]
    calc
      _ ≤ ∑ j, ∑ q ∈ C j, ((((conflicts U score (v j)).filter (incident q)).card : ℝ) + 2) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q hq => ?_
        obtain ⟨q₀, rfl, hslot⟩ := hmembership hq
        have hqV (i : Fin 4) : q₀.val ≠ v j i := fun h =>
          (Finset.mem_filter.mp q₀.property).2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (j,i)))
        have hh : Barycenter q₀.val (v j) (w q₀) := by rw [← hslot]; exact hw q₀
        have H := incident_card_le_conflict_add_two U hh hqV
        exact_mod_cast H
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hcard]
        ring
  have hsumCard : (F₀.card : ℝ)+(F₁.card : ℝ) = F.card := by
    simpa [F₀, F₁] using Finset.sum_filter_add_sum_filter_not F (fun q => q ∈ vertices) (fun _ => (1 : ℝ))
  refine ⟨C, hcard.le.trans ?_, ?_⟩
  · have hs : F₁.card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ F)
    exact_mod_cast hs
  · rw [hsplit]
    linarith [h₀', h₁, hsumCard]

/-- The geometric sign cover and the verified finite incidence budget imply
the cutting statement used by the sharpening argument. -/
theorem rawQuadraticCuttings_of_cover (hcover : CoefficientCover) : RawQuadraticCuttings := by
  classical
  obtain ⟨A, hA, hc⟩ := hcover
  let d := Real.log 2
  let L := A*(86/d)^3
  let B := 2/d^3+3*(4*L)^(2/3 : ℝ)/d
  have hd : 0 < d := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply rawQuadraticCuttings_of_logarithmic (L := L) (B := B) (κ := 3) hL hB (by norm_num)
  intro F U r hr _ hrm _
  let m := (U.card : ℝ)
  let n := (F.card : ℝ)
  let l := Real.log (2*m)
  have hr0 : 0 ≤ r := by linarith
  have hm : 1 ≤ m := hr.trans hrm
  have hdl : d ≤ l := Real.log_le_log (by norm_num) (by linarith)
  have hl : 0 < l := hd.trans_le hdl
  obtain ⟨V, hV, hgeom⟩ := hc F U
  obtain ⟨S, hs, hsN, hsample⟩ := GoldbachAverageCuttingSample.sample_small U V score hr hrm hV
  obtain ⟨k, v, hk, hsign, hbc⟩ := hgeom S hs
  obtain ⟨C, hmass, hIC⟩ := assign_nonvertices F U (fun j i => (v j i).val) hbc
  let P : Fin k → Finset PlanePoint := fun j => conflicts U score fun i => (v j i).val
  have hrl : d ≤ r*l := hdl.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hl.le)
  have hsB : (S.card : ℝ)+6 ≤ (86/d)*r*l := by
    have h6 : 6 ≤ (6/d)*r*l := by
      have h := mul_le_mul_of_nonneg_left hrl (show 0 ≤ 6/d by positivity)
      calc
        6 = (6/d)*d := by field_simp
        _ ≤ (6/d)*(r*l) := h
        _ = _ := by ring
    change (S.card : ℝ) ≤ (80/d)*r*l at hsN
    calc
      _ ≤ (80/d)*r*l+(6/d)*r*l := add_le_add hsN h6
      _ = _ := by ring
  have hkB : (k : ℝ) ≤ L*l^3*r^3 := hk.trans (by
    calc
      _ ≤ A*((86/d)*r*l)^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hsB 3) hA
      _ = _ := by unfold L; ring)
  have hk' : (((4*k : ℕ) : ℝ))^(2/3 : ℝ) ≤ (4*L)^(2/3 : ℝ)*l^2*r^2 := by
    push_cast
    have hk₄ : 4*(k : ℝ) ≤ (4*L)*l^3*r^3 := by linarith [hkB]
    refine (Real.rpow_le_rpow (by positivity) hk₄ (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (pow_nonneg hr0 3),
      Real.mul_rpow (by positivity) (pow_nonneg hl.le 3)]
    rw [← Real.rpow_natCast_mul hl.le, ← Real.rpow_natCast_mul hr0]
    norm_num
  have hBl : 2*n+3*m*(((4*k : ℕ) : ℝ))^(2/3 : ℝ) ≤ B*l^3*(m*r^2+n) := by
    have hz : (2 : ℝ) ≤ (2/d^3)*l^3 := by
      have H := pow_le_pow_left₀ hd.le hdl 3
      calc
        2 = (2/d^3)*d^3 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)
    have hy : l^2 ≤ l^3/d := by
      apply (le_div_iff₀ hd).2
      calc
        l^2*d ≤ l^2*l := mul_le_mul_of_nonneg_left hdl (by positivity)
        _ = _ := by ring
    have hlin : 2*n ≤ (2/d^3)*l^3*n := mul_le_mul_of_nonneg_right hz (by positivity)
    have hnlin : 3*m*(((4*k : ℕ) : ℝ))^(2/3 : ℝ) ≤
        (3*(4*L)^(2/3 : ℝ)/d)*l^3*(m*r^2) := by
      calc
        _ ≤ 3*m*((4*L)^(2/3 : ℝ)*l^2*r^2) := mul_le_mul_of_nonneg_left hk' (by positivity)
        _ ≤ 3*m*((4*L)^(2/3 : ℝ)*(l^3/d)*r^2) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (2/d^3)*l^3*n+(3*(4*L)^(2/3 : ℝ)/d)*l^3*(m*r^2) := add_le_add hlin hnlin
      _ ≤ B*l^3*(m*r^2+n) := by
        dsimp [B]
        have ha : 0 ≤ (2/d^3)*l^3*(m*r^2) := by positivity
        have hb : 0 ≤ (3*(4*L)^(2/3 : ℝ)/d)*l^3*n := by positivity
        linarith only [ha, hb]
  have hpow : l^(3 : ℝ) = l^3 := Real.rpow_natCast l 3
  refine ⟨k, C, P, ?_, hmass, fun j => hsample (v j) (hsign j), hIC.trans ?_⟩
  · change (k : ℝ) ≤ L*l^(3 : ℝ)*r^3
    rwa [hpow]
  · change (∑ j, incidenceCount (C j) (P j)) + _ ≤
      (∑ j, incidenceCount (C j) (P j)) + B*l^(3 : ℝ)*(m*r^2+n)
    rw [hpow]
    exact add_le_add_right hBl _

end

end GoldbachAverageCuttingCover

#print axioms GoldbachAverageCuttingCover.assign_nonvertices
#print axioms GoldbachAverageCuttingCover.rawQuadraticCuttings_of_cover
