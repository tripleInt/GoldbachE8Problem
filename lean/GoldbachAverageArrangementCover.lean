import GoldbachAverageChamberCover
import GoldbachAverageWallAtoms
import GoldbachAverageLocalTetrahedra

namespace GoldbachAverageArrangementCover

open scoped BigOperators RealInnerProductSpace
open GoldbachAveragePolytopeVertices (CoeffSpace halfspaceIntersection signedScore)
open GoldbachAverageDualWalls
open GoldbachAverageCellIncidences (Probe)
open GoldbachAverageLocalTetrahedra (LocalCover exists_localCover)
open GoldbachAverageChamberFlags (Strict Retained)
open GoldbachAverageWallCharts (form nonconstant)
open GoldbachAverageWallAtoms (atoms codesAt)
open GoldbachAverageChamberCover (ChamberTetrahedra)

noncomputable section

abbrev Index (S : Finset Probe) := ↥(walls S)
abbrev Code (S : Finset Probe) := Index S → Bool

def extend {S : Finset Probe} (c : Code S) (p : Wall) : Bool := by
  classical
  exact if h : p ∈ walls S then c ⟨p,h⟩ else true

theorem extend_mem {S : Finset Probe} (c : Code S) (p : Index S) : extend c p.val = c p := by
  unfold extend
  rw [dite_eq_left p.property]

def signedNormal {S : Finset Probe} (c : Code S) (p : Index S) : CoeffSpace := sign (c p) • norm p.val
def signedBound {S : Finset Probe} (R : ℝ) (c : Code S) (p : Index S) : ℝ := sign (c p)*bound R p.val

theorem signedScore_eq {S : Finset Probe} (R : ℝ) (c : Code S) (p : Index S) (x : CoeffSpace) :
    signedScore (signedNormal c p) (signedBound R c p) x = sign (c p)*wallScore R p.val x := by
  simp only [signedNormal, signedBound, wallScore, signedScore, real_inner_smul_left, mul_sub]

def realized {S : Finset Probe} (R : ℝ) (c : Code S) : Prop :=
  (∀ i b (h : (Sum.inr (i,b) : Wall) ∈ walls S), c ⟨.inr (i,b),h⟩ = true) ∧
  ∃ y, Strict (fun j x => wallScore R (j : Index S).val x) c y

theorem chamber_eq {S : Finset Probe} (R : ℝ) (c : Code S) :
    halfspaceIntersection Finset.univ (signedNormal c) (signedBound R c) = chamber S R (extend c) := by
  ext x
  rw [mem_chamber]
  constructor
  · intro h a ha
    rw [extend_mem c ⟨a,ha⟩, ← signedScore_eq R c ⟨a,ha⟩]
    exact sub_nonpos.mpr (h ⟨a,ha⟩ (Finset.mem_univ _))
  · intro h p _
    apply sub_nonpos.mp
    change signedScore (signedNormal c p) (signedBound R c p) x ≤ 0
    rw [signedScore_eq]
    simpa only [extend_mem] using h p.val p.property

theorem exists_realized (S : Finset Probe) (R : ℝ) (x : CoeffSpace) (hx : ∀ i, |x i| < R) :
    ∃ c : Code S, realized R c ∧
      x ∈ halfspaceIntersection Finset.univ (signedNormal c) (signedBound R c) := by
  obtain ⟨σ, hcube, hweak, y, hstrict⟩ := exists_sample_chamber S R x hx
  let c : Code S := fun p => σ p.val
  refine ⟨c, ⟨fun i b _ => hcube i b, y, fun j => ?_⟩, fun p _ => ?_⟩
  · have h := hstrict j.val j.property
    change if σ j.val then _ else _
    cases hs : σ j.val <;> simpa [hs, sign] using h
  · apply sub_nonpos.mp
    change signedScore (signedNormal c p) (signedBound R c p) x ≤ 0
    rw [signedScore_eq]
    exact hweak p.val p.property

theorem localCover_of_realized {S : Finset Probe} {R : ℝ} {c : Code S} (hc : realized R c) :
    Nonempty (LocalCover Finset.univ (signedNormal c) (signedBound R c)) := by
  have hcompact : IsCompact (halfspaceIntersection Finset.univ (signedNormal c) (signedBound R c)) := by
    rw [chamber_eq]
    apply isCompact_chamber
    intro i b
    have h : (Sum.inr (i,b) : Wall) ∈ walls S := by simp [walls]
    rw [extend_mem c ⟨_, h⟩]
    exact hc.1 i b h
  obtain ⟨y, hy⟩ := hc.2
  refine exists_localCover _ _ _ hcompact (p₀ := y) fun j _ => ?_
  rw [signedScore_eq]
  have h := hy j
  cases hs : c j <;> simpa [hs, sign] using h

def labels {S : Finset Probe} (R : ℝ) (a : Index S) :
    Finset (Retained (fun j : Index S => form R a.val j.val)) := by
  classical
  exact (GoldbachAverageChamberFlags.retainedLabels (fun j : Index S => form R a.val j.val)).filter
    (fun b => nonconstant (form R a.val b.val.val))

theorem label_mem {S : Finset Probe} (R : ℝ) (a : Index S)
    (b : Retained (fun j : Index S => form R a.val j.val)) :
    b ∈ labels R a ↔ nonconstant (form R a.val b.val.val) := by simp [labels, GoldbachAverageChamberFlags.retainedLabels]

theorem card_labels_le {S : Finset Probe} (R : ℝ) (a : Index S) :
    (labels R a).card ≤ (walls S).card-1 := by
  classical
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  simpa using GoldbachAverageChamberFlags.card_retainedLabels_le
    (fun j : Index S => form R a.val j.val) a (GoldbachAverageWallAtoms.form_self_zero R a.val)

abbrev LocalAtoms : Prop :=
  ∀ {S : Finset Probe} {R : ℝ} {c : Code S}, realized R c →
  ∀ (L : LocalCover Finset.univ (signedNormal c) (signedBound R c)),
    ∀ a ∈ L.facets, ∀ b ∈ L.edges a,
      ∃ (j : Retained (fun p : Index S => form R a.val p.val)) (e : ℝ × ℝ),
        j.val = b ∧ j ∈ labels R a ∧ e ∈ atoms R a j ∧ c ∈ codesAt R a j e

set_option maxHeartbeats 1200000 in
theorem chamberTetrahedra_of_localAtoms (h : LocalAtoms) : ChamberTetrahedra := by
  classical
  refine ⟨4, by norm_num, fun S R _ => ?_⟩
  let codes : Finset (Code S) := Finset.univ.filter (realized R)
  have code_realized (z : ↥codes) : realized R z.val := (Finset.mem_filter.mp z.property).2
  let L (z : ↥codes) := Classical.choice (localCover_of_realized (code_realized z))
  let flags := codes.attach.sigma fun z => (L z).facets.sigma (L z).edges
  let tetra (f : Σ _ : ↥codes, Σ _ : Index S, Index S) : Fin 4 → CoeffSpace :=
    ![(L f.1).apex, (L f.1).facetApex f.2.1,
      (L f.1).endpoint₀ f.2.1 f.2.2, (L f.1).endpoint₁ f.2.1 f.2.2]
  let T := flags.image tetra
  have flag_cover (f : ↥flags) :
      ∃ (j : Retained (fun p : Index S => form R f.val.2.1.val p.val)) (e : ℝ × ℝ),
        j.val = f.val.2.2 ∧ j ∈ labels R f.val.2.1 ∧ e ∈ atoms R f.val.2.1 j ∧
          f.val.1.val ∈ codesAt R f.val.2.1 j e := by
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp f.property).2
    exact h (code_realized f.val.1) (L f.val.1) _ ha _ hb
  choose j e heq hj he hc using flag_cover
  let all := (Finset.univ : Finset (Index S)).sigma fun a =>
    (labels R a).sigma fun j => (atoms R a j).sigma (codesAt R a j)
  let charge (f : ↥flags) : Σ a : Index S, Σ j : Retained (fun p : Index S => form R a.val p.val),
      Σ _ : ℝ × ℝ, Code S := ⟨f.val.2.1, j f, e f, f.val.1.val⟩
  let read (z : Σ a : Index S, Σ j : Retained (fun p : Index S => form R a.val p.val),
      Σ _ : ℝ × ℝ, Code S) : Code S × Index S × Index S := ⟨z.2.2.2, z.1, z.2.1.val⟩
  have hcharge : Function.Injective charge := by
    intro f g hh
    have htr := congrArg read hh
    change (f.val.1.val, f.val.2.1, (j f).val) = (g.val.1.val, g.val.2.1, (j g).val) at htr
    rw [heq f, heq g] at htr
    have hC : f.val.1 = g.val.1 := Subtype.ext (congrArg Prod.fst htr)
    have hA : f.val.2.1 = g.val.2.1 := congrArg (fun p => p.2.1) htr
    have hB : f.val.2.2 = g.val.2.2 := congrArg (fun p => p.2.2) htr
    exact Subtype.ext (Sigma.ext hC (heq_of_eq (Sigma.ext hA (heq_of_eq hB))))
  have hall : flags.card ≤ all.card := by
    have hmaps (f : ↥flags) : charge f ∈ all := by
      unfold charge all
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_sigma.mpr ⟨hj f, Finset.mem_sigma.mpr ⟨he f, hc f⟩⟩
    have H := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset ↥flags)) (t := all) charge
      (fun f _ => hmaps f) hcharge.injOn
    simpa using H
  have hsize : all.card ≤ 4*(walls S).card*((walls S).card-1)^2 := by
    have H := GoldbachAverageChamberFlags.card_chamberFlags_le (Finset.univ : Finset (Index S))
      (fun a => labels R a) (fun a j => atoms R a j) (fun a j e => codesAt R a j e)
      (fun a _ => by simpa only [Finset.card_univ, Fintype.card_coe] using card_labels_le R a)
      (fun a _ j _ => by simpa only [Finset.card_univ, Fintype.card_coe] using GoldbachAverageWallAtoms.card_atoms_le R a j)
      (fun a _ j hj e he => GoldbachAverageWallAtoms.card_codesAt_le R a j ((label_mem R a j).1 hj) he)
    rwa [Finset.card_univ, Fintype.card_coe] at H
  have hk : T.card ≤ 4*((walls S).card)^3 := by
    have H : T.card ≤ 4*(walls S).card*((walls S).card-1)^2 :=
      (Finset.card_image_le (s := flags) (f := tetra)).trans (hall.trans hsize)
    refine H.trans ?_
    have h' := Nat.mul_le_mul_left (4*(walls S).card)
      (Nat.pow_le_pow_left (Nat.sub_le (walls S).card 1) 2)
    simpa only [pow_succ', pow_zero, mul_one, Nat.mul_assoc] using h'
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [card_walls] at hk
    exact_mod_cast hk
  · intro v hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp hf).2
    refine ⟨extend f.1.val, fun i => ?_⟩
    rw [← chamber_eq]
    exact (L f.1).vertices_extreme f.2.1 ha f.2.2 hb i
  · intro x hx
    obtain ⟨c, hc, hxC⟩ := exists_realized S R x hx
    let z : ↥codes := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    obtain ⟨a, ha, b, hb, w, hw, hs, hsum⟩ := (L z).covers x hxC
    let f : Σ _ : ↥codes, Σ _ : Index S, Index S := ⟨z,a,b⟩
    have hf : f ∈ flags := Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨ha,hb⟩⟩
    exact ⟨tetra f, Finset.mem_image_of_mem _ hf, w, hw, hs, hsum⟩

end

end GoldbachAverageArrangementCover
