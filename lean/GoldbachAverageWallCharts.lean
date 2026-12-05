import GoldbachAverageDualWalls
import GoldbachAveragePlaneCoordinates
import GoldbachAverageArrangement

namespace GoldbachAverageWallCharts

open scoped RealInnerProductSpace
open GoldbachAveragePolytopeVertices (CoeffSpace signedScore)
open GoldbachAverageDualWalls
open GoldbachAveragePlaneCoordinates
open GoldbachAverageArrangement (PlanarForm planarEval planarTracePoint)

noncomputable section

def anchor (R : ℝ) (a : Wall) : CoeffSpace :=
  (bound R a / ⟪norm a, norm a⟫) • norm a

theorem anchor_on_wall (R : ℝ) (a : Wall) : wallScore R a (anchor R a) = 0 := by
  have hd : ⟪norm a, norm a⟫ ≠ 0 := fun he => normal_ne_zero a (inner_self_eq_zero.mp he)
  simp only [wallScore, signedScore, anchor, real_inner_smul_right, div_mul_cancel₀ _ hd, sub_self]

def chart (R : ℝ) (a : Wall) : (Fin 2 → ℝ) →ᵃ[ℝ] CoeffSpace :=
  ambientParameterization (singleNormal_independent (normal_ne_zero a)) (anchor R a)

theorem range_chart (R : ℝ) (a : Wall) : Set.range (chart R a) = {x | wallScore R a x = 0} := by
  unfold chart
  rw [ambientParameterization_range]
  refine (normalSlice_eq_equations (singleNormal (norm a)) (fun _ => bound R a)
    (p := anchor R a) ?_).trans ?_
  · intro _
    exact sub_eq_zero.mp (anchor_on_wall R a)
  · ext x
    simp [singleNormal, wallScore, signedScore, sub_eq_zero]

theorem chart_injective (R : ℝ) (a : Wall) : Function.Injective (chart R a) := by
  intro u v h
  apply (sliceCoordinates (singleNormal_independent (normal_ne_zero a)) (anchor R a)).injective
  exact Subtype.ext h

def form (R : ℝ) (a b : Wall) : PlanarForm :=
  planarTraceCoefficients (chart R a) (norm b) (bound R b)

theorem form_eval (R : ℝ) (a b : Wall) (u : ℝ × ℝ) :
    wallScore R b (chart R a ![u.1,u.2]) = planarEval (form R a b) u := by
  exact planarTraceCoefficients_eval (chart R a) (norm b) (bound R b) ![u.1,u.2]

def nonconstant (f : PlanarForm) : Prop := f.1 ≠ 0 ∨ f.2.1 ≠ 0

def traceOrigin (f : PlanarForm) : ℝ × ℝ :=
  if f.1 ≠ 0 then (-f.2.2/f.1,0) else (0,-f.2.2/f.2.1)

theorem traceOrigin_zero {f : PlanarForm} (hf : nonconstant f) : planarEval f (traceOrigin f) = 0 := by
  by_cases h : f.1 ≠ 0
  · rw [traceOrigin, ite_eq_left h]
    simp only [planarEval, mul_zero, add_zero, mul_comm f.1, div_mul_cancel₀ _ h, neg_add_cancel]
  · have hb := hf.resolve_left h
    rw [traceOrigin, ite_eq_right h]
    simp only [planarEval, mul_zero, zero_add, mul_comm f.2.1, div_mul_cancel₀ _ hb, neg_add_cancel]

theorem range_planarTrace {f : PlanarForm} (hf : nonconstant f) :
    Set.range (planarTracePoint f (traceOrigin f)) = {u | planarEval f u = 0} := by
  ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have hp := traceOrigin_zero hf
    unfold planarEval at hp
    unfold planarEval planarTracePoint
    linear_combination hp
  · intro hu
    let p := traceOrigin f
    have hp : planarEval f p = 0 := traceOrigin_zero hf
    have he : f.1*(u.1-p.1)+f.2.1*(u.2-p.2) = 0 := by
      unfold planarEval at hu hp
      linear_combination hu-hp
    by_cases ha : f.1 ≠ 0
    · let t := (u.2-p.2)/f.1
      have ht : f.1*t = u.2-p.2 := by dsimp [t]; exact mul_div_cancel₀ _ ha
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change p.1 - f.2.1*t = u.1
        apply (mul_left_cancel₀ ha)
        linear_combination -he - f.2.1*ht
      · change p.2 + f.1*t = u.2
        linarith
    · have hz : f.1 = 0 := by simpa using ha
      have hb : f.2.1 ≠ 0 := hf.resolve_left ha
      let t := -(u.1-p.1)/f.2.1
      have ht : f.2.1*t = -(u.1-p.1) := by dsimp [t]; exact mul_div_cancel₀ _ hb
      have h₀ : u.2-p.2 = 0 := by
        rw [hz, zero_mul, zero_add] at he
        exact (mul_eq_zero.mp he).resolve_left hb
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change p.1 - f.2.1*t = u.1
        linarith
      · change p.2 + f.1*t = u.2
        simp only [hz, zero_mul, add_zero]
        exact (sub_eq_zero.mp h₀).symm

def trace (R : ℝ) (a b : Wall) (t : ℝ) : CoeffSpace :=
  let p := planarTracePoint (form R a b) (traceOrigin (form R a b)) t
  chart R a ![p.1,p.2]

theorem trace_injective {R : ℝ} {a b : Wall} (h : nonconstant (form R a b)) :
    Function.Injective (trace R a b) := by
  intro s t he
  have H := chart_injective R a he
  rcases h with ha | hb
  · have h' := congrFun H 1
    change (traceOrigin (form R a b)).2 + (form R a b).1*s =
      (traceOrigin (form R a b)).2 + (form R a b).1*t at h'
    exact mul_left_cancel₀ ha (add_left_cancel h')
  · have h' := congrFun H 0
    change (traceOrigin (form R a b)).1 - (form R a b).2.1*s =
      (traceOrigin (form R a b)).1 - (form R a b).2.1*t at h'
    exact mul_left_cancel₀ hb (by linarith)

theorem range_trace {R : ℝ} {a b : Wall} (h : nonconstant (form R a b)) :
    Set.range (trace R a b) = {x | wallScore R a x = 0 ∧ wallScore R b x = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    let p := planarTracePoint (form R a b) (traceOrigin (form R a b)) t
    have hA : chart R a ![p.1,p.2] ∈ Set.range (chart R a) := Set.mem_range_self _
    rw [range_chart] at hA
    refine ⟨hA, ?_⟩
    change wallScore R b (chart R a ![p.1,p.2]) = 0
    rw [form_eval]
    have hB : p ∈ Set.range (planarTracePoint (form R a b) (traceOrigin (form R a b))) := Set.mem_range_self _
    rwa [range_planarTrace h] at hB
  · intro hx
    have hA : x ∈ Set.range (chart R a) := by rw [range_chart]; exact hx.1
    obtain ⟨u, rfl⟩ := hA
    have hu : ![u 0,u 1] = u := by funext i; fin_cases i <;> rfl
    have hB : (u 0,u 1) ∈ Set.range (planarTracePoint (form R a b) (traceOrigin (form R a b))) := by
      rw [range_planarTrace h]
      change planarEval (form R a b) (u 0,u 1) = 0
      rw [← form_eval, hu]
      exact hx.2
    obtain ⟨t, ht⟩ := hB
    refine ⟨t, ?_⟩
    simp only [trace, ht, hu]

theorem trace_lineMap (R : ℝ) (a b : Wall) (s t c : ℝ) :
    trace R a b ((1-c)*s+c*t) = (1-c) • trace R a b s+c • trace R a b t := by
  let u (l : ℝ) : Fin 2 → ℝ :=
    let p := planarTracePoint (form R a b) (traceOrigin (form R a b)) l
    ![p.1,p.2]
  have hu : u ((1-c)*s+c*t) = AffineMap.lineMap (u s) (u t) c := by
    funext i
    fin_cases i <;> simp [u, planarTracePoint, AffineMap.lineMap_apply_module] <;> ring
  change chart R a (u ((1-c)*s+c*t)) = _
  rw [hu, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  rfl

def clip (R : ℝ) (a b : Wall) : Set ℝ := {t | ∀ i, |trace R a b t i| ≤ R}

theorem clip_eq_Icc {R : ℝ} {a b : Wall} (h : nonconstant (form R a b))
    (hne : (clip R a b).Nonempty) : clip R a b = Set.Icc (sInf (clip R a b)) (sSup (clip R a b)) := by
  let u : Fin 3 → ℝ := fun i => trace R a b 0 i
  let d : Fin 3 → ℝ := fun i => trace R a b 1 i-u i
  have hd : ∃ i, d i ≠ 0 := by
    by_contra! H
    have h' : trace R a b 1 = trace R a b 0 := by
      ext i
      exact sub_eq_zero.mp (H i)
    exact one_ne_zero ((trace_injective h) h')
  have heq : clip R a b = GoldbachAverageArrangement.cubeTrace u d R := by
    ext t
    have hh := trace_lineMap R a b 0 1 t
    simp only [mul_zero, mul_one, zero_add] at hh
    have H (i : Fin 3) : trace R a b t i = u i + d i*t := by
      rw [hh]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, d]
      ring
    simp [clip, GoldbachAverageArrangement.cubeTrace, H]
  rw [heq] at hne ⊢
  exact GoldbachAverageArrangement.cubeTrace_eq_Icc u d R hd hne

end

end GoldbachAverageWallCharts

#print axioms GoldbachAverageWallCharts.range_chart
#print axioms GoldbachAverageWallCharts.range_planarTrace
#print axioms GoldbachAverageWallCharts.range_trace
#print axioms GoldbachAverageWallCharts.clip_eq_Icc
