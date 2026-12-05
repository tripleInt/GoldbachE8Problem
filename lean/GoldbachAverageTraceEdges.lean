import GoldbachAverageArrangement

namespace GoldbachAverageTraceEdges

open GoldbachAverageArrangement

/-- Two vertices with no subdivision vertex between them are consecutive. -/
theorem mem_consecutiveSegments_of_no_between {α : Type*} [LinearOrder α]
    (vertices : Finset α) {a b : α} (ha : a ∈ vertices) (hb : b ∈ vertices)
    (hab : a < b) (hgap : ∀ t ∈ vertices, ¬(a < t ∧ t < b)) :
    (a,b) ∈ consecutiveSegments vertices := by
  let L := vertices.sort
  have ha' : a ∈ L := by simpa [L] using ha
  have hb' : b ∈ L := by simpa [L] using hb
  obtain ⟨i, hi, hea⟩ := List.mem_iff_getElem.mp ha'
  obtain ⟨j, hj, heb⟩ := List.mem_iff_getElem.mp hb'
  have hp : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hmono k n (hk : k < L.length) (hn : n < L.length) (h : k ≤ n) :
      L[k] ≤ L[n] := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact (List.pairwise_iff_getElem.mp hp) k n hk hn h
    · rfl
  have hstrict k n (hk : k < L.length) (hn : n < L.length) (h : k < n) :
      L[k] < L[n] := by
    apply lt_of_le_of_ne (hmono k n hk hn h.le)
    have hn' : L.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_iff_getElem.mp hn') k n hk hn h
  have hij : i < j := by
    by_contra! h
    have hh := hmono j i hj hi h
    rw [hea, heb] at hh
    exact (not_lt_of_ge hh) hab
  have hnext : i + 1 = j := by
    by_contra h
    have hk : i+1 < j := by omega
    have hk' : i+1 < L.length := hk.trans hj
    have he : L[i+1] ∈ vertices := by
      have hm : L[i+1] ∈ L := List.getElem_mem hk'
      exact (Finset.mem_sort (s := vertices) (r := (· ≤ ·))).mp hm
    have haL := hstrict i (i+1) hi hk' (by omega)
    have hbL := hstrict (i+1) j hk' hj hk
    rw [hea] at haL
    rw [heb] at hbL
    exact hgap _ he ⟨haL, hbL⟩
  unfold consecutiveSegments
  apply List.mem_toFinset.mpr
  change (a,b) ∈ L.zip L.tail
  apply List.mem_iff_getElem.mpr
  have hix : i < (L.zip L.tail).length := by
    rw [List.length_zip, List.length_tail]
    omega
  refine ⟨i, hix, ?_⟩
  subst j
  simp only [List.getElem_zip, List.getElem_tail, hea, heb]

/-- The signed inequalities in the affine coordinate along a candidate edge,
intersected with its cube-clipping interval. -/
def feasibleTrace {ι : Type*} (forms : Finset ι) (slope offset : ι → ℝ)
    (lo hi : ℝ) : Set ℝ :=
  {t | t ∈ Set.Icc lo hi ∧ ∀ i ∈ forms, slope i*t + offset i ≤ 0}

private lemma negSlope_bound {s c t : ℝ} (hs : s < 0) :
    s*t+c ≤ 0 ↔ -c/s ≤ t := by
  rw [div_le_iff_of_neg hs]
  constructor <;> intro h <;> linarith only [h]

private lemma posSlope_bound {s c t : ℝ} (hs : 0 < s) :
    s*t+c ≤ 0 ↔ t ≤ -c/s := by
  rw [le_div_iff₀ hs]
  constructor <;> intro h <;> linarith only [h]

/-- A strictly feasible interval parameter gives a nondegenerate feasible edge.
The extreme parameters are clipping endpoints or actual transverse cuts. -/
theorem feasibleTrace_eq_segment {ι : Type*}
    (forms : Finset ι) (slope offset : ι → ℝ) (lo hi : ℝ) (t₀ : ℝ)
    (hlo : lo < t₀) (hhi : t₀ < hi)
    (hstrict : ∀ i ∈ forms, if slope i = 0 then offset i ≤ 0
      else slope i*t₀ + offset i < 0) :
    ∃ a b : ℝ, a < t₀ ∧ t₀ < b ∧ feasibleTrace forms slope offset lo hi = Set.Icc a b ∧
      (a = lo ∨ a ∈ traceCuts forms slope offset) ∧
      (b = hi ∨ b ∈ traceCuts forms slope offset) := by
  classical
  let L := insert lo ((forms.filter fun i => slope i < 0).image fun i => -offset i/slope i)
  let U := insert hi ((forms.filter fun i => 0 < slope i).image fun i => -offset i/slope i)
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  let a := L.max' hL
  let b := U.min' hU
  have ha : a ∈ L := Finset.max'_mem _ _
  have hb : b ∈ U := Finset.min'_mem _ _
  have ha0 : ∀ q ∈ L, q < t₀ := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hlo
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hi', hs⟩ := Finset.mem_filter.mp hi'
    have h := hstrict i hi'
    simp only [hs.ne, ↓reduceIte] at h
    apply (div_lt_iff_of_neg hs).mpr
    linarith only [h]
  have hb0 : ∀ q ∈ U, t₀ < q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hhi
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hi', hs⟩ := Finset.mem_filter.mp hi'
    have h := hstrict i hi'
    simp only [hs.ne', ↓reduceIte] at h
    apply (lt_div_iff₀ hs).mpr
    linarith only [h]
  refine ⟨a,b,ha0 a ha,hb0 b hb,?_,?_,?_⟩
  · ext t
    change (t ∈ Set.Icc lo hi ∧ ∀ i ∈ forms, slope i*t + offset i ≤ 0) ↔
      a ≤ t ∧ t ≤ b
    constructor
    · rintro ⟨ht, hx⟩
      constructor
      · apply Finset.max'_le
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ht.1
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hi', hs⟩ := Finset.mem_filter.mp hi'
        exact (negSlope_bound hs).mp (hx i hi')
      · apply Finset.le_min'
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ht.2
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hi', hs⟩ := Finset.mem_filter.mp hi'
        exact (posSlope_bound hs).mp (hx i hi')
    · rintro ⟨hat, htb⟩
      refine ⟨⟨(Finset.le_max' _ lo (Finset.mem_insert_self _ _)).trans hat,
        htb.trans (Finset.min'_le _ hi (Finset.mem_insert_self _ _))⟩, ?_⟩
      intro i hi'
      rcases lt_trichotomy (slope i) 0 with hs | hs | hs
      · apply (negSlope_bound hs).mpr
        exact (Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi', hs⟩)))).trans hat
      · simpa [hs] using hstrict i hi'
      · apply (posSlope_bound hs).mpr
        exact htb.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi', hs⟩))))
  · rcases Finset.mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨i, hi', he⟩ := Finset.mem_image.mp h
      obtain ⟨hi', hs⟩ := Finset.mem_filter.mp hi'
      exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi', hs.ne⟩, he⟩)
  · rcases Finset.mem_insert.mp hb with h | h
    · exact Or.inl h
    · obtain ⟨i, hi', he⟩ := Finset.mem_image.mp h
      obtain ⟨hi', hs⟩ := Finset.mem_filter.mp hi'
      exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi', hs.ne'⟩, he⟩)


/-- The exact edge interval with signed affine inequalities occurs as one
consecutive segment in the subdivision made by all those affine forms. -/
theorem feasibleTrace_eq_subdividedEdge {ι : Type*}
    (forms : Finset ι) (slope offset : ι → ℝ) (lo hi : ℝ) (t₀ : ℝ)
    (hlo : lo < t₀) (hhi : t₀ < hi)
    (hstrict : ∀ i ∈ forms, if slope i = 0 then offset i ≤ 0
      else slope i*t₀ + offset i < 0) :
    ∃ a b : ℝ, a < t₀ ∧ t₀ < b ∧ feasibleTrace forms slope offset lo hi = Set.Icc a b ∧
      (a,b) ∈ subdividedTrace forms slope offset lo hi := by
  obtain ⟨a,b,hat,htb,he,ha,hb⟩ := feasibleTrace_eq_segment forms slope offset lo hi t₀
    hlo hhi hstrict
  have hab := hat.trans htb
  have hfa : a ∈ feasibleTrace forms slope offset lo hi := by rw [he]; exact ⟨le_rfl, hab.le⟩
  have hfb : b ∈ feasibleTrace forms slope offset lo hi := by rw [he]; exact ⟨hab.le, le_rfl⟩
  refine ⟨a,b,hat,htb,he,?_⟩
  unfold subdividedTrace
  refine mem_consecutiveSegments_of_no_between _ ?_ ?_ hab ?_
  · by_cases h : a = lo
    · exact Finset.mem_union_right _ (by simp [h])
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨ha.resolve_left h, lt_of_le_of_ne hfa.1.1 (fun he => h he.symm), hat.trans hhi⟩)
  · by_cases h : b = hi
    · exact Finset.mem_union_right _ (by simp [h])
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hb.resolve_left h, hlo.trans htb, lt_of_le_of_ne hfb.1.2 h⟩)
  · intro t ht hbetween
    have htCut : t ∈ traceCuts forms slope offset := by
      rcases Finset.mem_union.mp ht with ht | ht
      · exact (Finset.mem_filter.mp ht).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (not_lt_of_ge hfa.1.1 hbetween.1).elim
        · exact (not_lt_of_ge hfb.1.2 hbetween.2).elim
    obtain ⟨i, hi', hn, hzero⟩ := (mem_traceCuts forms slope offset t).mp htCut
    rcases lt_or_gt_of_ne hn with hs | hs
    · have hh := mul_lt_mul_of_neg_left hbetween.1 hs
      linarith only [hh, hzero, hfa.2 i hi']
    · have hh := mul_lt_mul_of_pos_left hbetween.2 hs
      linarith only [hh, hzero, hfb.2 i hi']


/-- Two distinct weakly feasible points suffice to get the strict witness
needed for the edge theorem, by taking their midpoint. -/
theorem feasibleTrace_midpoint_strict {ι : Type*}
    (forms : Finset ι) (slope offset : ι → ℝ) {lo hi p q : ℝ}
    (hp : p ∈ feasibleTrace forms slope offset lo hi)
    (hq : q ∈ feasibleTrace forms slope offset lo hi) (hpq : p < q) :
    lo < (p+q)/2 ∧ (p+q)/2 < hi ∧
      ∀ i ∈ forms, if slope i = 0 then offset i ≤ 0
        else slope i*((p+q)/2) + offset i < 0 := by
  refine ⟨by linarith only [hp.1.1, hpq], by linarith only [hq.1.2, hpq], ?_⟩
  intro i hi'
  have hp' := hp.2 i hi'
  have hq' := hq.2 i hi'
  by_cases hs : slope i = 0
  · simpa [hs] using hp'
  · simp only [hs, ↓reduceIte]
    by_contra! h
    have hmean : slope i*((p+q)/2) + offset i =
      ((slope i*p + offset i) + (slope i*q + offset i))/2 := by ring
    have hp0 : slope i*p + offset i = 0 := by linarith only [hp', hq', h, hmean]
    have hq0 : slope i*q + offset i = 0 := by linarith only [hp', hq', h, hmean]
    have he : slope i * (q-p) = 0 := by linear_combination hq0 - hp0
    exact hs ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hpq.ne'))

/-- Multiplying each line equation by a nonzero orientation factor leaves
the geometric trace subdivision unchanged. -/
theorem traceCuts_scale_eq {ι : Type*} (forms : Finset ι)
    (slope offset sign : ι → ℝ) (hsign : ∀ i ∈ forms, sign i ≠ 0) :
    traceCuts forms (fun i => sign i * slope i) (fun i => sign i * offset i) =
      traceCuts forms slope offset := by
  ext t
  rw [mem_traceCuts, mem_traceCuts]
  constructor
  · rintro ⟨i,hi,hs,hz⟩
    refine ⟨i,hi,(mul_ne_zero_iff.mp hs).2,?_⟩
    rw [mul_assoc, ← mul_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hsign i hi)
  · rintro ⟨i,hi,hs,hz⟩
    refine ⟨i,hi,mul_ne_zero (hsign i hi) hs,?_⟩
    rw [mul_assoc, ← mul_add, hz, mul_zero]

/-- A polygon edge defined by weak signed inequalities cuts out exactly one
segment in the global subdivision by the original unoriented forms. -/
theorem signedTrace_eq_subdividedEdge {ι : Type*}
    (forms : Finset ι) (slope offset sign : ι → ℝ) (lo hi : ℝ) (t₀ : ℝ)
    (hlo : lo < t₀) (hhi : t₀ < hi) (hsign : ∀ i ∈ forms, sign i ≠ 0)
    (hstrict : ∀ i ∈ forms, if slope i = 0 then sign i*offset i ≤ 0
      else sign i*(slope i*t₀ + offset i) < 0) :
    ∃ a b : ℝ, a < t₀ ∧ t₀ < b ∧
      {t | t ∈ Set.Icc lo hi ∧ ∀ i ∈ forms, sign i*(slope i*t + offset i) ≤ 0} = Set.Icc a b ∧
      (a,b) ∈ subdividedTrace forms slope offset lo hi := by
  obtain ⟨a,b,ha,hb,he,hsegment⟩ := feasibleTrace_eq_subdividedEdge forms
    (fun i => sign i*slope i) (fun i => sign i*offset i) lo hi t₀ hlo hhi (by
      intro i hi'
      simp only [mul_eq_zero, hsign i hi', false_or, mul_assoc, ← mul_add]
      exact hstrict i hi')
  refine ⟨a,b,ha,hb,?_,?_⟩
  · simpa only [feasibleTrace, mul_assoc, ← mul_add] using he
  · unfold subdividedTrace at hsegment ⊢
    rwa [traceCuts_scale_eq forms slope offset sign hsign] at hsegment


/-- Exact edge coordinates for a planar chamber restricted to one active
line. A form constant along the line may vanish identically, allowing
coincident trace equations with either orientation. -/
theorem planarEdge_eq_subdividedTrace {ι : Type*}
    (forms : Finset ι) (equation : ι → PlanarForm) (sign : ι → ℝ)
    (active : PlanarForm) (p : ℝ × ℝ) (lo hi t₀ : ℝ)
    (hlo : lo < t₀) (hhi : t₀ < hi) (hsign : ∀ i ∈ forms, sign i ≠ 0)
    (hstrict : ∀ i ∈ forms, if traceSlope active (equation i) = 0
      then sign i * planarEval (equation i) p ≤ 0
      else sign i * planarEval (equation i) (planarTracePoint active p t₀) < 0) :
    ∃ a b : ℝ, a < t₀ ∧ t₀ < b ∧
      {t | t ∈ Set.Icc lo hi ∧ ∀ i ∈ forms,
        sign i * planarEval (equation i) (planarTracePoint active p t) ≤ 0} = Set.Icc a b ∧
      (a,b) ∈ subdividedTrace forms (fun i => traceSlope active (equation i))
        (fun i => planarEval (equation i) p) lo hi := by
  simpa only [planarEval_tracePoint] using
    (signedTrace_eq_subdividedEdge forms (fun i => traceSlope active (equation i))
      (fun i => planarEval (equation i) p) sign lo hi t₀ hlo hhi hsign
      (by simpa only [planarEval_tracePoint] using hstrict))

end GoldbachAverageTraceEdges







