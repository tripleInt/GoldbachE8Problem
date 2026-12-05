import GoldbachAverageCrossing
import GoldbachAverageLens
import GoldbachAverageReverseOrders
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GoldbachAverageArcLenses

open GoldbachAverageIncidence GoldbachAverageCrossing GoldbachAverageLens

noncomputable section

abbrev Edge := ArcIndex Quadratic

/-- A lens together with the original consecutive arc on each of its graphs. -/
structure EnclosedLens (e : Edge × Edge) where
  upper : Edge
  lower : Edge
  upper_mem : upper ∈ ends e
  lower_mem : lower ∈ ends e
  lens : Lens upper.1 lower.1
  upper_encloses : upper.2.1 ≤ lens.left ∧ lens.right ≤ upper.2.2
  lower_encloses : lower.2.1 ≤ lens.left ∧ lens.right ≤ lower.2.2

theorem leading_ne_of_two_meetings {f g : Quadratic} {l r : ℝ} (hne : f ≠ g)
    (hlr : l < r) (hl : value f l = value g l) (hr : value f r = value g r) :
    f.1 ≠ g.1 := by
  intro hlead
  have h₁ : (f.2.1 - g.2.1) * l + (f.2.2 - g.2.2) = 0 := by
    unfold value at hl
    rw [hlead] at hl
    linear_combination hl
  have h₂ : (f.2.1 - g.2.1) * r + (f.2.2 - g.2.2) = 0 := by
    unfold value at hr
    rw [hlead] at hr
    linear_combination hr
  have hmul : (f.2.1 - g.2.1) * (r - l) = 0 := by
    linear_combination h₂ - h₁
  have hlin : f.2.1 - g.2.1 = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hlr).ne'
  rw [hlin, zero_mul, zero_add] at h₁
  exact hne (Prod.ext hlead (Prod.ext (sub_eq_zero.mp hlin) (sub_eq_zero.mp h₁)))

theorem enclosedLens_nonempty {C : Finset Quadratic} {times : Quadratic → Finset ℝ}
    {e g : Edge} (he : e ∈ consecutiveArcs C times) (hg : g ∈ consecutiveArcs C times)
    (h : arcConflict value e g) : Nonempty (EnclosedLens (e, g)) := by
  classical
  have hlt := (Finset.mem_filter.mp (mem_consecutiveArcs.mp he).2).2.1
  obtain ⟨l, r, hlr, hl, hr, hel, her, hgl, hgr⟩ := arcConflict_two_meetings hlt h
  have hne := leading_ne_of_two_meetings (arcConflict_curve_ne he hg h) hlr hl hr
  rcases lt_or_gt_of_ne hne with hfg | hgf
  · exact ⟨⟨e, g, by simp [ends], by simp [ends], ⟨l, r, hlr, hfg, hl, hr⟩,
      ⟨hel, her⟩, ⟨hgl, hgr⟩⟩⟩
  · exact ⟨⟨g, e, by simp [ends], by simp [ends], ⟨l, r, hlr, hgf, hl.symm, hr.symm⟩,
      ⟨hgl, hgr⟩, ⟨hel, her⟩⟩⟩

private theorem separate_of_distinct_enclosing_edges
    {C : Finset Quadratic} {times : Quadratic → Finset ℝ}
    {e g : Edge} {a b c d : Quadratic} {l₁ : Lens a b} {l₂ : Lens c d}
    (he : e ∈ consecutiveArcs C times) (hg : g ∈ consecutiveArcs C times)
    (hcurve : e.1 = g.1) (hne : e ≠ g)
    (heL : e.2.1 ≤ l₁.left ∧ l₁.right ≤ e.2.2)
    (hgL : g.2.1 ≤ l₂.left ∧ l₂.right ≤ g.2.2) : Separate l₁ l₂ := by
  by_contra h
  change ¬ (l₁.right ≤ l₂.left ∨ l₂.right ≤ l₁.left) at h
  have hcross₁ : l₂.left < l₁.right := lt_of_not_ge fun h' => h (Or.inl h')
  have hcross₂ : l₁.left < l₂.right := lt_of_not_ge fun h' => h (Or.inr h')
  have hmax : max l₁.left l₂.left < min l₁.right l₂.right :=
    max_lt (lt_min l₁.left_lt_right hcross₂) (lt_min hcross₁ l₂.left_lt_right)
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hmax
  have het : e.2.1 < t ∧ t < e.2.2 := ⟨(heL.1.trans (le_max_left _ _)).trans_lt ht₁,
    ht₂.trans_le ((min_le_left _ _).trans heL.2)⟩
  have hgt : g.2.1 < t ∧ t < g.2.2 := ⟨(hgL.1.trans (le_max_right _ _)).trans_lt ht₁,
    ht₂.trans_le ((min_le_right _ _).trans hgL.2)⟩
  apply hne
  apply Prod.ext hcurve
  exact consecutive_eq_of_common_interior (mem_consecutiveArcs.mp he).2
    (by rw [hcurve]; exact (mem_consecutiveArcs.mp hg).2) het hgt

theorem enclosedLenses_separate_of_same_upper
    {C : Finset Quadratic} {times : Quadratic → Finset ℝ} {e g : Edge × Edge}
    (l₁ : EnclosedLens e) (l₂ : EnclosedLens g)
    (he : ∀ x ∈ ends e, x ∈ consecutiveArcs C times)
    (hg : ∀ x ∈ ends g, x ∈ consecutiveArcs C times)
    (hdisj : Disjoint (ends e) (ends g)) (hsame : l₁.upper.1 = l₂.upper.1) :
    Separate l₁.lens l₂.lens := by
  apply separate_of_distinct_enclosing_edges (he _ l₁.upper_mem) (hg _ l₂.upper_mem)
    hsame _ l₁.upper_encloses l₂.upper_encloses
  intro heq
  exact (Finset.disjoint_left.mp hdisj) l₁.upper_mem (heq.symm ▸ l₂.upper_mem)

theorem enclosedLenses_separate_of_same_lower
    {C : Finset Quadratic} {times : Quadratic → Finset ℝ} {e g : Edge × Edge}
    (l₁ : EnclosedLens e) (l₂ : EnclosedLens g)
    (he : ∀ x ∈ ends e, x ∈ consecutiveArcs C times)
    (hg : ∀ x ∈ ends g, x ∈ consecutiveArcs C times)
    (hdisj : Disjoint (ends e) (ends g)) (hsame : l₁.lower.1 = l₂.lower.1) :
    Separate l₁.lens l₂.lens := by
  apply separate_of_distinct_enclosing_edges (he _ l₁.lower_mem) (hg _ l₂.lower_mem)
    hsame _ l₁.lower_encloses l₂.lower_encloses
  intro heq
  exact (Finset.disjoint_left.mp hdisj) l₁.lower_mem (heq.symm ▸ l₂.lower_mem)

theorem lenses_not_separate_of_same_keys {a b c d : Quadratic}
    (l₁ : Lens a b) (l₂ : Lens c d) (ha : a = c) (hb : b = d) : ¬ Separate l₁ l₂ := by
  intro hs
  rcases hs with hs | hs
  · have hlt : l₁.right < l₂.right := hs.trans_lt l₂.left_lt_right
    have heq := l₁.value_sub_factor l₂.right
    have hval : value a l₂.right = value b l₂.right := by
      simpa only [ha, hb] using l₂.agrees_right
    rw [hval, sub_self] at heq
    have hne := mul_ne_zero (mul_ne_zero (sub_neg.mpr l₁.leading_lt).ne
        (sub_pos.mpr (l₁.left_lt_right.trans hlt)).ne')
      (sub_pos.mpr hlt).ne'
    exact hne heq.symm
  · have hlt : l₂.right < l₁.right := hs.trans_lt l₁.left_lt_right
    have heq := l₂.value_sub_factor l₁.right
    have hval : value c l₁.right = value d l₁.right := by
      simpa only [← ha, ← hb] using l₁.agrees_right
    rw [hval, sub_self] at heq
    have hne := mul_ne_zero (mul_ne_zero (sub_neg.mpr l₂.leading_lt).ne
        (sub_pos.mpr (l₂.left_lt_right.trans hlt)).ne')
      (sub_pos.mpr hlt).ne'
    exact hne heq.symm

private def relabel {a b c d : Quadratic} (l : Lens a b) (ha : a = c) (hb : b = d) :
    Lens c d := by cases ha; cases hb; exact l

private theorem separate_relabel {a b c d a' b' c' d' : Quadratic}
    (l₁ : Lens a b) (l₂ : Lens c d)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    Separate (relabel l₁ ha hb) (relabel l₂ hc hd) ↔ Separate l₁ l₂ := by
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

/-- A finite table of lenses with at most one entry per oriented curve pair. -/
structure Table (C : Finset Quadratic) where
  entries : Finset (↥C × ↥C)
  lens : ∀ z : ↥entries, Lens z.val.1.val z.val.2.val
  separate : ∀ z w : ↥entries, z ≠ w →
    (z.val.1 = w.val.1 ∨ z.val.2 = w.val.2) → Separate (lens z) (lens w)

theorem table_of_matching {C : Finset Quadratic} {times : Quadratic → Finset ℝ}
    (M : Finset (Edge × Edge))
    (hm : ∀ e ∈ M, e.1 ∈ consecutiveArcs C times ∧ e.2 ∈ consecutiveArcs C times ∧
      arcConflict value e.1 e.2)
    (hd : ∀ e ∈ M, ∀ g ∈ M, e ≠ g → Disjoint (ends e) (ends g)) :
    ∃ T : Table C, T.entries.card = M.card := by
  classical
  let atEdge (e : ↥M) : EnclosedLens e.val :=
    Classical.choice (enclosedLens_nonempty (hm e e.property).1
      (hm e e.property).2.1 (hm e e.property).2.2)
  have hends (e : ↥M) (x : Edge) (hx : x ∈ ends e.val) :
      x ∈ consecutiveArcs C times := by
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (hm e e.property).1
    · exact (hm e e.property).2.1
  let key (e : ↥M) : ↥C × ↥C :=
    (⟨(atEdge e).upper.1,
       (mem_consecutiveArcs.mp (hends e _ (atEdge e).upper_mem)).1⟩,
     ⟨(atEdge e).lower.1,
       (mem_consecutiveArcs.mp (hends e _ (atEdge e).lower_mem)).1⟩)
  have hsep (e g : ↥M) (hne : e ≠ g) (h : (key e).1 = (key g).1 ∨ (key e).2 = (key g).2) :
      Separate (atEdge e).lens (atEdge g).lens := by
    have hdisj := hd e e.property g g.property (fun heq => hne (Subtype.ext heq))
    rcases h with hu | hl
    · exact enclosedLenses_separate_of_same_upper _ _ (hends e) (hends g) hdisj
        (congrArg Subtype.val hu)
    · exact enclosedLenses_separate_of_same_lower _ _ (hends e) (hends g) hdisj
        (congrArg Subtype.val hl)
  have hkey : Function.Injective key := by
    intro e g heq
    by_contra hne
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    exact lenses_not_separate_of_same_keys (atEdge e).lens (atEdge g).lens
      (congrArg Subtype.val h₁) (congrArg Subtype.val h₂) (hsep e g hne (Or.inl h₁))
  let entries := Finset.univ.image key
  have hex (z : ↥entries) : ∃ e : ↥M, key e = z.val := by
    obtain ⟨e, _, h⟩ := Finset.mem_image.mp z.property
    exact ⟨e, h⟩
  let owner (z : ↥entries) : ↥M := (hex z).choose
  have howner (z : ↥entries) : key (owner z) = z.val := (hex z).choose_spec
  let get (z : ↥entries) : Lens z.val.1.val z.val.2.val :=
    relabel (atEdge (owner z)).lens
      (congrArg (fun x : ↥C × ↥C => x.1.val) (howner z))
      (congrArg (fun x : ↥C × ↥C => x.2.val) (howner z))
  refine ⟨⟨entries, get, ?_⟩, ?_⟩
  · intro z w hne h
    have hne' : owner z ≠ owner w := by
      intro heq
      apply hne
      exact Subtype.ext ((howner z).symm.trans ((congrArg key heq).trans (howner w)))
    apply (separate_relabel _ _ _ _ _ _).mpr
    apply hsep _ _ hne'
    rw [howner z, howner w]
    exact h
  · exact (Finset.card_image_of_injective _ hkey).trans (by simp)

noncomputable def Table.row {C : Finset Quadratic} (T : Table C) (i : ↥C) : Finset ↥C := by
  classical
  exact Finset.univ.filter fun j => (i, j) ∈ T.entries

theorem Table.mem_row {C : Finset Quadratic} (T : Table C) (i a : ↥C) :
    a ∈ T.row i ↔ (i, a) ∈ T.entries := by
  classical
  simp [Table.row]

def Table.entryAt {C : Finset Quadratic} (T : Table C) {i a : ↥C}
    (h : a ∈ T.row i) : ↥T.entries :=
  ⟨(i, a), (T.mem_row i a).mp h⟩

noncomputable def Table.key {C : Finset Quadratic} (T : Table C) (i a : ↥C) : ℝ := by
  classical
  exact if h : a ∈ T.row i then (T.lens (T.entryAt h)).mid else 0

theorem Table.key_of_mem {C : Finset Quadratic} (T : Table C) {i a : ↥C}
    (h : a ∈ T.row i) : T.key i a = (T.lens (T.entryAt h)).mid := by
  classical
  unfold Table.key
  rw [dite_eq_left h]

theorem Table.key_injective {C : Finset Quadratic} (T : Table C) (i : ↥C) :
    Set.InjOn (T.key i) (T.row i : Set ↥C) := by
  intro a ha b hb hab
  change a ∈ T.row i at ha
  change b ∈ T.row i at hb
  by_contra hn
  have hne : T.entryAt ha ≠ T.entryAt hb :=
    fun heq => hn (congrArg (fun e : ↥T.entries => e.val.2) heq)
  have hs := T.separate _ _ hne (Or.inl rfl)
  rw [T.key_of_mem ha, T.key_of_mem hb] at hab
  exact (mid_lt_or_lt_of_separate hs).elim (fun h => h.ne hab) (fun h => h.ne' hab)

theorem Table.mass {C : Finset Quadratic} (T : Table C) :
    ∑ i : ↥C, (T.row i).card = T.entries.card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun z _ => (z.1, z.2))
  · intro z hz
    exact (T.mem_row _ _).mp (Finset.mem_sigma.mp hz).2
  · rintro ⟨a, x⟩ _ ⟨b, y⟩ _ h
    cases h
    rfl
  · intro z hz
    exact ⟨⟨z.1, z.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (T.mem_row _ _).mpr hz⟩, rfl⟩

private theorem Table.precedes_of_key_lt {C : Finset Quadratic} (T : Table C)
    {i a b : ↥C} (ha : a ∈ T.row i) (hb : b ∈ T.row i) (h : T.key i a < T.key i b) :
    Precedes (T.lens (T.entryAt ha)) (T.lens (T.entryAt hb)) := by
  have hab : a ≠ b := by
    intro heq
    subst b
    exact (lt_irrefl _) h
  have hn : T.entryAt ha ≠ T.entryAt hb :=
    fun heq => hab (congrArg (fun e : ↥T.entries => e.val.2) heq)
  rcases T.separate _ _ hn (Or.inl rfl) with h₁ | h₂
  · exact h₁
  · rw [T.key_of_mem ha, T.key_of_mem hb] at h
    exact (lt_asymm h (mid_lt_of_precedes h₂)).elim

theorem Table.no_common_triple {C : Finset Quadratic} (T : Table C) :
    ∀ i j : ↥C, i ≠ j →
      ∀ a ∈ T.row i ∩ T.row j, ∀ b ∈ T.row i ∩ T.row j, ∀ c ∈ T.row i ∩ T.row j,
      T.key i a < T.key i b → T.key j a < T.key j b →
      T.key i b < T.key i c → T.key j b < T.key j c → False := by
  classical
  intro i j hij a ha b hb c hc hai haj hbi hbj
  have hs (x : ↥C) (hxi : x ∈ T.row i) (hxj : x ∈ T.row j) :
      Separate (T.lens (T.entryAt hxi)) (T.lens (T.entryAt hxj)) := by
    have hn : T.entryAt hxi ≠ T.entryAt hxj :=
      fun h => hij (congrArg (fun e : ↥T.entries => e.val.1) h)
    exact T.separate _ _ hn (Or.inr rfl)
  obtain ⟨haᵢ, haⱼ⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbᵢ, hbⱼ⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcᵢ, hcⱼ⟩ := Finset.mem_inter.mp hc
  exact no_three_common_order (T.precedes_of_key_lt haᵢ hbᵢ hai)
    (T.precedes_of_key_lt hbᵢ hcᵢ hbi) (T.precedes_of_key_lt haⱼ hbⱼ haj)
    (T.precedes_of_key_lt hbⱼ hcⱼ hbj) (hs a haᵢ haⱼ) (hs b hbᵢ hbⱼ) (hs c hcᵢ hcⱼ)

/-- The loss of a disjoint conflict matching is at most a constant times the
three-halves power of the number of distinct quadratic graphs. -/
theorem matching_card_le {C : Finset Quadratic} {times : Quadratic → Finset ℝ}
    (M : Finset (Edge × Edge))
    (hm : ∀ e ∈ M, e.1 ∈ consecutiveArcs C times ∧ e.2 ∈ consecutiveArcs C times ∧
      arcConflict value e.1 e.2)
    (hd : ∀ e ∈ M, ∀ g ∈ M, e ≠ g → Disjoint (ends e) (ends g)) :
    (M.card : ℝ) ≤ 46 * (C.card : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  obtain ⟨T, hcard⟩ := table_of_matching M hm hd
  have h := GoldbachAverageReverseOrders.ordered_key_bound T.row T.key T.key_injective
    T.no_common_triple C.card (by simp) (by simp)
  rw [← Nat.cast_sum, T.mass, hcard] at h
  by_contra! hn
  have hp : 0 ≤ 46 * (C.card : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hsq := (sq_lt_sq₀ hp (by positivity : (0 : ℝ) ≤ M.card)).mpr hn
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (3 / 2 * (2 : ℕ) : ℝ) = 3 by norm_num] at hsq
  norm_num [Real.rpow_natCast] at hsq
  nlinarith only [h, hsq, (by positivity : (0 : ℝ) ≤ (C.card : ℝ) ^ 3)]

end

end GoldbachAverageArcLenses

#print axioms GoldbachAverageArcLenses.matching_card_le
