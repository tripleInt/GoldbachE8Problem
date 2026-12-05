import GoldbachAverageTranslation

open scoped BigOperators

namespace GoldbachAverageVertexBoundary

/-- Count ordered triples chosen from three disjoint blocks of each fibre.
Two distinct fibres share at most two elements, so the same triple cannot
be charged to two fibres. -/
theorem sum_block_cube_le {α β : Type*} [DecidableEq β]
    (F : Finset α) (U : Finset β) (pts : α → Finset β)
    (hsub : ∀ a ∈ F, pts a ⊆ U)
    (hpair : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (pts a ∩ pts b).card ≤ 2) :
    ∑ a ∈ F, ((pts a).card / 3)^3 ≤ U.card^3 := by
  classical
  let d := fun a => (pts a).card/3
  let P := U.image some
  let T := F.sigma fun a => Finset.range (d a) ×ˢ Finset.range (d a) ×ˢ Finset.range (d a)
  let e (a : α) := Fintype.equivFinOfCardEq (Fintype.card_coe (pts a))
  let p (a : α) (i : ℕ) : Option β :=
    if h : i < (pts a).card then some ((e a).symm ⟨i,h⟩).val else none
  have hms (a) (i) (hi : i < (pts a).card) : p a i ∈ (pts a).image some := by
    rw [show p a i = some ((e a).symm ⟨i,hi⟩).val by simp only [p, dite_eq_left hi]]
    exact Finset.mem_image_of_mem _ ((e a).symm ⟨i,hi⟩).property
  have hpi (a) (i j) (hi : i < (pts a).card) (hj : j < (pts a).card)
      (h : p a i = p a j) : i = j := by
    simp only [p, dite_eq_left hi, dite_eq_left hj, Option.some.injEq] at h
    exact congrArg Fin.val ((e a).symm.injective (Subtype.ext h))
  let map (x : Sigma (fun _ : α => ℕ × ℕ × ℕ)) :=
    (p x.1 x.2.1, p x.1 (d x.1+x.2.2.1), p x.1 (2*d x.1+x.2.2.2))
  have hmem (x : Sigma (fun _ : α => ℕ × ℕ × ℕ)) (hx : x ∈ T) :
      x.1 ∈ F ∧ x.2.1 < d x.1 ∧ x.2.2.1 < d x.1 ∧ x.2.2.2 < d x.1 := by
    simpa only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] using hx
  have hind (x : Sigma (fun _ : α => ℕ × ℕ × ℕ)) (hx : x ∈ T) :
      x.2.1 < (pts x.1).card ∧ d x.1+x.2.2.1 < (pts x.1).card ∧
        2*d x.1+x.2.2.2 < (pts x.1).card := by
    obtain ⟨_, h₁,h₂,h₃⟩ := hmem x hx
    dsimp only [d] at h₁ h₂ h₃ ⊢
    omega
  have hmap : T.card ≤ (P ×ˢ P ×ˢ P).card := by
    apply Finset.card_le_card_of_injOn map
    · intro x hx
      obtain ⟨h₁,h₂,h₃⟩ := hind x hx
      have ha := hsub x.1 (hmem x hx).1
      exact Finset.mem_product.mpr ⟨Finset.image_subset_image ha (hms _ _ h₁),
        Finset.mem_product.mpr ⟨Finset.image_subset_image ha (hms _ _ h₂),
          Finset.image_subset_image ha (hms _ _ h₃)⟩⟩
    · intro x hx y hy hxy
      obtain ⟨h₁,h₂,h₃⟩ := hind x hx
      obtain ⟨j₁,j₂,j₃⟩ := hind y hy
      have heq₁ := congrArg Prod.fst hxy
      have heq₂ := congrArg (fun z => z.2.1) hxy
      have heq₃ := congrArg (fun z => z.2.2) hxy
      have hab : x.1 = y.1 := by
        by_contra hne
        have hC := hpair x.1 (hmem x hx).1 y.1 (hmem y hy).1 hne
        let S := ((pts x.1 ∩ pts y.1).image some : Finset (Option β))
        have hget {a b : ℕ} (ha : a < (pts x.1).card) (hb : b < (pts y.1).card)
            (he : p x.1 a = p y.1 b) : p x.1 a ∈ S := by
          obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp (hms x.1 a ha)
          obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp (hms y.1 b hb)
          have : u = v := Option.some.inj (heu.trans (he.trans hev.symm))
          subst v
          exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨hu,hv⟩, heu⟩
        let a := p x.1 x.2.1
        let b := p x.1 (d x.1+x.2.2.1)
        let c := p x.1 (2*d x.1+x.2.2.2)
        obtain ⟨_, hi₁,hi₂,hi₃⟩ := hmem x hx
        have ha : a ∈ S := hget h₁ j₁ heq₁
        have hb : b ∈ S := hget h₂ j₂ heq₂
        have hc : c ∈ S := hget h₃ j₃ heq₃
        have hne₁ : a ≠ b := fun h => by have := hpi _ _ _ h₁ h₂ h; omega
        have hne₂ : a ≠ c := fun h => by have := hpi _ _ _ h₁ h₃ h; omega
        have hne₃ : b ≠ c := fun h => by have := hpi _ _ _ h₂ h₃ h; omega
        have hin : ({a,b,c} : Finset (Option β)) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have ht := Finset.card_le_card hin
        have hs : S.card ≤ 2 := by
          dsimp [S]
          rwa [Finset.card_image_of_injective _ (Option.some_injective β)]
        have : ({a,b,c} : Finset (Option β)).card = 3 := by
          simp [hne₁,hne₂,hne₃]
        omega
      obtain ⟨a,u⟩ := x
      obtain ⟨b,v⟩ := y
      dsimp at hab
      subst b
      have hfirst := hpi a _ _ h₁ j₁ heq₁
      have hsecond := hpi a _ _ h₂ j₂ heq₂
      have hthird := hpi a _ _ h₃ j₃ heq₃
      change d a+u.2.1 = d a+v.2.1 at hsecond
      change 2*d a+u.2.2 = 2*d a+v.2.2 at hthird
      apply congrArg (Sigma.mk a)
      exact Prod.ext hfirst (Prod.ext (Nat.add_left_cancel hsecond) (Nat.add_left_cancel hthird))
  rw [show T.card = ∑ a ∈ F,
    ((Finset.range (d a)) ×ˢ (Finset.range (d a)) ×ˢ (Finset.range (d a))).card from Finset.card_sigma ..] at hmap
  simp only [Finset.card_product, Finset.card_range, P,
    Finset.card_image_of_injective _ (Option.some_injective β)] at hmap
  simpa [d, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmap

/-- Tangent-line estimate for the cube, summed over a finite set. -/
theorem sum_le_card_rpow_of_sum_cube {α : Type*} (F : Finset α) (x : α → ℝ) {m : ℝ}
    (hm : 0 < m) (hF : F.Nonempty) (hx : ∀ a ∈ F, 0 ≤ x a)
    (hcube : ∑ a ∈ F, (x a)^3 ≤ m^3) :
    ∑ a ∈ F, x a ≤ m*(F.card : ℝ)^(2/3 : ℝ) := by
  let n := (F.card : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Finset.card_pos.mpr hF
  let r := m/n^(1/3 : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hterm (a) (ha : a ∈ F) : 3*r^2*x a ≤ x a^3 + 2*r^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (x a-r)) (show 0 ≤ x a+2*r by linarith [hx a ha])]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hr3 : r^3*n = m^3 := by
    dsimp [r]
    rw [div_pow, ← Real.rpow_mul_natCast hn.le, show (1/3*(3 : ℕ) : ℝ)=1 by norm_num,
      Real.rpow_one]
    exact div_mul_cancel₀ _ hn.ne'
  have hn23 : n^(2/3 : ℝ) = r*n/m := by
    dsimp [r]
    have he : n^(2/3 : ℝ)*n^(1/3 : ℝ) = n := by
      rw [← Real.rpow_add hn, show (2/3+1/3 : ℝ)=1 by norm_num, Real.rpow_one]
    calc
      _ = n/n^(1/3 : ℝ) := (eq_div_iff (by positivity)).mpr he
      _ = _ := by field_simp
  change 3*r^2*(∑ a ∈ F, x a) ≤ (∑ a ∈ F, x a^3)+n*(2*r^3) at hsum
  apply (mul_le_mul_iff_right₀ (show 0 < 3*r^2 by positivity)).mp
  rw [hn23]
  have hrhs : (3*r^2)*(m*(r*n/m)) = 3*m^3 := by
    calc
      _ = 3*(r^3*n) := by field_simp
      _ = _ := by rw [hr3]
  rw [hrhs]
  linarith only [hsum, hcube, hr3]

theorem incidence_sum_le_vertex_bound {α β : Type*} [DecidableEq β]
    (F : Finset α) (U : Finset β) (pts : α → Finset β)
    (hsub : ∀ a ∈ F, pts a ⊆ U)
    (hpair : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (pts a ∩ pts b).card ≤ 2) :
    (∑ a ∈ F, ((pts a).card : ℝ)) ≤
      2*(F.card : ℝ)+3*(U.card : ℝ)*(F.card : ℝ)^(2/3 : ℝ) := by
  classical
  by_cases hF : F.Nonempty
  · by_cases hU : U.Nonempty
    · have hsum := sum_block_cube_le F U pts hsub hpair
      have h₁ := sum_le_card_rpow_of_sum_cube F (fun a => ((pts a).card/3 : ℕ))
        (show 0 < (U.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hU) hF
        (fun _ _ => by positivity) (by exact_mod_cast hsum)
      have hb : (∑ a ∈ F, ((pts a).card : ℝ)) ≤ ∑ a ∈ F,
          (2+3*((pts a).card/3 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        exact_mod_cast (show (pts a).card ≤ 2+3*((pts a).card/3) by omega)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hb
      linarith only [hb,h₁]
    · have hzero : ∑ a ∈ F, ((pts a).card : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have ht := Finset.card_le_card (hsub a ha)
        rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.card_empty] at ht
        have : (pts a).card = 0 := by omega
        simp [this]
      rw [hzero]
      positivity
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF, Real.zero_rpow]

/-- Scale the vertex estimate for a finite three-dimensional cutting. -/
theorem vertex_bound_at_cutting {v m n r A D : ℝ}
    (hv : 0 ≤ v) (hm : 0 ≤ m) (hr : 0 ≤ r) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hV : v ≤ A*D*r^3) (hR : r^3 ≤ n) :
    2*v+3*m*v^(2/3 : ℝ) ≤ (2*A+3*A^(2/3 : ℝ))*D*(m*r^2+n) := by
  have hD0 : 0 ≤ D := by linarith
  have hPow : D^(2/3 : ℝ) ≤ D := calc
    _ ≤ D^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
    _ = _ := Real.rpow_one _
  have h₁ : 2*v ≤ 2*A*D*n := by
    have hh := hV.trans (mul_le_mul_of_nonneg_left hR (mul_nonneg hA hD0))
    linarith only [hh]
  have h₂ : v^(2/3 : ℝ) ≤ A^(2/3 : ℝ)*D*r^2 := by
    calc
      _ ≤ (A*D*r^3)^(2/3 : ℝ) := Real.rpow_le_rpow hv hV (by norm_num)
      _ = A^(2/3 : ℝ)*D^(2/3 : ℝ)*r^2 := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA hD0,
          ← Real.rpow_natCast_mul hr, show ((3 : ℕ)*(2/3 : ℝ)) = 2 by norm_num, Real.rpow_ofNat]
      _ ≤ _ := by gcongr
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*m by positivity)
  have hn : 0 ≤ n := le_trans (by positivity) hR
  have hRhs₁ : 0 ≤ 2*A*D*(m*r^2) := by positivity
  have hRhs₂ : 0 ≤ 3*A^(2/3 : ℝ)*D*n := by positivity
  nlinarith only [h₁,h₃,hRhs₁,hRhs₂]

end GoldbachAverageVertexBoundary

#print axioms GoldbachAverageVertexBoundary.incidence_sum_le_vertex_bound
#print axioms GoldbachAverageVertexBoundary.vertex_bound_at_cutting
