import FirstTriplet.TwoSite

/-!
# Multi-affine polynomials attached to states

A state is a real function `ψ` on the finite sets of sites.  Its polynomial is
`poly ψ z = ∑ S, ψ S ∏ i ∈ S, z i`.  A pair `(ψ₁, ψ₂)` stands for the complex state `ψ₁ + I ψ₂`.
The pair has the *Lee–Yang property* `LY` if its polynomial has no zero in the open unit polydisc.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex ComplexConjugate

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The multi-affine polynomial of a real state. -/
noncomputable def poly (ψ : Finset V → ℝ) (z : V → ℂ) : ℂ :=
  ∑ S : Finset V, (ψ S : ℂ) * ∏ i ∈ S, z i

/-- The part of `ψ` without the site `i`. -/
def loF (i : V) (ψ : Finset V → ℝ) : Finset V → ℝ := fun S => if i ∈ S then 0 else ψ S

/-- The part of `ψ` with the site `i`, and `i` removed. -/
def hiF (i : V) (ψ : Finset V → ℝ) : Finset V → ℝ := fun S => if i ∈ S then 0 else ψ (insert i S)

/-- The polynomial of the complex state `ψ₁ + I ψ₂`. -/
noncomputable def cpoly (ψ₁ ψ₂ : Finset V → ℝ) (z : V → ℂ) : ℂ := poly ψ₁ z + I * poly ψ₂ z

/-- Lee–Yang property of the complex state `ψ₁ + I ψ₂`. -/
def LY (ψ₁ ψ₂ : Finset V → ℝ) : Prop := ∀ z : V → ℂ, (∀ i, ‖z i‖ < 1) → cpoly ψ₁ ψ₂ z ≠ 0

/-- Complement of all occupations. -/
def flip (ψ : Finset V → ℝ) : Finset V → ℝ := fun S => ψ Sᶜ

lemma poly_add (ψ φ : Finset V → ℝ) (z : V → ℂ) : poly (ψ + φ) z = poly ψ z + poly φ z := by
  simp [poly, add_mul, Finset.sum_add_distrib]

lemma poly_smul (a : ℝ) (ψ : Finset V → ℝ) (z : V → ℂ) : poly (a • ψ) z = a * poly ψ z := by
  simp [poly, Finset.mul_sum, mul_assoc]

lemma poly_sub (ψ φ : Finset V → ℝ) (z : V → ℂ) : poly (ψ - φ) z = poly ψ z - poly φ z := by
  simp [poly, sub_mul, Finset.sum_sub_distrib]

lemma loF_add (i : V) (ψ φ : Finset V → ℝ) : loF i (ψ + φ) = loF i ψ + loF i φ := by
  ext S; by_cases h : i ∈ S <;> simp [loF, h]

lemma hiF_add (i : V) (ψ φ : Finset V → ℝ) : hiF i (ψ + φ) = hiF i ψ + hiF i φ := by
  ext S; by_cases h : i ∈ S <;> simp [hiF, h]

lemma loF_smul (i : V) (a : ℝ) (ψ : Finset V → ℝ) : loF i (a • ψ) = a • loF i ψ := by
  ext S; by_cases h : i ∈ S <;> simp [loF, h]

lemma hiF_smul (i : V) (a : ℝ) (ψ : Finset V → ℝ) : hiF i (a • ψ) = a • hiF i ψ := by
  ext S; by_cases h : i ∈ S <;> simp [hiF, h]

lemma loF_sub (i : V) (ψ φ : Finset V → ℝ) : loF i (ψ - φ) = loF i ψ - loF i φ := by
  ext S; by_cases h : i ∈ S <;> simp [loF, h]

lemma hiF_sub (i : V) (ψ φ : Finset V → ℝ) : hiF i (ψ - φ) = hiF i ψ - hiF i φ := by
  ext S; by_cases h : i ∈ S <;> simp [hiF, h]

lemma loF_loF (i : V) (ψ : Finset V → ℝ) : loF i (loF i ψ) = loF i ψ := by
  ext S; by_cases h : i ∈ S <;> simp [loF, h]

lemma hiF_loF (i : V) (ψ : Finset V → ℝ) : hiF i (loF i ψ) = 0 := by
  ext S; by_cases h : i ∈ S <;> simp [loF, hiF, h]

lemma loF_hiF (i : V) (ψ : Finset V → ℝ) : loF i (hiF i ψ) = hiF i ψ := by
  ext S; by_cases h : i ∈ S <;> simp [loF, hiF, h]

lemma hiF_hiF (i : V) (ψ : Finset V → ℝ) : hiF i (hiF i ψ) = 0 := by
  ext S; by_cases h : i ∈ S <;> simp [hiF, h]

@[simp] lemma poly_zero (z : V → ℂ) : poly (0 : Finset V → ℝ) z = 0 := by simp [poly]

/-- Split a sum over all sets according to whether the site `i` is occupied. -/
lemma sum_split {M : Type*} [AddCommMonoid M] (i : V) (f : Finset V → M) :
    ∑ S, f S = ∑ S with i ∉ S, (f S + f (insert i S)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_not_add_sum_filter _ (fun S => i ∈ S) f]
  congr 1
  refine Finset.sum_bij' (fun S _ => S.erase i) (fun S _ => insert i S) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S _; simp
  · intro S hS; simp at hS; simp [Finset.insert_erase hS]
  · intro S hS; simp at hS; simp [Finset.erase_insert hS]
  · intro S hS; simp at hS; simp [Finset.insert_erase hS]

lemma poly_update (ψ : Finset V → ℝ) (z : V → ℂ) (i : V) (x : ℂ) :
    poly ψ (update z i x) = poly (loF i ψ) z + x * poly (hiF i ψ) z := by
  unfold poly
  rw [sum_split i, sum_split i (fun S => ((loF i ψ S : ℝ) : ℂ) * ∏ k ∈ S, z k),
    sum_split i (fun S => ((hiF i ψ S : ℝ) : ℂ) * ∏ k ∈ S, z k), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : i ∉ S := by simpa using hS
  rw [Finset.prod_insert hS', Finset.prod_insert hS', Finset.prod_update_of_notMem hS',
    update_self]
  simp [loF, hiF, hS']
  ring

lemma poly_split (ψ : Finset V → ℝ) (z : V → ℂ) (i : V) :
    poly ψ z = poly (loF i ψ) z + z i * poly (hiF i ψ) z := by
  conv_lhs => rw [← update_eq_self i z]
  exact poly_update ψ z i (z i)

lemma poly_loF_update (ψ : Finset V → ℝ) (z : V → ℂ) (i : V) (x : ℂ) :
    poly (loF i ψ) (update z i x) = poly (loF i ψ) z := by
  rw [poly_update, loF_loF, hiF_loF]; simp

lemma poly_hiF_update (ψ : Finset V → ℝ) (z : V → ℂ) (i : V) (x : ℂ) :
    poly (hiF i ψ) (update z i x) = poly (hiF i ψ) z := by
  rw [poly_update, loF_hiF, hiF_hiF]; simp

lemma continuous_poly (ψ : Finset V → ℝ) : Continuous (poly ψ) := by
  unfold poly; fun_prop

lemma continuous_cpoly (ψ₁ ψ₂ : Finset V → ℝ) : Continuous (cpoly ψ₁ ψ₂) :=
  (continuous_poly ψ₁).add (continuous_const.mul (continuous_poly ψ₂))

lemma cpoly_split (ψ₁ ψ₂ : Finset V → ℝ) (z : V → ℂ) (i : V) :
    cpoly ψ₁ ψ₂ z = cpoly (loF i ψ₁) (loF i ψ₂) z + z i * cpoly (hiF i ψ₁) (hiF i ψ₂) z := by
  unfold cpoly; rw [poly_split ψ₁ z i, poly_split ψ₂ z i]; ring

lemma cpoly_update (ψ₁ ψ₂ : Finset V → ℝ) (z : V → ℂ) (i : V) (x : ℂ) :
    cpoly ψ₁ ψ₂ (update z i x)
      = cpoly (loF i ψ₁) (loF i ψ₂) z + x * cpoly (hiF i ψ₁) (hiF i ψ₂) z := by
  unfold cpoly; rw [poly_update, poly_update]; ring

/-- The closed unit polydisc is the closure of the open one. -/
lemma mem_closure_polydisc {z : V → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    z ∈ closure {w : V → ℂ | ∀ i, ‖w i‖ < 1} := by
  have e : {w : V → ℂ | ∀ i, ‖w i‖ < 1} = Set.pi Set.univ fun _ => Metric.ball (0 : ℂ) 1 := by
    ext w; simp
  rw [e, closure_pi_set]
  intro i _
  rw [closure_ball _ one_ne_zero]
  simpa using hz i

/-- For a Lee–Yang state the "occupied" part is dominated by the "empty" part
on the closed polydisc. -/
theorem LY.norm_hi_le_norm_lo {ψ₁ ψ₂ : Finset V → ℝ} (h : LY ψ₁ ψ₂) (i : V) {z : V → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖cpoly (hiF i ψ₁) (hiF i ψ₂) z‖ ≤ ‖cpoly (loF i ψ₁) (loF i ψ₂) z‖ := by
  refine le_on_closure (s := {w : V → ℂ | ∀ i, ‖w i‖ < 1})
    (f := fun w => ‖cpoly (hiF i ψ₁) (hiF i ψ₂) w‖) (g := fun w => ‖cpoly (loF i ψ₁) (loF i ψ₂) w‖)
    ?_ (continuous_cpoly _ _).norm.continuousOn (continuous_cpoly _ _).norm.continuousOn
    (mem_closure_polydisc hz)
  intro w hw
  refine norm_le_of_affine_ne_zero fun x hx => ?_
  have := h (update w i x) (fun k => by
    by_cases hk : k = i
    · subst hk; simpa using hx
    · simpa [hk] using hw k)
  rw [cpoly_update] at this
  intro h0; apply this; rw [← h0]; ring

/-- On the torus, a real state invariant under `flip` has `hi = (∏ z) conj lo`. -/
lemma poly_hiF_torus {ψ : Finset V → ℝ} (hψ : flip ψ = ψ) (i : V) {z : V → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) :
    poly (hiF i ψ) z = (∏ k ∈ univ.erase i, z k) * conj (poly (loF i ψ) z) := by
  unfold poly
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun S _ _ => univ.erase i \ S) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro S _ hS T _ hT hST
    have hS' : i ∉ S := by by_contra h; simp [hiF, h] at hS
    have hT' : i ∉ T := by by_contra h; simp [hiF, h] at hT
    have aux : ∀ U : Finset V, i ∉ U → univ.erase i \ (univ.erase i \ U) = U := by
      intro U hU
      exact Finset.sdiff_sdiff_eq_self (fun x hx => by
        simp; rintro rfl; exact hU hx)
    rw [← aux S hS', ← aux T hT', hST]
  · intro T _ hT
    have hT' : i ∉ T := by by_contra h; simp [loF, h] at hT
    have hsub : T ⊆ univ.erase i := fun x hx => by simp; rintro rfl; exact hT' hx
    refine ⟨univ.erase i \ T, mem_univ _, ?_, Finset.sdiff_sdiff_eq_self hsub⟩
    have hi : i ∉ univ.erase i \ T := by simp
    have e : insert i (univ.erase i \ T) = Tᶜ := by
      ext x; by_cases hx : x = i
      · subst hx; simp [hT']
      · simp [hx]
    have hv : ψ T ≠ 0 := by
      intro h0; apply hT; simp [loF, hT', h0]
    have hv' : ψ Tᶜ = ψ T := congrFun hψ T
    have hz0 : ∀ k, z k ≠ 0 := fun k => by
      rw [← norm_pos_iff, hz k]; exact one_pos
    simp only [hiF, hi, ite_false, e, hv']
    exact mul_ne_zero (by exact_mod_cast hv) (Finset.prod_ne_zero_iff.mpr fun k _ => hz0 k)
  · intro S _ hS
    have hS' : i ∉ S := by by_contra h; simp [hiF, h] at hS
    have hsub : S ⊆ univ.erase i := fun x hx => by simp; rintro rfl; exact hS' hx
    have hi : i ∉ univ.erase i \ S := by simp
    have e : (univ.erase i \ S)ᶜ = insert i S := by
      ext x; by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    have hv' : ψ (univ.erase i \ S) = ψ (insert i S) := by
      rw [← e]; exact (congrFun hψ _).symm
    simp only [hiF, loF, hi, hS', ite_false, hv', map_mul, Complex.conj_ofReal, map_prod]
    rw [← Finset.prod_sdiff hsub]
    have hc : ∀ k, z k * conj (z k) = 1 := fun k => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz k]; norm_num
    have : (∏ k ∈ univ.erase i \ S, z k) * ∏ k ∈ univ.erase i \ S, conj (z k) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => hc k
    linear_combination (-(ψ (insert i S) : ℂ) * ∏ k ∈ S, z k) * this

lemma poly_conj (ψ : Finset V → ℝ) (z : V → ℂ) :
    poly ψ (fun i => conj (z i)) = conj (poly ψ z) := by
  simp [poly, map_sum, map_mul, map_prod]

/-- A function that is quadratic in every coordinate and vanishes on the torus is zero. -/
lemma eq_zero_of_torus {g : (V → ℂ) → ℂ}
    (hg : ∀ z i, ∃ a b c : ℂ, ∀ x, g (update z i x) = a + b * x + c * x ^ 2)
    (h0 : ∀ z : V → ℂ, (∀ i, ‖z i‖ = 1) → g z = 0) (z : V → ℂ) : g z = 0 := by
  have key : ∀ s : Finset V, ∀ z : V → ℂ, (∀ i ∉ s, ‖z i‖ = 1) → g z = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro z hz; exact h0 z fun i => hz i (by simp)
    | insert j s hj ih =>
      intro z hz
      obtain ⟨a, b, c, habc⟩ := hg z j
      have hu : ∀ x : ℂ, ‖x‖ = 1 → a + b * x + c * x ^ 2 = 0 := by
        intro x hx
        rw [← habc]
        refine ih _ fun i hi => ?_
        by_cases hij : i = j
        · subst hij; simpa using hx
        · simpa [hij] using hz i (by simp [hij, hi])
      have e1 := hu 1 (by simp)
      have e2 := hu (-1) (by simp)
      have e3 := hu I (by simp)
      have hb : b = 0 := by linear_combination (e1 - e2) / 2
      have hac : a + c = 0 := by linear_combination (e1 + e2) / 2
      have hac' : a - c = 0 := by
        rw [hb] at e3; simp only [I_sq] at e3; linear_combination e3
      have ha : a = 0 := by linear_combination (hac + hac') / 2
      have hc : c = 0 := by linear_combination (hac - hac') / 2
      have := habc (z j)
      rw [update_eq_self] at this
      rw [this, ha, hb, hc]; ring
  exact key univ z fun i hi => absurd (mem_univ i) hi

/-- Value of the polynomial at a multiple of an indicator function. -/
lemma poly_indicator (ψ : Finset V → ℝ) (S : Finset V) (t : ℂ) :
    poly ψ (fun i => if i ∈ S then t else 0) = ∑ T ∈ S.powerset, (ψ T : ℂ) * t ^ T.card := by
  unfold poly
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
  · intro T hT
    simp only [mem_sdiff, mem_univ, true_and, mem_powerset, Finset.not_subset] at hT
    obtain ⟨x, hx, hxS⟩ := hT
    rw [Finset.prod_eq_zero hx (by simp [hxS]), mul_zero]
  · intro T hT
    rw [mem_powerset] at hT
    rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (hT hi)), Finset.prod_const]

/-- **Rigidity.** If `lo G · hi W = hi G · lo W` for every site and `G ∅ ≠ 0`,
then `W` is a multiple of `G`. -/
theorem rigidity {G W : Finset V → ℝ} (hG : G ∅ ≠ 0)
    (h : ∀ i z, poly (loF i G) z * poly (hiF i W) z = poly (hiF i G) z * poly (loF i W) z) :
    W = (W ∅ / G ∅) • G := by
  set c := W ∅ / G ∅ with hc
  set D := W - c • G with hD
  have hD0 : D ∅ = 0 := by simp [hD, hc, hG]
  have hDid : ∀ i z, poly (loF i G) z * poly (hiF i D) z = poly (hiF i G) z * poly (loF i D) z := by
    intro i z
    rw [hD, hiF_sub, loF_sub, hiF_smul, loF_smul, poly_sub, poly_sub, poly_smul, poly_smul]
    linear_combination h i z
  have key : ∀ n : ℕ, ∀ S : Finset V, S.card = n → D S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSn
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact hD0
      set S₀ := S.erase i with hS₀
      have hi₀ : i ∉ S₀ := by simp [hS₀]
      have hins : insert i S₀ = S := Finset.insert_erase hi
      have hcard : S₀.card + 1 = n := by rw [← hSn, ← hins, Finset.card_insert_of_notMem hi₀]
      have hlo : ∀ t : ℂ, poly (loF i D) (fun k => if k ∈ S₀ then t else 0) = 0 := by
        intro t
        rw [poly_indicator]
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [mem_powerset] at hT
        have hiT : i ∉ T := fun h => hi₀ (hT h)
        have : D T = 0 := ih T.card (by have := Finset.card_le_card hT; omega) T rfl
        simp [loF, hiT, this]
      have hhi : ∀ t : ℂ, poly (hiF i D) (fun k => if k ∈ S₀ then t else 0)
          = D S * t ^ S₀.card := by
        intro t
        rw [poly_indicator]
        rw [Finset.sum_eq_single S₀]
        · simp [hiF, hi₀, hins]
        · intro T hT hne
          rw [mem_powerset] at hT
          have hiT : i ∉ T := fun h => hi₀ (hT h)
          have hlt : T.card < S₀.card := Finset.card_lt_card (hT.ssubset_of_ne hne)
          have : D (insert i T) = 0 :=
            ih (insert i T).card (by rw [Finset.card_insert_of_notMem hiT]; omega) _ rfl
          simp [hiF, hiT, this]
        · intro h; simp at h
      -- the lower part of `G` does not vanish for small `t`
      have hcont : Continuous fun t : ℝ =>
          poly (loF i G) (fun k => if k ∈ S₀ then (t : ℂ) else 0) := by
        refine (continuous_poly _).comp (continuous_pi fun k => ?_)
        by_cases hk : k ∈ S₀
        · simpa [hk] using Complex.continuous_ofReal
        · simpa [hk] using continuous_const
      have h00 : poly (loF i G) (fun k => if k ∈ S₀ then ((0 : ℝ) : ℂ) else 0) ≠ 0 := by
        rw [poly_indicator, Finset.sum_eq_single ∅]
        · simpa [loF] using hG
        · intro T _ hT
          have : T.card ≠ 0 := by simpa using hT
          simp [this]
        · intro h; simp at h
      have hev : ∀ᶠ t : ℝ in nhds (0 : ℝ),
          poly (loF i G) (fun k => if k ∈ S₀ then (t : ℂ) else 0) ≠ 0 :=
        hcont.continuousAt.eventually_ne h00
      obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ,
          poly (loF i G) (fun k => if k ∈ S₀ then (t : ℂ) else 0) ≠ 0 ∧ t ≠ 0 := by
        have h1 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) {0}ᶜ,
            poly (loF i G) (fun k => if k ∈ S₀ then (t : ℂ) else 0) ≠ 0 :=
          hev.filter_mono nhdsWithin_le_nhds
        obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨t, h2, h3⟩
      have := hDid i (fun k => if k ∈ S₀ then (t : ℂ) else 0)
      rw [hlo, hhi, mul_zero] at this
      have h1 := (mul_eq_zero.mp this).resolve_left ht
      have h2 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (by exact_mod_cast ht0))
      exact_mod_cast h2
  ext S
  have := key S.card S rfl
  simp only [hD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

end FirstTriplet
