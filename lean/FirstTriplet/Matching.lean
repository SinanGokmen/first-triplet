import FirstTriplet.FermiLY

/-!
# The flip and the matching states

Let the modes be divided into two classes `C` and `Cᶜ` of equal size.  The *flip* exchanges
occupied and empty modes, with a sign that depends on the configuration; it is a symmetry of all
pair operators between `C` and `Cᶜ`.

For a perfect matching of `C` with `Cᶜ` there is a real Gaussian state in which the partners are
either both occupied or both empty, all with amplitude `±1`.  These states are even or odd under
the flip.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex

open scoped symmDiff

namespace FirstTriplet

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `1` on `C` and `-1` outside. -/
def cls (C : Finset ι) (i : ι) : ℝ := if i ∈ C then 1 else -1

lemma cls_sq (C : Finset ι) (i : ι) : cls C i * cls C i = 1 := by
  unfold cls; split_ifs <;> norm_num

/-! ### The flip -/

/-- The flip: exchange of occupied and empty modes, with signs. -/
def flipF (C : Finset ι) : (Finset ι → ℝ) →ₗ[ℝ] (Finset ι → ℝ) :=
  dia (fun i => cls C i * jw ℝ i univ) ∘ₗ shift univ

lemma flipF_apply (C : Finset ι) (ψ : Finset ι → ℝ) (S : Finset ι) :
    flipF C ψ S = (∏ i ∈ S, (cls C i * jw ℝ i univ)) * ψ Sᶜ := by
  have h : S ∆ univ = Sᶜ := by ext x; simp [mem_symmDiff]
  change (∏ i ∈ S, (cls C i * jw ℝ i univ)) * ψ (S ∆ univ) = _
  rw [h]

private lemma theta_sq (C : Finset ι) (i : ι) :
    (cls C i * jw ℝ i univ) * (cls C i * jw ℝ i univ) = 1 := by
  calc _ = (cls C i * cls C i) * (jw ℝ i univ * jw ℝ i univ) := by ring
    _ = 1 := by rw [cls_sq, jw_sq, one_mul]

lemma flipF_ann (C : Finset ι) (i : ι) (ψ : Finset ι → ℝ) :
    flipF C (ann i ψ) = cls C i • cre i (flipF C ψ) := by
  change dia _ (shift univ (ann i ψ)) = cls C i • cre i (dia _ (shift univ ψ))
  rw [shift_ann, ite_eq_left (mem_univ i), map_smul, ← cre_dia, smul_smul]
  congr 1
  rw [mul_comm (cls C i), ← mul_assoc, jw_sq, one_mul]

lemma flipF_cre (C : Finset ι) (i : ι) (ψ : Finset ι → ℝ) :
    flipF C (cre i ψ) = cls C i • ann i (flipF C ψ) := by
  change dia _ (shift univ (cre i ψ)) = cls C i • ann i (dia _ (shift univ ψ))
  rw [shift_cre, ite_eq_left (mem_univ i), map_smul, ann_dia, smul_smul, ← mul_assoc, cls_sq,
    one_mul]

lemma flipF_pairOp {C : Finset ι} {u v : ι} (hu : u ∈ C) (hv : v ∉ C) (ψ : Finset ι → ℝ) :
    flipF C (pairOp u v ψ) = pairOp u v (flipF C ψ) := by
  have h1 : cls C u = 1 := by unfold cls; rw [ite_eq_left hu]
  have h2 : cls C v = -1 := by unfold cls; rw [ite_eq_right hv]
  rw [pairOp_apply, pairOp_apply, map_add, flipF_cre, flipF_cre, flipF_ann, flipF_ann, h1, h2,
    map_smul, map_smul, one_smul, one_smul, ann_ann u v, cre_cre v u]
  module

lemma flipF_eqOp (C : Finset ι) (u v : ι) (ψ : Finset ι → ℝ) :
    flipF C (eqOp u v ψ) = eqOp u v (flipF C ψ) := by
  ext S
  rw [flipF_apply, eqOp_apply, eqOp_apply, flipF_apply]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

lemma sum_card_lt : 2 * ∑ i : ι, (univ.filter (· < i)).card + Fintype.card ι
    = Fintype.card ι * Fintype.card ι := by
  have h1 : ∑ i : ι, (univ.filter (· < i)).card = ∑ i : ι, (univ.filter (i < ·)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have h2 : ∀ i : ι, (univ.filter (· < i)).card + (univ.filter (i < ·)).card + 1
      = Fintype.card ι := by
    intro i
    have h3 : (univ : Finset ι) = insert i (univ.filter (· < i) ∪ univ.filter (i < ·)) := by
      ext x; simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]
      rcases lt_trichotomy x i with h | h | h <;> simp [h]
    rw [← card_univ, h3, card_insert_of_notMem (by simp), card_union_of_disjoint, ← h3]
    rw [disjoint_filter]; intro x _ h; exact h.not_gt
  have h3 : ∑ i : ι, ((univ.filter (· < i)).card + (univ.filter (i < ·)).card + 1)
      = Fintype.card ι * Fintype.card ι := by
    rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, smul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, ← h1, sum_const, card_univ, smul_eq_mul, mul_one] at h3
  omega

/-- With classes of equal size the product of all signs in the flip is one. -/
lemma prod_theta {C : Finset ι} (hC : 2 * C.card = Fintype.card ι) :
    ∏ i, (cls C i * jw ℝ i univ) = 1 := by
  rw [prod_mul_distrib]
  have h1 : ∏ i, cls C i = (-1) ^ (Fintype.card ι - C.card) := by
    unfold cls
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    rw [← card_compl]; congr 1; ext x; simp
  have h2 : ∏ i : ι, jw ℝ i univ = (-1) ^ ∑ i : ι, (univ.filter (· < i)).card := by
    unfold jw; rw [prod_pow_eq_pow_sum]
  rw [h1, h2, ← pow_add]
  apply Even.neg_one_pow
  have h3 := sum_card_lt (ι := ι)
  set s := ∑ i : ι, (univ.filter (· < i)).card
  rw [← hC] at h3 ⊢
  refine ⟨C.card * C.card, ?_⟩
  have h4 : 2 * s + 2 * C.card = 4 * (C.card * C.card) := by rw [h3]; ring
  omega

lemma flipF_flipF {C : Finset ι} (hC : 2 * C.card = Fintype.card ι) (ψ : Finset ι → ℝ) :
    flipF C (flipF C ψ) = ψ := by
  ext S
  rw [flipF_apply, flipF_apply, compl_compl, ← mul_assoc, prod_mul_prod_compl, prod_theta hC,
    one_mul]

lemma sig_sq (C : Finset ι) (S : Finset ι) :
    (∏ i ∈ S, (cls C i * jw ℝ i univ)) * ∏ i ∈ S, (cls C i * jw ℝ i univ) = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => theta_sq C i

lemma dot_flipF {C : Finset ι} (hC : 2 * C.card = Fintype.card ι) (φ ψ : Finset ι → ℝ) :
    φ ⬝ᵥ flipF C ψ = flipF C φ ⬝ᵥ ψ := by
  unfold dotProduct
  rw [← Equiv.sum_comp (Function.Involutive.toPerm (compl : Finset ι → Finset ι)
    compl_involutive) fun S => φ S * flipF C ψ S]
  refine sum_congr rfl fun S _ => ?_
  change φ Sᶜ * flipF C ψ Sᶜ = _
  rw [flipF_apply, flipF_apply, compl_compl]
  have h1 := prod_mul_prod_compl S fun i => cls C i * jw ℝ i univ
  rw [prod_theta hC] at h1
  have h2 : ∏ i ∈ Sᶜ, (cls C i * jw ℝ i univ) = ∏ i ∈ S, (cls C i * jw ℝ i univ) := by
    calc _ = ((∏ i ∈ S, (cls C i * jw ℝ i univ)) * ∏ i ∈ S, (cls C i * jw ℝ i univ))
          * ∏ i ∈ Sᶜ, (cls C i * jw ℝ i univ) := by rw [sig_sq, one_mul]
      _ = _ := by rw [mul_assoc, h1, mul_one]
  rw [h2]; ring

/-! ### Matching states -/

/-- The relations that define the matching state of the involution `π`. -/
def Rel (C : Finset ι) (π : ι → ι) (φ : Finset ι → ℝ) : Prop :=
  ∀ i, ann i φ = cls C i • cre (π i) φ

variable {C : Finset ι} {π : ι → ι}

lemma exists_rel (hinv : Involutive π) (hπ : ∀ i, π i ∈ C ↔ i ∉ C) :
    ∃ φ : Finset ι → ℝ, φ ∅ = 1 ∧ Rel C π φ := by
  have key : ∀ T : Finset ι, T ⊆ C → ∃ φ : Finset ι → ℝ, φ ∅ = 1 ∧
      (∀ i, (i ∈ T ∨ π i ∈ T) → ann i φ = cls C i • cre (π i) φ) ∧
      ∀ i, ¬ (i ∈ T ∨ π i ∈ T) → ann i φ = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨vac ℝ, by simp [vac_apply], by simp, fun i _ => ann_vac i⟩
    | insert u T huT ih =>
      intro hT
      obtain ⟨φ, h0, h1, h2⟩ := ih ((subset_insert _ _).trans hT)
      have huC : u ∈ C := hT (mem_insert_self _ _)
      have hTC : T ⊆ C := (subset_insert _ _).trans hT
      set v := π u with hv
      have hvC : v ∉ C := fun h => (hπ u).mp h huC
      have hvu : π v = u := hinv u
      have huv : u ≠ v := fun h => hvC (h ▸ huC)
      have hvT : v ∉ T := fun h => hvC (hTC h)
      have hau : ann u φ = 0 := h2 u (by push Not; exact ⟨huT, hvT⟩)
      have hav : ann v φ = 0 := h2 v (by push Not; exact ⟨hvT, by rw [hvu]; exact huT⟩)
      have cu : cls C u = 1 := by unfold cls; rw [ite_eq_left huC]
      have cv : cls C v = -1 := by unfold cls; rw [ite_eq_right hvC]
      have hne : ∀ i, i ≠ u → i ≠ v → ann i (cre u (cre v φ)) = cre u (cre v (ann i φ)) := by
        intro i hiu hiv
        rw [ann_cre_of_ne hiu, ann_cre_of_ne hiv, map_neg, neg_neg]
      refine ⟨φ + cre u (cre v φ), ?_, ?_, ?_⟩
      · rw [Pi.add_apply, h0, cre_apply]; simp
      · intro i hi
        by_cases hiu : i = u
        · subst hiu
          rw [cu, one_smul, map_add, map_add, hau, zero_add, ann_cre_self, ann_cre_of_ne huv, hau,
            map_zero, neg_zero, map_zero, sub_zero, cre_cre v i, cre_self, map_zero, neg_zero,
            add_zero]
        · by_cases hiv : i = v
          · subst hiv
            rw [hvu, cv, map_add, map_add, hav, zero_add, ann_cre_of_ne huv.symm, ann_cre_self, hav,
              map_zero, sub_zero, cre_self, add_zero, neg_one_smul]
          · have hi' : i ∈ T ∨ π i ∈ T := by
              rcases hi with h | h
              · exact Or.inl ((mem_insert.mp h).resolve_left hiu)
              · refine Or.inr ((mem_insert.mp h).resolve_left fun h' => hiv ?_)
                rw [hv, ← h', hinv i]
            have h3 : π i ≠ u := fun h' => hiv (by rw [hv, ← h', hinv i])
            have h4 : π i ≠ v := fun h' => hiu (hinv.injective h')
            rw [map_add, hne i hiu hiv, h1 i hi', map_smul, map_smul, map_add, smul_add,
              cre_cre v (π i), map_neg, cre_cre u (π i), neg_neg]
      · intro i hi
        push Not at hi
        have hiu : i ≠ u := fun h => hi.1 (by rw [h]; exact mem_insert_self _ _)
        have hiv : i ≠ v := fun h => hi.2 (by rw [h, hvu]; exact mem_insert_self _ _)
        have h3 : ann i φ = 0 := h2 i (by
          push Not
          exact ⟨fun h => hi.1 (mem_insert_of_mem h), fun h => hi.2 (mem_insert_of_mem h)⟩)
        rw [map_add, hne i hiu hiv, h3, map_zero, map_zero, add_zero]
  obtain ⟨φ, h0, h1, -⟩ := key C (Subset.refl C)
  refine ⟨φ, h0, fun i => h1 i ?_⟩
  by_cases hi : i ∈ C
  · exact Or.inl hi
  · exact Or.inr ((hπ i).mpr hi)

lemma toC_ne_zero {φ : Finset ι → ℝ} (h : φ ≠ 0) : toC φ ≠ 0 := by
  intro h1; apply h; ext S
  have := congrFun h1 S
  simpa [toC] using this

lemma Rel.gauss (hinv : Involutive π) {φ : Finset ι → ℝ} (h : Rel C π φ) (h0 : φ ≠ 0) :
    Gauss (toC φ) := by
  let q : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun p j => -((cls C (π j) : ℝ) : ℂ) * p (π j)
      map_add' := by intro p p'; ext j; simp only [Pi.add_apply]; ring
      map_smul' := by
        intro c p; ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨toC_ne_zero h0, q, fun p => ⟨?_, ?_⟩⟩
  · unfold fld
    rw [sum_add_distrib]
    have h1 : ∀ i, p i • ann i (toC φ) = (p i * (cls C i : ℝ)) • cre (π i) (toC φ) := by
      intro i
      rw [ann_toC, h i, cre_toC]
      ext S; simp only [toC, Pi.smul_apply, smul_eq_mul, ofReal_mul]; ring
    have h2 : ∑ j, q p j • cre j (toC φ) = ∑ i, q p (π i) • cre (π i) (toC φ) :=
      (Equiv.sum_comp hinv.toPerm fun j => q p j • cre j (toC φ)).symm
    rw [h2, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [h1, ← add_smul]
    have h3 : q p (π i) = -((cls C i : ℝ) : ℂ) * p i := by
      change -((cls C (π (π i)) : ℝ) : ℂ) * p (π (π i)) = _
      rw [hinv i]
    rw [h3]
    have : p i * (cls C i : ℝ) + -((cls C i : ℝ) : ℂ) * p i = 0 := by ring
    rw [this, zero_smul]
  · have h1 : ∀ j, normSq (q p j) = normSq (p (π j)) := by
      intro j
      change normSq (-((cls C (π j) : ℝ) : ℂ) * p (π j)) = _
      rw [normSq_mul, normSq_neg, normSq_ofReal, cls_sq, one_mul]
    rw [sum_congr rfl fun j _ => h1 j]
    exact (Equiv.sum_comp hinv.toPerm fun j => normSq (p j)).le

/-- The amplitude of a union of matched pairs is `±1`. -/
lemma Rel.abs_eq (hinv : Involutive π) (hπ : ∀ i, π i ∈ C ↔ i ∉ C) {φ : Finset ι → ℝ}
    (h : Rel C π φ) (h0 : φ ∅ = 1) (S : Finset ι) (hS : ∀ i ∈ S, π i ∈ S) : |φ S| = 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [h0, abs_one]
    · have hne : π i ≠ i := fun h' => by
        have := hπ i; rw [h'] at this; tauto
      have h1 := congrFun (h i) (S.erase i)
      have hT : π i ∈ S.erase i := mem_erase.mpr ⟨hne, hS i hi⟩
      rw [ann_apply, ite_eq_right (notMem_erase i S), insert_erase hi, Pi.smul_apply, cre_apply,
        ite_eq_left hT, smul_eq_mul] at h1
      have hc1 : (S.erase i).card = n - 1 := by rw [card_erase_of_mem hi, hn]
      have hc2 : ((S.erase i).erase (π i)).card = n - 1 - 1 := by rw [card_erase_of_mem hT, hc1]
      have hn1 : 1 ≤ n := by rw [← hn]; exact card_pos.mpr ⟨i, hi⟩
      have h2 := ih _ (by omega) ((S.erase i).erase (π i)) (by
        intro x hx
        simp only [mem_erase] at hx ⊢
        refine ⟨fun h' => hx.2.1 (hinv.injective h'), fun h' => hx.1 ?_, hS x hx.2.2⟩
        rw [← h', hinv x]) hc2
      have h4 : |cls C i| = 1 := by unfold cls; split_ifs <;> norm_num
      have h5 : ∀ (k : ι) (T : Finset ι), |jw ℝ k T| = 1 := fun k T => by unfold jw; rw [abs_pow]; simp
      have h3 := congrArg abs h1
      rw [abs_mul, abs_mul, abs_mul, h4, h5, h5, h2, one_mul, one_mul, one_mul] at h3
      exact h3

/-- A matching state is even or odd under the flip. -/
lemma Rel.flip (hC : 2 * C.card = Fintype.card ι) (hinv : Involutive π) {φ : Finset ι → ℝ}
    (h : Rel C π φ) (h0 : φ ∅ = 1) : ∃ c : ℝ, c * c = 1 ∧ flipF C φ = c • φ := by
  have hF : Rel C π (flipF C φ) := by
    intro j
    have h1 := congrArg (flipF C) (h (π j))
    rw [hinv j, flipF_ann, map_smul, flipF_cre] at h1
    have h2 : cls C (π j) ≠ 0 := by unfold cls; split_ifs <;> norm_num
    have h3 := smul_right_injective _ h2 h1
    rw [h3, smul_smul, cls_sq, one_smul]
  set c := flipF C φ ∅ with hc
  have hd : Rel C π (flipF C φ - c • φ) := by
    intro i
    rw [map_sub, map_sub, map_smul, map_smul, hF i, h i, smul_sub, smul_comm c]
  have hz : flipF C φ - c • φ = 0 := by
    by_contra hne
    have h1 := (hd.gauss hinv hne).empty_ne
    apply h1
    simp [toC, h0, ← hc]
  have h1 : flipF C φ = c • φ := sub_eq_zero.mp hz
  refine ⟨c, ?_, h1⟩
  have h2 := flipF_flipF hC φ
  rw [h1, map_smul, h1, smul_smul] at h2
  have := congrFun h2 ∅
  simpa [h0] using this

/-- The test states used in the forms. -/
structure Match (C : Finset ι) (φ : Finset ι → ℝ) : Prop where
  gauss : Gauss (toC φ)
  one : φ ∅ = 1
  flip : ∃ c : ℝ, c * c = 1 ∧ flipF C φ = c • φ

lemma exists_involution (hC : 2 * C.card = Fintype.card ι) {S : Finset ι}
    (hS : (S ∩ C).card = (S \ C).card) :
    ∃ π : ι → ι, Involutive π ∧ (∀ i, π i ∈ C ↔ i ∉ C) ∧ ∀ i ∈ S, π i ∈ S := by
  classical
  have hcard : ∀ b : Bool, Fintype.card {a : {x // x ∈ C} // decide ((a : ι) ∈ S) = b}
      = Fintype.card {a : {x // x ∉ C} // decide ((a : ι) ∈ S) = b} := by
    intro b
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ C)
        (fun x => decide (x ∈ S) = b)),
      Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∉ C)
        (fun x => decide (x ∈ S) = b)), Fintype.card_subtype, Fintype.card_subtype]
    cases b with
    | true =>
      have e1 : univ.filter (fun x => x ∈ C ∧ decide (x ∈ S) = true) = S ∩ C := by
        ext x; simp [and_comm]
      have e2 : univ.filter (fun x => x ∉ C ∧ decide (x ∈ S) = true) = S \ C := by
        ext x; simp [and_comm]
      rw [e1, e2, hS]
    | false =>
      have e1 : univ.filter (fun x => x ∈ C ∧ decide (x ∈ S) = false) = C \ S := by
        ext x; simp
      have e2 : univ.filter (fun x => x ∉ C ∧ decide (x ∈ S) = false) = Cᶜ \ S := by
        ext x; simp
      rw [e1, e2]
      have h1 := card_sdiff_add_card_inter C S
      have h2 := card_sdiff_add_card_inter Cᶜ S
      have h3 : Cᶜ ∩ S = S \ C := by ext x; simp [and_comm]
      rw [inter_comm C S] at h1
      rw [h3, card_compl] at h2
      omega
  let e : {x // x ∈ C} ≃ {x // x ∉ C} :=
    Equiv.ofFiberEquiv (f := fun a : {x // x ∈ C} => decide ((a : ι) ∈ S))
      (g := fun a : {x // x ∉ C} => decide ((a : ι) ∈ S))
      fun b => Fintype.equivOfCardEq (hcard b)
  have he : ∀ a, decide ((e a : ι) ∈ S) = decide ((a : ι) ∈ S) := fun a =>
    Equiv.ofFiberEquiv_map (f := fun a : {x // x ∈ C} => decide ((a : ι) ∈ S))
      (g := fun a : {x // x ∉ C} => decide ((a : ι) ∈ S)) _ a
  let π : ι → ι := fun i => if h : i ∈ C then (e ⟨i, h⟩ : ι) else (e.symm ⟨i, h⟩ : ι)
  have p1 : ∀ i (h : i ∈ C), π i = e ⟨i, h⟩ := fun i h => dite_eq_left h
  have p2 : ∀ i (h : i ∉ C), π i = e.symm ⟨i, h⟩ := fun i h => dite_eq_right h
  refine ⟨π, fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · by_cases h : i ∈ C
    · rw [p1 i h, p2 _ (e ⟨i, h⟩).2]; simp
    · rw [p2 i h, p1 _ (e.symm ⟨i, h⟩).2]; simp
  · by_cases h : i ∈ C
    · rw [p1 i h]; simp [h, (e ⟨i, h⟩).2]
    · rw [p2 i h]; simp [h, (e.symm ⟨i, h⟩).2]
  · by_cases h : i ∈ C
    · rw [p1 i h]
      have := he ⟨i, h⟩
      simpa [hi] using this
    · rw [p2 i h]
      have := he (e.symm ⟨i, h⟩)
      rw [Equiv.apply_symm_apply] at this
      simpa [hi] using this.symm

theorem exists_match (hC : 2 * C.card = Fintype.card ι) {S : Finset ι}
    (hS : (S ∩ C).card = (S \ C).card) : ∃ φ, Match C φ ∧ |φ S| = 1 := by
  obtain ⟨π, hinv, hπ, hπS⟩ := exists_involution hC hS
  obtain ⟨φ, h0, hφ⟩ := exists_rel hinv hπ
  have hne : φ ≠ 0 := fun h => by rw [h] at h0; simp at h0
  exact ⟨φ, ⟨hφ.gauss hinv hne, h0, hφ.flip hC hinv h0⟩,
    hφ.abs_eq hinv hπ h0 S hπS⟩

end FirstTriplet
