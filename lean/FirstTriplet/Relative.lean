import FirstTriplet.FermiTerms
import FirstTriplet.Hole

/-!
# The Hubbard model as a fermionic generator

We measure occupations relative to the configuration `neel A` with spins up on `Aᶜ` and spins down
on `A`.  In these variables the hopping creates and annihilates pairs between the two classes of
modes, and the repulsion favours equal occupation of the two modes of an atom.  Hence minus the
Hamiltonian is, up to a constant, a sum of allowed terms (`shift_hubbard`, `fine_terms`), and the
general theorem applies (`second_level_hubbard`).
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The configuration with spins up on `Aᶜ` and spins down on `A`. -/
def neel (A : Finset V) : Finset (Mode V) := conf Aᶜ A

/-- The balanced configurations relative to `neel A`. -/
def Bal (A : Finset V) (S : Finset (Mode V)) : Prop :=
  ∑ x ∈ ups S, cls A x = 0 ∧ ∑ x ∈ dns S, cls A x = 0

/-! ### Counting -/

lemma sum_cls_eq (A α : Finset V) :
    ∑ x ∈ α, cls A x = ((α ∩ A).card : ℝ) - (α \ A).card := by
  unfold cls
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter]
  have : α.filter (fun x => x ∉ A) = α \ A := by ext x; simp
  rw [this]; ring

lemma card_real (α : Finset V) : (α.card : ℝ) = ∑ x, if x ∈ α then (1 : ℝ) else 0 := by
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

lemma card_symmDiff_compl (A α : Finset V) :
    ((α ∆ Aᶜ).card : ℝ) = (Aᶜ.card : ℝ) + ∑ x ∈ α, cls A x := by
  rw [card_real, card_real, ← sum_add_sum_compl α, ← sum_add_sum_compl α (fun x => if x ∈ Aᶜ then _ else _)]
  have h1 : ∀ x ∈ α, (if x ∈ α ∆ Aᶜ then (1 : ℝ) else 0) = (if x ∈ Aᶜ then 1 else 0) + cls A x := by
    intro x hx
    unfold cls
    by_cases hA : x ∈ A <;> simp [mem_symmDiff, hx, hA]
  have h2 : ∀ x ∈ αᶜ, (if x ∈ α ∆ Aᶜ then (1 : ℝ) else 0) = if x ∈ Aᶜ then 1 else 0 := by
    intro x hx
    rw [mem_compl] at hx
    by_cases hA : x ∈ A <;> simp [mem_symmDiff, hx, hA]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib]; ring

lemma card_symmDiff_self (A β : Finset V) :
    ((β ∆ A).card : ℝ) = (A.card : ℝ) - ∑ x ∈ β, cls A x := by
  have h1 := card_symmDiff_compl Aᶜ β
  rw [compl_compl] at h1
  rw [h1, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold cls; by_cases hA : x ∈ A <;> simp [hA]

lemma ups_symmDiff (S T : Finset (Mode V)) : ups (S ∆ T) = ups S ∆ ups T := by
  ext x; simp [mem_symmDiff]

lemma dns_symmDiff (S T : Finset (Mode V)) : dns (S ∆ T) = dns S ∆ dns T := by
  ext x; simp [mem_symmDiff]

/-- The balanced configurations are those with `n` spins up and `n` spins down. -/
lemma bal_iff {A : Finset V} {n : ℕ} (h1 : A.card = n) (h2 : Aᶜ.card = n) (S : Finset (Mode V)) :
    Bal A S ↔ (ups (S ∆ neel A)).card = n ∧ (dns (S ∆ neel A)).card = n := by
  unfold Bal neel
  rw [ups_symmDiff, dns_symmDiff, ups_conf, dns_conf]
  have e1 := card_symmDiff_compl A (ups S)
  have e2 := card_symmDiff_self A (dns S)
  rw [h2] at e1
  rw [h1] at e2
  constructor
  · rintro ⟨h3, h4⟩
    rw [h3, add_zero] at e1
    rw [h4, sub_zero] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  · rintro ⟨h3, h4⟩
    rw [h3] at e1
    rw [h4] at e2
    constructor <;> linarith

lemma ups_compl (S : Finset (Mode V)) : ups Sᶜ = (ups S)ᶜ := by ext x; simp

lemma dns_compl (S : Finset (Mode V)) : dns Sᶜ = (dns S)ᶜ := by ext x; simp

lemma sum_cls_univ {A : Finset V} (hA : 2 * A.card = Fintype.card V) : ∑ x, cls A x = 0 := by
  rw [sum_cls_eq, univ_inter]
  have h1 : (univ \ A).card = A.card := by
    rw [← compl_eq_univ_sdiff, card_compl]; omega
  rw [h1, sub_self]

lemma bal_empty (A : Finset V) : Bal A ∅ := by
  constructor
  · rw [show ups (∅ : Finset (Mode V)) = ∅ by ext x; simp, sum_empty]
  · rw [show dns (∅ : Finset (Mode V)) = ∅ by ext x; simp, sum_empty]

lemma bal_compl {A : Finset V} (hA : 2 * A.card = Fintype.card V) (S : Finset (Mode V)) :
    Bal A Sᶜ ↔ Bal A S := by
  have h : ∀ α : Finset V, ∑ x ∈ αᶜ, cls A x = -∑ x ∈ α, cls A x := by
    intro α
    have := sum_add_sum_compl α (cls A)
    rw [sum_cls_univ hA] at this
    linarith
  unfold Bal
  rw [ups_compl, dns_compl, h, h, neg_eq_zero, neg_eq_zero]

lemma bal_card {A : Finset V} {S : Finset (Mode V)} (h : Bal A S) :
    (S ∩ conf A A).card = (S \ conf A A).card := by
  have e1 : S ∩ conf A A = conf (ups S ∩ A) (dns S ∩ A) :=
    mode_ext (by simp) (by simp)
  have e2 : S \ conf A A = conf (ups S \ A) (dns S \ A) :=
    mode_ext (by simp) (by simp)
  obtain ⟨h1, h2⟩ := h
  rw [sum_cls_eq, sub_eq_zero, Nat.cast_inj] at h1 h2
  rw [e1, e2, card_conf, card_conf, h1, h2]

lemma ups_insert_up (x : V) (S : Finset (Mode V)) : ups (insert (up x) S) = insert x (ups S) := by
  ext y; simp [up_inj]

lemma dns_insert_up (x : V) (S : Finset (Mode V)) : dns (insert (up x) S) = dns S := by
  ext y; simp [dn_ne_up]

lemma ups_insert_dn (x : V) (S : Finset (Mode V)) : ups (insert (dn x) S) = ups S := by
  ext y; simp [up_ne_dn]

lemma dns_insert_dn (x : V) (S : Finset (Mode V)) : dns (insert (dn x) S) = insert x (dns S) := by
  ext y; simp [dn_inj]

lemma sum_cls_insert {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∉ A) {α : Finset V}
    (hx' : x ∉ α) (hy' : y ∉ α) : ∑ z ∈ insert x (insert y α), cls A z = ∑ z ∈ α, cls A z := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  rw [sum_insert (by simp [hxy, hx']), sum_insert hy']
  unfold cls
  rw [ite_eq_left hx, ite_eq_right hy]; ring

/-! ### The terms of the generator -/

/-- Minus the Hamiltonian relative to `neel A`, as a list of allowed terms. -/
noncomputable def terms (A : Finset V) (t : V → V → ℝ) (U : V → ℝ) :
    List (Op (Mode V) × Op (Mode V)) :=
  (univ : Finset (V × V)).toList.map (fun p => pairTerm (up p.1) (up p.2)
      (if p.1 ∈ A ∧ p.2 ∉ A then
        t p.1 p.2 * (jw ℝ (up p.1) (neel A) * jw ℝ (up p.2) (neel A)) else 0))
    ++ ((univ : Finset (V × V)).toList.map (fun p => pairTerm (dn p.1) (dn p.2)
      (if p.1 ∈ A ∧ p.2 ∉ A then
        -(t p.1 p.2 * (jw ℝ (dn p.1) (neel A) * jw ℝ (dn p.2) (neel A))) else 0))
    ++ (univ : Finset V).toList.map (fun x => eqTerm (up x) (dn x) (U x / 2)))

lemma sum_list_apply {ι κ : Type*} [Fintype κ] (s : Finset ι) (f : ι → (κ → ℝ) →ₗ[ℝ] (κ → ℝ))
    (φ : κ → ℝ) : (s.toList.map f).sum φ = ∑ i ∈ s, f i φ := by
  rw [Finset.sum_map_toList, LinearMap.sum_apply]

lemma terms_apply (A : Finset V) (t : V → V → ℝ) (U : V → ℝ) (φ : Finset (Mode V) → ℝ) :
    ((terms A t U).map Prod.fst).sum φ
      = ∑ p : V × V, (if p.1 ∈ A ∧ p.2 ∉ A then
          t p.1 p.2 * (jw ℝ (up p.1) (neel A) * jw ℝ (up p.2) (neel A)) else 0)
          • pairOp (up p.1) (up p.2) φ
        + (∑ p : V × V, (if p.1 ∈ A ∧ p.2 ∉ A then
          -(t p.1 p.2 * (jw ℝ (dn p.1) (neel A) * jw ℝ (dn p.2) (neel A))) else 0)
          • pairOp (dn p.1) (dn p.2) φ
        + ∑ x, (U x / 2) • eqOp (up x) (dn x) φ) := by
  unfold terms
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_map,
    List.map_map, List.map_map, LinearMap.add_apply, LinearMap.add_apply, sum_list_apply,
    sum_list_apply, sum_list_apply]
  rfl

/-- All terms are allowed. -/
theorem fine_terms (A : Finset V) (t : V → V → ℝ) {U : V → ℝ} (hU : ∀ x, 0 ≤ U x) :
    ∀ a ∈ terms A t U, Fine (conf A A) (Bal A) a := by
  intro a ha
  unfold terms at ha
  rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at ha
  rcases ha with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨x, _, rfl⟩
  · refine fine_pairTerm fun hτ => ?_
    have h : p.1 ∈ A ∧ p.2 ∉ A := by by_contra h; exact hτ (ite_eq_right h)
    refine ⟨by simp [h.1], by simp [h.2], fun S h1 h2 => ?_⟩
    unfold Bal
    rw [ups_insert_up, ups_insert_up, dns_insert_up, dns_insert_up,
      sum_cls_insert h.1 h.2 (by simpa using h1) (by simpa using h2)]
  · refine fine_pairTerm fun hτ => ?_
    have h : p.1 ∈ A ∧ p.2 ∉ A := by by_contra h; exact hτ (ite_eq_right h)
    refine ⟨by simp [h.1], by simp [h.2], fun S h1 h2 => ?_⟩
    unfold Bal
    rw [ups_insert_dn, ups_insert_dn, dns_insert_dn, dns_insert_dn,
      sum_cls_insert h.1 h.2 (by simpa using h1) (by simpa using h2)]
  · exact fine_eqTerm _ _ (by have := hU x; linarith)

/-! ### Change of variables -/

lemma shift_onsite (A : Finset V) (x : V) (ψ : Finset (Mode V) → ℝ) :
    shift (neel A) (onsite x ψ)
      = (1 / 4 : ℝ) • shift (neel A) ψ - (1 / 2 : ℝ) • eqOp (up x) (dn x) (shift (neel A) ψ) := by
  refine state_ext fun α β => ?_
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, eqOp_apply, shift_apply, shift_apply]
  unfold neel
  rw [conf_symmDiff, onsite_apply]
  simp only [up_mem_conf, dn_mem_conf, smul_eq_mul]
  have h : hlf x (α ∆ Aᶜ) * hlf x (β ∆ A)
      = 1 / 4 - 1 / 2 * if (x ∈ α ↔ x ∈ β) then (1 : ℝ) else 0 := by
    unfold hlf
    by_cases hA : x ∈ A <;> by_cases h1 : x ∈ α <;> by_cases h2 : x ∈ β <;>
      norm_num [mem_symmDiff, hA, h1, h2]
  rw [h]
  split_ifs <;> ring

lemma shift_hop {A : Finset V} {t : V → V → ℝ} (h : Alternant A t) (ψ : Finset (Mode V) → ℝ) :
    shift (neel A) (hop t ψ)
      = ∑ p : V × V, (if p.1 ∈ A ∧ p.2 ∉ A then
          t p.1 p.2 * (jw ℝ (up p.1) (neel A) * jw ℝ (up p.2) (neel A)) else 0)
          • pairOp (up p.1) (up p.2) (shift (neel A) ψ)
        + ∑ p : V × V, (if p.1 ∈ A ∧ p.2 ∉ A then
          -(t p.1 p.2 * (jw ℝ (dn p.1) (neel A) * jw ℝ (dn p.2) (neel A))) else 0)
          • pairOp (dn p.1) (dn p.2) (shift (neel A) ψ) := by
  set P := neel A with hP
  set φ := shift P ψ with hφ
  have m1 : ∀ x, up x ∈ P ↔ x ∉ A := fun x => by rw [hP]; unfold neel; simp
  have m2 : ∀ x, dn x ∈ P ↔ x ∈ A := fun x => by rw [hP]; unfold neel; simp
  set F : V × V → Finset (Mode V) → ℝ := fun p =>
    t p.1 p.2 • shift P (mv (up p.1) (up p.2) ψ + mv (dn p.1) (dn p.2) ψ) with hF
  have h1 : shift P (hop t ψ) = ∑ p : V × V, F p := by
    rw [hop_apply, map_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum]
    exact sum_congr rfl fun y _ => by rw [map_smul]
  have h2 : ∑ p : V × V, F p
      = ∑ p : V × V, if p.1 ∈ A ∧ p.2 ∉ A then F p + F p.swap else 0 := by
    have h3 : ∀ p : V × V, F p = (if p.1 ∈ A ∧ p.2 ∉ A then F p else 0)
        + if p.2 ∈ A ∧ p.1 ∉ A then F p else 0 := by
      intro p
      by_cases hx : p.1 ∈ A <;> by_cases hy : p.2 ∈ A
      · have : F p = 0 := by simp only [hF]; rw [h.bip _ _ (by simp [hx, hy]), zero_smul]
        simp [this]
      · simp [hx, hy]
      · simp [hx, hy]
      · have : F p = 0 := by simp only [hF]; rw [h.bip _ _ (by simp [hx, hy]), zero_smul]
        simp [this]
    rw [sum_congr rfl fun p _ => h3 p, sum_add_distrib]
    have h4 : ∑ p : V × V, (if p.2 ∈ A ∧ p.1 ∉ A then F p else 0)
        = ∑ p : V × V, if p.1 ∈ A ∧ p.2 ∉ A then F p.swap else 0 := by
      rw [← (Equiv.prodComm V V).sum_comp]; rfl
    rw [h4, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ A ∧ p.2 ∉ A
  swap
  · simp [hp]
  rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp]
  obtain ⟨hx, hy⟩ := hp
  have u1 : up p.1 ∉ P := by rw [m1]; simpa using hx
  have u2 : up p.2 ∈ P := (m1 _).mpr hy
  have d1 : dn p.1 ∈ P := (m2 _).mpr hx
  have d2 : dn p.2 ∉ P := by rwa [m2]
  simp only [hF, Prod.fst_swap, Prod.snd_swap, map_add, mv_apply, shift_cre, shift_ann, u1, u2, d1,
    d2, ite_true, ite_false, map_smul]
  rw [h.symm p.2 p.1, ← hφ, pairOp_apply, pairOp_apply, cre_cre (dn p.1), ann_ann (dn p.2)]
  module

/-- **The Hubbard Hamiltonian relative to the Néel configuration.** -/
theorem shift_hubbard {A : Finset V} {t : V → V → ℝ} (h : Alternant A t) (U : V → ℝ)
    (ψ : Finset (Mode V) → ℝ) :
    ((terms A t U).map Prod.fst).sum (shift (neel A) ψ)
      = (∑ x, U x / 4) • shift (neel A) ψ - shift (neel A) (hubbard t U ψ) := by
  rw [terms_apply, hubbard_apply, map_add, map_neg, map_sum, shift_hop h, sum_smul]
  have h1 : ∀ x, shift (neel A) (U x • onsite x ψ)
      = (U x / 4) • shift (neel A) ψ - (U x / 2) • eqOp (up x) (dn x) (shift (neel A) ψ) := by
    intro x; rw [map_smul, shift_onsite]; module
  simp only [h1, sum_sub_distrib]
  abel

/-! ### The flip in the two frames -/

lemma sg_symmDiff (A α β : Finset V) : sg A (α ∆ β) = sg A α * sg A β := by
  have h : ∀ γ : Finset V, sg A γ = ∏ x, if x ∈ γ then cls A x * jw ℝ x univ else 1 := by
    intro γ; unfold sg; rw [prod_ite_mem, univ_inter]
  rw [h, h, h, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  have h1 : (cls A x * jw ℝ x univ) * (cls A x * jw ℝ x univ) = 1 := by
    calc _ = (cls A x * cls A x) * (jw ℝ x univ * jw ℝ x univ) := by ring
      _ = 1 := by rw [cls_sq, jw_sq, one_mul]
  by_cases ha : x ∈ α <;> by_cases hb : x ∈ β <;> simp [mem_symmDiff, ha, hb, h1]

lemma flipF_shift {A : Finset V} (hA : 2 * A.card = Fintype.card V) (ψ : Finset (Mode V) → ℝ) :
    flipF (conf A A) (shift (neel A) ψ) = shift (neel A) (flipF (conf A A) ψ) := by
  refine state_ext fun α β => ?_
  rw [sg_flip hA, shift_apply, shift_apply]
  unfold neel
  rw [conf_symmDiff, conf_symmDiff, sg_flip hA, sg_symmDiff, sg_symmDiff]
  have e1 : (α ∆ Aᶜ)ᶜ = αᶜ ∆ Aᶜ := by ext x; simp only [mem_compl, mem_symmDiff]; tauto
  have e2 : (β ∆ A)ᶜ = βᶜ ∆ A := by ext x; simp only [mem_compl, mem_symmDiff]; tauto
  rw [e1, e2]
  have h1 := sg_compl hA A
  calc sg A α * (sg A β * ψ (conf (αᶜ ∆ Aᶜ) (βᶜ ∆ A)))
      = (sg A A * sg A Aᶜ) * (sg A α * (sg A β * ψ (conf (αᶜ ∆ Aᶜ) (βᶜ ∆ A)))) := by
        rw [h1, one_mul]
    _ = _ := by ring

/-- The Hamiltonian commutes with the flip. -/
theorem flip_hubbard {A : Finset V} {t : V → V → ℝ} (h : Alternant A t)
    (hA : 2 * A.card = Fintype.card V) {U : V → ℝ} (hU : ∀ x, 0 ≤ U x)
    (ψ : Finset (Mode V) → ℝ) :
    flipF (conf A A) (hubbard t U ψ) = hubbard t U (flipF (conf A A) ψ) := by
  have h1 : ∀ φ : Finset (Mode V) → ℝ, ((terms A t U).map Prod.fst).sum (flipF (conf A A) φ)
      = flipF (conf A A) (((terms A t U).map Prod.fst).sum φ) := by
    intro φ
    have h2 := fine_terms A t hU
    generalize terms A t U = L at h2 ⊢
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.add_apply, map_add,
        (h2 a List.mem_cons_self).flip1, ih fun b hb => h2 b (List.mem_cons_of_mem _ hb)]
  have h3 := h1 (shift (neel A) ψ)
  rw [flipF_shift hA, shift_hubbard h, shift_hubbard h, map_sub, map_smul, flipF_shift hA,
    flipF_shift hA] at h3
  have h4 := sub_right_injective h3
  have h5 := congrArg (shift (neel A)) h4
  rw [shift_shift, shift_shift] at h5
  exact h5.symm

/-! ### The second level -/

/-- If all states with `(n, n)` electrons that are odd under the flip have energy at least `E`,
then so do all states orthogonal to one single state. -/
theorem second_level_hubbard {A : Finset V} {t : V → V → ℝ} {U : V → ℝ} (h : Alternant A t)
    (hU : ∀ x, 0 ≤ U x) {n : ℕ} (h1 : A.card = n) (h2 : Aᶜ.card = n) {E : ℝ}
    (hodd : ∀ ψ ∈ (Sec n n : Submodule ℝ (Finset (Mode V) → ℝ)), flipF (conf A A) ψ = -ψ →
      E * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ hubbard t U ψ) :
    ∃ G ∈ (Sec n n : Submodule ℝ (Finset (Mode V) → ℝ)), ∀ w ∈ (Sec n n : Submodule ℝ _),
      G ⬝ᵥ w = 0 → E * (w ⬝ᵥ w) ≤ w ⬝ᵥ hubbard t U w := by
  have hA : 2 * A.card = Fintype.card V := by
    have := card_add_card_compl A; omega
  have hsec : ∀ ψ : Finset (Mode V) → ℝ,
      ψ ∈ (Sec n n : Submodule ℝ _) ↔ shift (neel A) ψ ∈ supp (Bal A) := by
    intro ψ
    rw [mem_supp, mem_supp]
    constructor
    · intro h3 S hS
      rw [shift_apply]
      exact h3 _ fun h4 => hS ((bal_iff h1 h2 S).mpr h4)
    · intro h3 S hS
      have h4 := h3 (S ∆ neel A) fun h5 => hS (by
        have := (bal_iff h1 h2 _).mp h5
        rwa [symmDiff_symmDiff_cancel_right] at this)
      rwa [shift_apply, symmDiff_symmDiff_cancel_right] at h4
  have hen : ∀ ψ : Finset (Mode V) → ℝ,
      shift (neel A) ψ ⬝ᵥ ((terms A t U).map Prod.fst).sum (shift (neel A) ψ)
        = (∑ x, U x / 4) * (ψ ⬝ᵥ ψ) - ψ ⬝ᵥ hubbard t U ψ := by
    intro ψ
    rw [shift_hubbard h, dotProduct_sub, dotProduct_smul, dot_shift, dot_shift, smul_eq_mul]
  obtain ⟨G, hG, hG'⟩ := fermi_second_level (C := conf A A) (Λ := Bal A)
    (by rw [card_conf, card_mode]; omega) (bal_empty A) (bal_compl hA) (fun S => bal_card)
    (fine_terms A t hU) (t := ∑ x, U x / 4 - E) (by
      rintro b ⟨hb, hbo⟩
      have e : b = shift (neel A) (shift (neel A) b) := (shift_shift _ _).symm
      have h3 := hodd (shift (neel A) b) ((hsec _).mpr (by rwa [shift_shift])) (by
        rw [flipF_shift hA, hbo, map_neg])
      have h4 := hen (shift (neel A) b)
      rw [shift_shift] at h4
      rw [h4, ← dot_shift (neel A) b b]
      linarith)
  refine ⟨shift (neel A) G, (hsec _).mpr (by rwa [shift_shift]), fun w hw hGw => ?_⟩
  have h3 := hG' (shift (neel A) w) ((hsec w).mp hw) (by
    rw [← dot_shift (neel A), shift_shift]; exact hGw)
  rw [hen, dot_shift] at h3
  linarith

end FirstTriplet
