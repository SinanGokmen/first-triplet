import FirstTriplet.Matching
import FirstTriplet.Variational
import Mathlib.Order.Sum.Order

/-!
# Electrons with spin

The modes of a molecule with the set `V` of atoms are `Mode V = V ⊕ₗ V`: an electron with spin up
or with spin down on one of the atoms.  All modes with spin up come before those with spin down.

A configuration is a pair of subsets of `V` (`conf α β`), so that a state is a real matrix
`ψ (conf α β)`.  In this file we translate the field operators into operations on the rows and
on the columns of this matrix.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

/-- The modes: one electron orbital per atom, with spin up or spin down. -/
abbrev Mode (V : Type*) := V ⊕ₗ V

variable {V : Type*}

/-- Spin up at the atom `x`. -/
def up (x : V) : Mode V := toLex (Sum.inl x)

/-- Spin down at the atom `x`. -/
def dn (x : V) : Mode V := toLex (Sum.inr x)

lemma up_inj {x y : V} : up x = up y ↔ x = y :=
  ⟨fun h => Sum.inl.inj (toLex.injective h), fun h => by rw [h]⟩

lemma dn_inj {x y : V} : dn x = dn y ↔ x = y :=
  ⟨fun h => Sum.inr.inj (toLex.injective h), fun h => by rw [h]⟩

lemma up_ne_dn (x y : V) : up x ≠ dn y := fun h => Sum.inl_ne_inr (toLex.injective h)

lemma dn_ne_up (x y : V) : dn x ≠ up y := fun h => Sum.inr_ne_inl (toLex.injective h)

lemma mode_cases (i : Mode V) : (∃ x, i = up x) ∨ ∃ x, i = dn x := by
  rcases h : ofLex i with x | x
  · exact Or.inl ⟨x, by rw [← toLex_ofLex i, h]; rfl⟩
  · exact Or.inr ⟨x, by rw [← toLex_ofLex i, h]; rfl⟩

/-- The configuration with spins up on `α` and spins down on `β`. -/
def conf (α β : Finset V) : Finset (Mode V) := (α.disjSum β).map toLex.toEmbedding

@[simp] lemma up_mem_conf {x : V} {α β : Finset V} : up x ∈ conf α β ↔ x ∈ α := by
  unfold conf up; simp

@[simp] lemma dn_mem_conf {x : V} {α β : Finset V} : dn x ∈ conf α β ↔ x ∈ β := by
  unfold conf dn; simp

lemma card_conf (α β : Finset V) : (conf α β).card = α.card + β.card := by
  unfold conf; rw [card_map, card_disjSum]

lemma prod_conf {M : Type*} [CommMonoid M] (f : Mode V → M) (α β : Finset V) :
    ∏ i ∈ conf α β, f i = (∏ x ∈ α, f (up x)) * ∏ x ∈ β, f (dn x) := by
  unfold conf; rw [prod_map, prod_disjSum]; rfl

lemma sum_conf {M : Type*} [AddCommMonoid M] (f : Mode V → M) (α β : Finset V) :
    ∑ i ∈ conf α β, f i = (∑ x ∈ α, f (up x)) + ∑ x ∈ β, f (dn x) := by
  unfold conf; rw [sum_map, sum_disjSum]; rfl

lemma mode_ext {S T : Finset (Mode V)} (h1 : ∀ x, up x ∈ S ↔ up x ∈ T)
    (h2 : ∀ x, dn x ∈ S ↔ dn x ∈ T) : S = T := by
  ext i
  rcases mode_cases i with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact h1 x
  · exact h2 x

section Fin

variable [Fintype V] [LinearOrder V]

/-- Decidable equality of modes is the one that belongs to their linear order. -/
instance (priority := 2000) modeDecidableEq : DecidableEq (Mode V) := LinearOrder.toDecidableEq

/-- The atoms that carry an electron with spin up. -/
def ups (S : Finset (Mode V)) : Finset V := univ.filter fun x => up x ∈ S

/-- The atoms that carry an electron with spin down. -/
def dns (S : Finset (Mode V)) : Finset V := univ.filter fun x => dn x ∈ S

@[simp] lemma mem_ups {x : V} {S : Finset (Mode V)} : x ∈ ups S ↔ up x ∈ S := by simp [ups]

@[simp] lemma mem_dns {x : V} {S : Finset (Mode V)} : x ∈ dns S ↔ dn x ∈ S := by simp [dns]

@[simp] lemma ups_conf (α β : Finset V) : ups (conf α β) = α := by ext; simp

@[simp] lemma dns_conf (α β : Finset V) : dns (conf α β) = β := by ext; simp

@[simp] lemma conf_ups_dns (S : Finset (Mode V)) : conf (ups S) (dns S) = S :=
  mode_ext (by simp) (by simp)

lemma insert_up (x : V) (α β : Finset V) : insert (up x) (conf α β) = conf (insert x α) β :=
  mode_ext (fun y => by simp [up_inj]) (fun y => by simp [dn_ne_up])

lemma insert_dn (x : V) (α β : Finset V) : insert (dn x) (conf α β) = conf α (insert x β) :=
  mode_ext (fun y => by simp [up_ne_dn]) (fun y => by simp [dn_inj])

lemma erase_up (x : V) (α β : Finset V) : (conf α β).erase (up x) = conf (α.erase x) β :=
  mode_ext (fun y => by simp [up_inj]) (fun y => by simp [dn_ne_up])

lemma erase_dn (x : V) (α β : Finset V) : (conf α β).erase (dn x) = conf α (β.erase x) :=
  mode_ext (fun y => by simp [up_ne_dn]) (fun y => by simp [dn_inj])

lemma conf_compl (α β : Finset V) : (conf α β)ᶜ = conf αᶜ βᶜ :=
  mode_ext (by simp) (by simp)

lemma conf_symmDiff (α β γ δ : Finset V) : conf α β ∆ conf γ δ = conf (α ∆ γ) (β ∆ δ) :=
  mode_ext (by simp [mem_symmDiff]) (by simp [mem_symmDiff])

lemma conf_univ : conf (univ : Finset V) univ = univ :=
  mode_ext (by simp) (by simp)

lemma card_mode : Fintype.card (Mode V) = 2 * Fintype.card V := by
  rw [← card_univ, ← conf_univ, card_conf, card_univ]; ring

/-- A configuration is a pair of subsets. -/
def confEquiv : Finset V × Finset V ≃ Finset (Mode V) where
  toFun p := conf p.1 p.2
  invFun S := (ups S, dns S)
  left_inv p := by simp
  right_inv S := by simp

lemma sum_mode (f : Finset (Mode V) → ℝ) : ∑ S, f S = ∑ α, ∑ β, f (conf α β) := by
  rw [← confEquiv.sum_comp, Fintype.sum_prod_type]; rfl

lemma state_ext {ψ φ : Finset (Mode V) → ℝ} (h : ∀ α β, ψ (conf α β) = φ (conf α β)) : ψ = φ := by
  ext S; rw [← conf_ups_dns S]; exact h _ _

/-! ### Signs -/

lemma jw_up (x : V) (α β : Finset V) : jw ℝ (up x) (conf α β) = jw ℝ x α := by
  unfold jw
  have h : (conf α β).filter (· < up x) = conf (α.filter (· < x)) ∅ := by
    refine mode_ext (fun y => ?_) (fun y => ?_)
    · rw [mem_filter, up_mem_conf, up_mem_conf, mem_filter]
      exact and_congr_right fun _ => Sum.Lex.inl_lt_inl_iff
    · rw [mem_filter, dn_mem_conf, dn_mem_conf]
      refine ⟨fun h => absurd h.2 Sum.Lex.not_inr_lt_inl, fun h => absurd h (notMem_empty y)⟩
  rw [h, card_conf, card_empty, add_zero]

lemma jw_dn (x : V) (α β : Finset V) :
    jw ℝ (dn x) (conf α β) = (-1) ^ α.card * jw ℝ x β := by
  unfold jw
  have h : (conf α β).filter (· < dn x) = conf α (β.filter (· < x)) := by
    refine mode_ext (fun y => ?_) (fun y => ?_)
    · rw [mem_filter, up_mem_conf, up_mem_conf]
      exact and_iff_left (Sum.Lex.inl_lt_inr y x)
    · rw [mem_filter, dn_mem_conf, dn_mem_conf, mem_filter]
      exact and_congr_right fun _ => Sum.Lex.inr_lt_inr_iff
  rw [h, card_conf, pow_add]

/-! ### Field operators on rows and columns -/

/-- The column `β` of a state. -/
def col (ψ : Finset (Mode V) → ℝ) (β : Finset V) : Finset V → ℝ := fun α => ψ (conf α β)

/-- The row `α` of a state. -/
def row (ψ : Finset (Mode V) → ℝ) (α : Finset V) : Finset V → ℝ := fun β => ψ (conf α β)

lemma ann_up (x : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    ann (up x) ψ (conf α β) = ann x (col ψ β) α := by
  rw [ann_apply, ann_apply, insert_up, jw_up]
  simp only [up_mem_conf]; rfl

lemma cre_up (x : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    cre (up x) ψ (conf α β) = cre x (col ψ β) α := by
  rw [cre_apply, cre_apply, erase_up, jw_up]
  simp only [up_mem_conf]; rfl

lemma ann_dn (x : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    ann (dn x) ψ (conf α β) = (-1) ^ α.card * ann x (row ψ α) β := by
  rw [ann_apply, ann_apply, insert_dn, jw_dn]
  simp only [dn_mem_conf]
  split_ifs
  · simp
  · rw [mul_assoc]; rfl

lemma cre_dn (x : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    cre (dn x) ψ (conf α β) = (-1) ^ α.card * cre x (row ψ α) β := by
  rw [cre_apply, cre_apply, erase_dn, jw_dn]
  simp only [dn_mem_conf]
  split_ifs
  · rw [mul_assoc]; rfl
  · simp

lemma cre_ann_up (x y : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    cre (up x) (ann (up y) ψ) (conf α β) = cre x (ann y (col ψ β)) α := by
  have h : col (ann (up y) ψ) β = ann y (col ψ β) := by ext α; exact ann_up y ψ α β
  rw [cre_up, h]

lemma cre_ann_dn (x y : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    cre (dn x) (ann (dn y) ψ) (conf α β) = cre x (ann y (row ψ α)) β := by
  have h : row (ann (dn y) ψ) α = ((-1) ^ α.card : ℝ) • ann y (row ψ α) := by
    ext β; exact ann_dn y ψ α β
  rw [cre_dn, h, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow]
  norm_num

end Fin

end FirstTriplet
