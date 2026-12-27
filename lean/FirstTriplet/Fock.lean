import FirstTriplet.Variational
import Mathlib.Analysis.Complex.Basic

/-!
# Fermions on a finite set of modes

A state of fermions on the linearly ordered finite set `ι` of modes is a function
`ψ : Finset ι → 𝕜`; `ψ S` is the amplitude of the configuration in which exactly the modes in `S`
are occupied.  The operators `ann i` and `cre i` are the Jordan–Wigner annihilation and creation
operators.  We prove the canonical anticommutation relations and record how the operators change
under two changes of variable:

* `shift P` : exchange of occupied and empty for the modes in `P`;
* `dia z` : multiplication of the amplitude of `S` by `∏ i ∈ S, z i`.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

section Fock

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {𝕜 : Type*} [CommRing 𝕜]

/-- Jordan–Wigner sign: parity of the number of occupied modes below `i`. -/
def jw (𝕜 : Type*) [CommRing 𝕜] (i : ι) (S : Finset ι) : 𝕜 := (-1) ^ (S.filter (· < i)).card

/-- Annihilation operator of mode `i`. -/
def ann (i : ι) : (Finset ι → 𝕜) →ₗ[𝕜] (Finset ι → 𝕜) where
  toFun ψ S := if i ∈ S then 0 else jw 𝕜 i S * ψ (insert i S)
  map_add' ψ φ := by
    ext S; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Creation operator of mode `i`. -/
def cre (i : ι) : (Finset ι → 𝕜) →ₗ[𝕜] (Finset ι → 𝕜) where
  toFun ψ S := if i ∈ S then jw 𝕜 i S * ψ (S.erase i) else 0
  map_add' ψ φ := by
    ext S; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma ann_apply (i : ι) (ψ : Finset ι → 𝕜) (S : Finset ι) :
    ann i ψ S = if i ∈ S then 0 else jw 𝕜 i S * ψ (insert i S) := rfl

lemma cre_apply (i : ι) (ψ : Finset ι → 𝕜) (S : Finset ι) :
    cre i ψ S = if i ∈ S then jw 𝕜 i S * ψ (S.erase i) else 0 := rfl

lemma jw_sq (i : ι) (S : Finset ι) : jw 𝕜 i S * jw 𝕜 i S = 1 := by
  unfold jw; rw [← mul_pow]; simp

lemma jw_insert (i : ι) {j : ι} {S : Finset ι} (h : j ∉ S) :
    jw 𝕜 i (insert j S) = (if j < i then -1 else 1) * jw 𝕜 i S := by
  unfold jw
  rw [filter_insert]
  split_ifs with h1
  · rw [card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · rw [one_mul]

lemma jw_erase (i : ι) {j : ι} {S : Finset ι} (h : j ∈ S) :
    jw 𝕜 i (S.erase j) = (if j < i then -1 else 1) * jw 𝕜 i S := by
  have h1 := jw_insert (𝕜 := 𝕜) i (notMem_erase j S)
  rw [insert_erase h] at h1
  rw [h1]
  split_ifs <;> ring

lemma jw_erase_self {i : ι} {S : Finset ι} : jw 𝕜 i (S.erase i) = jw 𝕜 i S := by
  by_cases h : i ∈ S
  · rw [jw_erase i h]; simp
  · rw [erase_eq_of_notMem h]

lemma jw_insert_self {i : ι} {S : Finset ι} : jw 𝕜 i (insert i S) = jw 𝕜 i S := by
  by_cases h : i ∈ S
  · rw [insert_eq_of_mem h]
  · rw [jw_insert i h]; simp

/-! ### Canonical anticommutation relations -/

lemma ann_ann (i j : ι) (ψ : Finset ι → 𝕜) : ann i (ann j ψ) = -ann j (ann i ψ) := by
  ext S
  simp only [Pi.neg_apply, ann_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [hi, hj, mem_insert, or_true, or_false, ite_true, ite_false, mul_zero, neg_zero,
        h.ne, h.ne']
    rw [jw_insert j hi, jw_insert i hj, ite_eq_left h, ite_eq_right h.not_gt, Finset.insert_comm]; ring
  · by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [hi, hj, mem_insert, or_true, or_false, ite_true, ite_false, mul_zero, neg_zero,
        h.ne, h.ne']
    rw [jw_insert j hi, jw_insert i hj, ite_eq_left h, ite_eq_right h.not_gt, Finset.insert_comm]; ring

lemma ann_self (i : ι) (ψ : Finset ι → 𝕜) : ann i (ann i ψ) = 0 := by
  ext S; by_cases hi : i ∈ S <;> simp [ann_apply, hi]

lemma cre_cre (i j : ι) (ψ : Finset ι → 𝕜) : cre i (cre j ψ) = -cre j (cre i ψ) := by
  ext S
  simp only [Pi.neg_apply, cre_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [hi, hj, mem_erase, and_true, and_false, ite_true, ite_false, mul_zero, neg_zero,
        h.ne, h.ne', ne_eq, not_false_eq_true]
    rw [jw_erase j hi, jw_erase i hj, ite_eq_left h, ite_eq_right h.not_gt, Finset.erase_right_comm]; ring
  · by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [hi, hj, mem_erase, and_true, and_false, ite_true, ite_false, mul_zero, neg_zero,
        h.ne, h.ne', ne_eq, not_false_eq_true]
    rw [jw_erase j hi, jw_erase i hj, ite_eq_left h, ite_eq_right h.not_gt, Finset.erase_right_comm]; ring

lemma cre_self (i : ι) (ψ : Finset ι → 𝕜) : cre i (cre i ψ) = 0 := by
  ext S; by_cases hi : i ∈ S <;> simp [cre_apply, hi]

lemma ann_cre_of_ne {i j : ι} (hij : i ≠ j) (ψ : Finset ι → 𝕜) :
    ann i (cre j ψ) = -cre j (ann i ψ) := by
  ext S
  simp only [Pi.neg_apply, cre_apply, ann_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, mem_erase, mem_insert, and_true, and_false, or_true, or_false, ite_true,
      ite_false, mul_zero, neg_zero, hij, hij.symm, ne_eq, not_false_eq_true]
  rw [jw_insert j hi, jw_erase i hj, erase_insert_of_ne hij]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
  · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring

lemma ann_cre_self (i : ι) (ψ : Finset ι → 𝕜) :
    ann i (cre i ψ) = ψ - cre i (ann i ψ) := by
  ext S
  simp only [Pi.sub_apply, cre_apply, ann_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, notMem_erase, ite_false, insert_erase hi, jw_erase_self]
    rw [← mul_assoc, jw_sq]; ring
  · simp only [hi, ite_false, mem_insert_self, ite_true, erase_insert hi, jw_insert_self]
    rw [← mul_assoc, jw_sq]; ring

/-! ### Adjoints -/

lemma sum_toggle_eq (i : ι) (f : Finset ι → 𝕜) : ∑ S : Finset ι, f (S ∆ {i}) = ∑ S, f S :=
  Equiv.sum_comp (Function.Involutive.toPerm (fun S : Finset ι => S ∆ {i})
    (fun _ => symmDiff_symmDiff_cancel_right _ _)) f

lemma dot_ann (i : ι) (φ ψ : Finset ι → 𝕜) : φ ⬝ᵥ ann i ψ = cre i φ ⬝ᵥ ψ := by
  unfold dotProduct
  rw [← sum_toggle_eq i fun S => φ S * ann i ψ S]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · have h1 : S ∆ {i} = S.erase i := by
      ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]
      by_cases hx : x = i
      · subst hx; simp [hi]
      · simp [hx]
    rw [h1, ann_apply, cre_apply, ite_eq_right (notMem_erase i S), ite_eq_left hi, insert_erase hi,
      jw_erase_self]
    ring
  · have h1 : i ∈ S ∆ {i} := by simp [mem_symmDiff, hi]
    rw [ann_apply, cre_apply, ite_eq_left h1, ite_eq_right hi]; ring

lemma dot_cre (i : ι) (φ ψ : Finset ι → 𝕜) : φ ⬝ᵥ cre i ψ = ann i φ ⬝ᵥ ψ := by
  rw [dotProduct_comm, ← dot_ann, dotProduct_comm]

/-! ### Changes of variable -/

/-- Exchange of occupied and empty for the modes in `P`. -/
def shift (P : Finset ι) : (Finset ι → 𝕜) →ₗ[𝕜] (Finset ι → 𝕜) where
  toFun ψ S := ψ (S ∆ P)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication of the amplitude of `S` by `∏ i ∈ S, z i`. -/
def dia (z : ι → 𝕜) : (Finset ι → 𝕜) →ₗ[𝕜] (Finset ι → 𝕜) where
  toFun ψ S := (∏ i ∈ S, z i) * ψ S
  map_add' ψ φ := by ext S; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma shift_apply (P : Finset ι) (ψ : Finset ι → 𝕜) (S : Finset ι) :
    shift P ψ S = ψ (S ∆ P) := rfl

lemma dia_apply (z : ι → 𝕜) (ψ : Finset ι → 𝕜) (S : Finset ι) :
    dia z ψ S = (∏ i ∈ S, z i) * ψ S := rfl

lemma shift_shift (P : Finset ι) (ψ : Finset ι → 𝕜) : shift P (shift P ψ) = ψ := by
  ext S; simp only [shift_apply, symmDiff_symmDiff_cancel_right]

lemma dot_shift (P : Finset ι) (φ ψ : Finset ι → 𝕜) :
    shift P φ ⬝ᵥ shift P ψ = φ ⬝ᵥ ψ := by
  unfold dotProduct
  exact Equiv.sum_comp (Function.Involutive.toPerm (fun S : Finset ι => S ∆ P)
    (fun _ => symmDiff_symmDiff_cancel_right _ _)) fun S => φ S * ψ S

lemma dot_dia (z : ι → 𝕜) (φ ψ : Finset ι → 𝕜) : φ ⬝ᵥ dia z ψ = dia z φ ⬝ᵥ ψ := by
  unfold dotProduct
  exact sum_congr rfl fun S _ => by rw [dia_apply, dia_apply]; ring

lemma jw_symmDiff (i : ι) (S P : Finset ι) : jw 𝕜 i (S ∆ P) = jw 𝕜 i S * jw 𝕜 i P := by
  unfold jw
  have h1 : (S ∆ P).filter (· < i) = (S.filter (· < i)) ∆ (P.filter (· < i)) := by
    ext x; simp only [mem_filter, mem_symmDiff]; tauto
  rw [h1]
  set a := S.filter (· < i)
  set b := P.filter (· < i)
  have h2 : (a ∆ b).card + 2 * (a ∩ b).card = a.card + b.card := by
    have h3 := card_sdiff_add_card_inter a b
    have h4 := card_sdiff_add_card_inter b a
    have h5 : (a ∆ b).card = (a \ b).card + (b \ a).card := by
      rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
      exact disjoint_sdiff_sdiff
    rw [inter_comm b a] at h4
    omega
  have h3 : (-1 : 𝕜) ^ ((a ∆ b).card + 2 * (a ∩ b).card) = (-1) ^ (a ∆ b).card := by
    rw [pow_add, pow_mul]; simp
  rw [← h3, h2, pow_add]

lemma shift_ann (P : Finset ι) (i : ι) (ψ : Finset ι → 𝕜) :
    shift P (ann i ψ) = jw 𝕜 i P • if i ∈ P then cre i (shift P ψ) else ann i (shift P ψ) := by
  ext S
  rw [shift_apply, ann_apply, jw_symmDiff, Pi.smul_apply, smul_eq_mul]
  by_cases hP : i ∈ P <;> by_cases hS : i ∈ S
  · have h1 : i ∉ S ∆ P := by simp [mem_symmDiff, hP, hS]
    have h2 : insert i (S ∆ P) = S.erase i ∆ P := by
      ext x; simp only [mem_insert, mem_symmDiff, mem_erase]
      by_cases hx : x = i
      · subst hx; simp [hP]
      · simp [hx]
    rw [ite_eq_right h1, ite_eq_left hP, cre_apply, ite_eq_left hS, shift_apply, h2]; ring
  · have h1 : i ∈ S ∆ P := by simp [mem_symmDiff, hP, hS]
    rw [ite_eq_left h1, ite_eq_left hP, cre_apply, ite_eq_right hS, mul_zero]
  · have h1 : i ∈ S ∆ P := by simp [mem_symmDiff, hP, hS]
    rw [ite_eq_left h1, ite_eq_right hP, ann_apply, ite_eq_left hS, mul_zero]
  · have h1 : i ∉ S ∆ P := by simp [mem_symmDiff, hP, hS]
    have h2 : insert i (S ∆ P) = insert i S ∆ P := by
      ext x; simp only [mem_insert, mem_symmDiff]
      by_cases hx : x = i
      · subst hx; simp [hP]
      · simp [hx]
    rw [ite_eq_right h1, ite_eq_right hP, ann_apply, ite_eq_right hS, shift_apply, h2]; ring

lemma shift_cre (P : Finset ι) (i : ι) (ψ : Finset ι → 𝕜) :
    shift P (cre i ψ) = jw 𝕜 i P • if i ∈ P then ann i (shift P ψ) else cre i (shift P ψ) := by
  have h1 := shift_ann P i (shift P ψ)
  rw [shift_shift] at h1
  by_cases hP : i ∈ P
  · rw [ite_eq_left hP] at h1 ⊢
    have h2 := congrArg (shift P) h1
    rw [shift_shift, map_smul] at h2
    rw [h2, smul_smul, jw_sq, one_smul]
  · rw [ite_eq_right hP]
    ext S
    rw [shift_apply, cre_apply, jw_symmDiff, Pi.smul_apply, smul_eq_mul, cre_apply]
    by_cases hS : i ∈ S
    · have h1 : i ∈ S ∆ P := by simp [mem_symmDiff, hP, hS]
      have h2 : (S ∆ P).erase i = S.erase i ∆ P := by
        ext x; simp only [mem_symmDiff, mem_erase]
        by_cases hx : x = i
        · subst hx; simp [hP]
        · simp [hx]
      rw [ite_eq_left h1, ite_eq_left hS, shift_apply, h2]; ring
    · have h1 : i ∉ S ∆ P := by simp [mem_symmDiff, hP, hS]
      rw [ite_eq_right h1, ite_eq_right hS, mul_zero]

lemma ann_dia (z : ι → 𝕜) (i : ι) (ψ : Finset ι → 𝕜) :
    ann i (dia z ψ) = z i • dia z (ann i ψ) := by
  ext S
  rw [ann_apply, Pi.smul_apply, dia_apply, dia_apply, ann_apply, smul_eq_mul]
  by_cases hS : i ∈ S
  · simp [hS]
  · rw [ite_eq_right hS, ite_eq_right hS, prod_insert hS]; ring

lemma cre_dia (z : ι → 𝕜) (i : ι) (ψ : Finset ι → 𝕜) :
    z i • cre i (dia z ψ) = dia z (cre i ψ) := by
  ext S
  rw [Pi.smul_apply, smul_eq_mul, cre_apply, dia_apply, dia_apply, cre_apply]
  by_cases hS : i ∈ S
  · rw [ite_eq_left hS, ite_eq_left hS, ← mul_prod_erase S z hS]; ring
  · simp [hS]

lemma dia_dia (z w : ι → 𝕜) (ψ : Finset ι → 𝕜) : dia z (dia w ψ) = dia (fun i => z i * w i) ψ := by
  ext S; rw [dia_apply, dia_apply, dia_apply, prod_mul_distrib]; ring

lemma dia_one (ψ : Finset ι → 𝕜) : dia (fun _ => (1 : 𝕜)) ψ = ψ := by
  ext S; rw [dia_apply]; simp

end Fock

/-! ### Real states as complex states -/

section Cast

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A real state, regarded as a complex state. -/
def toC (ψ : Finset ι → ℝ) : Finset ι → ℂ := fun S => (ψ S : ℂ)

lemma jw_cast (i : ι) (S : Finset ι) : ((jw ℝ i S : ℝ) : ℂ) = jw ℂ i S := by
  unfold jw; push_cast; rfl

lemma ann_toC (i : ι) (ψ : Finset ι → ℝ) : ann i (toC ψ) = toC (ann i ψ) := by
  ext S; simp only [toC, ann_apply]; split_ifs
  · simp
  · rw [Complex.ofReal_mul, jw_cast]

lemma cre_toC (i : ι) (ψ : Finset ι → ℝ) : cre i (toC ψ) = toC (cre i ψ) := by
  ext S; simp only [toC, cre_apply]; split_ifs
  · rw [Complex.ofReal_mul, jw_cast]
  · simp

end Cast

end FirstTriplet
