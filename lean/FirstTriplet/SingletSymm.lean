import FirstTriplet.Hubbard
import FirstTriplet.Singlet

/-!
# Singlets are symmetric matrices

A state of the electrons with `n` spins up and `n` spins down is a matrix `ψ (conf α β)`.  If it is
annihilated by `S⁺` then this matrix is symmetric (`singlet_symm`).  The proof reduces the
statement to the corresponding fact for spins 1/2 on the singly occupied atoms.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

lemma prod_jw_univ {κ : Type*} [Fintype κ] [LinearOrder κ] {m : ℕ}
    (h : Fintype.card κ = 2 * m) : ∏ i : κ, jw ℝ i univ = (-1) ^ m := by
  have h2 : ∏ i : κ, jw ℝ i univ = (-1) ^ ∑ i : κ, (univ.filter (· < i)).card := by
    unfold jw; rw [prod_pow_eq_pow_sum]
  have h3 := sum_card_lt (ι := κ)
  rw [h2]
  set s := ∑ i : κ, (univ.filter (· < i)).card
  rw [h] at h3
  have h4 : s + m = 2 * (m * m) := by
    have : 2 * s + 2 * m = 4 * (m * m) := by rw [h3]; ring
    omega
  have h5 : (-1 : ℝ) ^ s * (-1) ^ m = 1 := by rw [← pow_add, h4, pow_mul]; norm_num
  have h6 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ s = (-1) ^ s * ((-1) ^ m * (-1) ^ m) := by rw [h6, mul_one]
    _ = (-1) ^ m := by rw [← mul_assoc, h5, one_mul]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A subset of the atoms in `D`, as a subset of all atoms. -/
private def ex {D : Finset V} (X : Finset {x // x ∈ D}) : Finset V := X.map (Embedding.subtype _)

private lemma mem_ex {D : Finset V} {X : Finset {x // x ∈ D}} {x : V} :
    x ∈ ex X ↔ ∃ h : x ∈ D, (⟨x, h⟩ : {x // x ∈ D}) ∈ X := by
  unfold ex; simp

private lemma mem_ex_coe {D : Finset V} {X : Finset {x // x ∈ D}} {i : {x // x ∈ D}} :
    (i : V) ∈ ex X ↔ i ∈ X := by
  rw [mem_ex]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

private lemma jw_coe {D : Finset V} (i : {x // x ∈ D}) : jw ℝ (i : V) D = jw ℝ i univ := by
  unfold jw
  congr 1
  rw [← card_map (Embedding.subtype fun x => x ∈ D)]
  congr 1
  ext x
  simp only [mem_filter, mem_map, mem_univ, true_and, Embedding.subtype_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩

/-- **A singlet is a symmetric matrix.** -/
theorem singlet_symm {n : ℕ} {ψ : Finset (Mode V) → ℝ} (hψ : ψ ∈ (Sec n n : Submodule ℝ _))
    (h : sPlus ψ = 0) (α β : Finset V) : ψ (conf β α) = ψ (conf α β) := by
  classical
  by_cases hc : α.card = n ∧ β.card = n
  swap
  · rw [mem_sec.mp hψ α β hc, mem_sec.mp hψ β α fun h => hc ⟨h.2, h.1⟩]
  set D := α ∆ β with hD
  set d := α ∩ β with hd
  set m := (α \ β).card with hm
  have c1 : m + d.card = n := by
    have := card_sdiff_add_card_inter α β
    rw [← hd, ← hm, hc.1] at this; exact this
  have c2 : (β \ α).card = m := by
    have := card_sdiff_add_card_inter β α
    rw [inter_comm, ← hd, hc.2] at this; omega
  have c3 : D.card = 2 * m := by
    have : D = (α \ β) ∪ (β \ α) := by ext x; simp [hD, mem_symmDiff]
    rw [this, card_union_of_disjoint, c2]
    · omega
    · exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_sdiff.mp hx).1
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · have e1 : α \ β = ∅ := card_eq_zero.mp hm0
    have e2 : β \ α = ∅ := card_eq_zero.mp (c2.trans hm0)
    rw [sdiff_eq_empty_iff_subset] at e1 e2
    rw [Subset.antisymm e1 e2]
  have hdD : ∀ x ∈ d, x ∉ D := by
    intro x hx hx'
    simp only [hd, hD, mem_inter, mem_symmDiff] at hx hx'
    tauto
  have hcard : ∀ X : Finset {x // x ∈ D}, (ex X ∪ d).card = X.card + d.card := by
    intro X
    rw [card_union_of_disjoint]
    · unfold ex; rw [card_map]
    · exact disjoint_left.mpr fun x hx hx' => hdD x hx' (mem_ex.mp hx).1
  set f : Finset {x // x ∈ D} → ℝ := fun X =>
    (∏ i ∈ X, jw ℝ i univ) * ψ (conf (ex X ∪ d) (ex Xᶜ ∪ d)) with hf
  have hNum : f ∈ (Num m : Submodule ℝ (Finset {x // x ∈ D} → ℝ)) := by
    intro X hX
    have h1 := mem_sec.mp hψ (ex X ∪ d) (ex Xᶜ ∪ d) fun h1 => hX (by
      have := h1.1; rw [hcard] at this; change X.card = m; omega)
    simp only [hf, h1, mul_zero]
  have hraise : raise f = 0 := by
    ext W
    rw [raise_apply, Pi.zero_apply]
    have h0 := congrFun h (conf (ex W ∪ d) (ex Wᶜ ∪ d))
    rw [sPlus_def, Finset.sum_apply, Pi.zero_apply] at h0
    -- only the atoms of `W` contribute
    have h1 : ∑ x : V, mv (up x) (dn x) ψ (conf (ex W ∪ d) (ex Wᶜ ∪ d))
        = ∑ x ∈ ex W, mv (up x) (dn x) ψ (conf (ex W ∪ d) (ex Wᶜ ∪ d)) := by
      refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
      rw [mv_up_dn, ite_eq_right]
      rintro ⟨h2, h3⟩
      rcases mem_union.mp h2 with h4 | h4
      · exact hx h4
      · exact h3 (mem_union_right _ h4)
    rw [h1] at h0
    unfold ex at h0
    rw [sum_map] at h0
    change ∑ i ∈ W, mv (up (i : V)) (dn (i : V)) ψ (conf (ex W ∪ d) (ex Wᶜ ∪ d)) = 0 at h0
    have h2 : ∀ i ∈ W, f (W.erase i) = (∏ j ∈ W, jw ℝ j univ) * ((-1) ^ (W.card + d.card - 1)
        * mv (up (i : V)) (dn (i : V)) ψ (conf (ex W ∪ d) (ex Wᶜ ∪ d))) := by
      intro i hi
      have hid : (i : V) ∉ d := fun h3 => hdD _ h3 i.2
      have m1 : (i : V) ∈ ex W ∪ d := mem_union_left _ (mem_ex_coe.mpr hi)
      have m2 : (i : V) ∉ ex Wᶜ ∪ d := by
        rw [mem_union, mem_ex_coe, mem_compl]; tauto
      rw [mv_up_dn, ite_eq_left ⟨m1, m2⟩, card_erase_of_mem m1, hcard]
      have s1 : (ex W ∪ d).erase (i : V) = ex (W.erase i) ∪ d := by
        ext x; simp only [mem_erase, mem_union, mem_ex, ne_eq]
        constructor
        · rintro ⟨h3, ⟨h4, h5⟩ | h4⟩
          · exact Or.inl ⟨h4, fun h6 => h3 (congrArg Subtype.val h6), h5⟩
          · exact Or.inr h4
        · rintro (⟨h4, h5, h6⟩ | h4)
          · exact ⟨fun h3 => h5 (Subtype.ext h3), Or.inl ⟨h4, h6⟩⟩
          · exact ⟨fun h3 => hid (h3 ▸ h4), Or.inr h4⟩
      have s2 : insert (i : V) (ex Wᶜ ∪ d) = ex (W.erase i)ᶜ ∪ d := by
        ext x; simp only [mem_insert, mem_union, mem_ex, mem_compl, mem_erase, ne_eq]
        constructor
        · rintro (rfl | ⟨h4, h5⟩ | h4)
          · exact Or.inl ⟨i.2, fun h6 => h6.1 rfl⟩
          · exact Or.inl ⟨h4, fun h6 => h5 h6.2⟩
          · exact Or.inr h4
        · rintro (⟨h4, h5⟩ | h4)
          · by_cases h6 : x = i
            · exact Or.inl h6
            · exact Or.inr (Or.inl ⟨h4, fun h7 => h5 ⟨fun h8 => h6 (congrArg Subtype.val h8), h7⟩⟩)
          · exact Or.inr (Or.inr h4)
      have s3 : jw ℝ (i : V) (ex W ∪ d) * jw ℝ (i : V) (ex Wᶜ ∪ d) = jw ℝ i univ := by
        rw [← jw_symmDiff, ← jw_coe]
        congr 1
        ext x; simp only [mem_symmDiff, mem_union, mem_ex, mem_compl]
        constructor
        · rintro (⟨⟨h4, _⟩ | h4, h5⟩ | ⟨⟨h4, _⟩ | h4, h5⟩)
          · exact h4
          · exact absurd (Or.inr h4) h5
          · exact h4
          · exact absurd (Or.inr h4) h5
        · intro hx
          have hxd : x ∉ d := fun h3 => hdD _ h3 hx
          by_cases h4 : (⟨x, hx⟩ : {x // x ∈ D}) ∈ W
          · exact Or.inl ⟨Or.inl ⟨hx, h4⟩, by rintro (⟨_, h5⟩ | h5); exacts [h5 h4, hxd h5]⟩
          · exact Or.inr ⟨Or.inl ⟨hx, h4⟩, by rintro (⟨_, h5⟩ | h5); exacts [h4 h5, hxd h5]⟩
      rw [s1, s2]
      have s4 : ((-1 : ℝ) ^ (W.card + d.card - 1)) * (-1) ^ (W.card + d.card - 1) = 1 := by
        rw [← mul_pow]; norm_num
      have s5 := mul_prod_erase W (fun j => jw ℝ j univ) hi
      have s6 : jw ℝ i univ * jw ℝ i univ = 1 := jw_sq i univ
      simp only [hf]
      rw [← s5]
      calc (∏ j ∈ W.erase i, jw ℝ j univ) * ψ (conf (ex (W.erase i) ∪ d) (ex (W.erase i)ᶜ ∪ d))
          = (jw ℝ i univ * jw ℝ i univ) * (∏ j ∈ W.erase i, jw ℝ j univ)
            * (((-1 : ℝ) ^ (W.card + d.card - 1)) * (-1) ^ (W.card + d.card - 1))
            * ψ (conf (ex (W.erase i) ∪ d) (ex (W.erase i)ᶜ ∪ d)) := by rw [s4, s6]; ring
        _ = _ := by rw [← s3]; ring
    rw [sum_congr rfl h2, ← mul_sum, ← mul_sum, h0, mul_zero, mul_zero]
  have hκ : Fintype.card {x // x ∈ D} = 2 * m := by rw [Fintype.card_coe, c3]
  set X₀ : Finset {x // x ∈ D} := univ.filter fun i => (i : V) ∈ α with hX₀
  have h1 := singlet_flip hm0 hκ hNum hraise X₀
  have e1 : ex X₀ ∪ d = α := by
    ext x; simp only [mem_union, mem_ex, hX₀, mem_filter, mem_univ, true_and, hd, hD, mem_inter,
      mem_symmDiff, exists_prop]
    tauto
  have e2 : ex X₀ᶜ ∪ d = β := by
    ext x; simp only [mem_union, mem_ex, hX₀, mem_filter, mem_univ, true_and, hd, hD, mem_inter,
      mem_symmDiff, mem_compl, exists_prop]
    tauto
  simp only [hf, compl_compl, e1, e2] at h1
  have h2 := prod_mul_prod_compl X₀ fun i => jw ℝ i univ
  rw [prod_jw_univ hκ] at h2
  have h3 : (∏ i ∈ X₀ᶜ, jw ℝ i univ) * ∏ i ∈ X₀ᶜ, jw ℝ i univ = 1 := by
    rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => jw_sq i univ
  have h4 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc ψ (conf β α) = (∏ i ∈ X₀ᶜ, jw ℝ i univ) * ((∏ i ∈ X₀ᶜ, jw ℝ i univ) * ψ (conf β α)) := by
        rw [← mul_assoc, h3, one_mul]
    _ = (-1) ^ m * ((∏ i ∈ X₀, jw ℝ i univ) * ∏ i ∈ X₀ᶜ, jw ℝ i univ) * ψ (conf α β) := by
        rw [h1]; ring
    _ = ψ (conf α β) := by rw [h2, h4, one_mul]

end FirstTriplet
