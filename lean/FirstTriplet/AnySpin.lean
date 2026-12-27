import FirstTriplet.Main

/-!
# Spins of arbitrary size

An atom `x` with spin `m x / 2` is described by `m x` spins 1/2 whose total spin is as large as
possible (`FullSpin`).  The Hamiltonian `∑ x y, J x y S x · S y` of the atomic spins is then a
Heisenberg Hamiltonian of spins 1/2 (`magnet_eq`).  The lowest singlet and the lowest triplet of
the spins 1/2 are invariant under all permutations that respect the couplings, and therefore they
are states of the atomic spins.

`first_excited_state_any_spin`: the first excited state of an unfrustrated magnet with atomic spins
of any size is a triplet, provided that the two sublattices have the same maximal spin.
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The spins 1/2 that make up the atoms: `m x` of them on the atom `x`. -/
abbrev Parts (m : W → ℕ) := Σ x : W, Fin (m x)

variable {m : W → ℕ}

/-- The scalar product `S x · S y` of two atomic spins. -/
noncomputable def atomDot (x y : W) : Op (Parts m) :=
  ∑ i : Fin (m x), ∑ j : Fin (m y), spinDot (⟨x, i⟩ : Parts m) ⟨y, j⟩

/-- The Hamiltonian `∑ x ≠ y, J x y S x · S y` of the atomic spins. -/
noncomputable def magnet (m : W → ℕ) (J : W → W → ℝ) : Op (Parts m) :=
  ∑ x, ∑ y, if x = y then 0 else J x y • atomDot x y

/-- The states in which every atom `x` carries the spin `s = m x / 2`: `S x · S x = s (s + 1)`. -/
def FullSpin (m : W → ℕ) (ψ : Finset (Parts m) → ℝ) : Prop :=
  ∀ x, atomDot x x ψ = ((m x : ℝ) / 2 * ((m x : ℝ) / 2 + 1)) • ψ

/-- The couplings of the spins 1/2. -/
def liftJ (J : W → W → ℝ) (a b : Parts m) : ℝ := if a.1 = b.1 then 0 else J a.1 b.1

lemma magnet_eq (J : W → W → ℝ) : magnet m J = heisenberg (liftJ (m := m) J) := by
  unfold magnet heisenberg
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ∀ i : Fin (m x), (∑ b : Parts m, if (⟨x, i⟩ : Parts m) = b then (0 : Op (Parts m))
      else liftJ J ⟨x, i⟩ b • spinDot ⟨x, i⟩ b)
      = ∑ y, if x = y then 0 else J x y • ∑ j : Fin (m y), spinDot (⟨x, i⟩ : Parts m) ⟨y, j⟩ := by
    intro i
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]
      refine sum_eq_zero fun j _ => ?_
      split_ifs
      · rfl
      · unfold liftJ; rw [ite_eq_left hxy, zero_smul]
    · rw [ite_eq_right hxy, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [ite_eq_right fun h => hxy (congrArg Sigma.fst h)]
      unfold liftJ; rw [ite_eq_right hxy]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ite_false, atomDot, smul_sum]

/-! ### Symmetric states carry the full spin -/

lemma spinDot_self {V : Type*} [Fintype V] [DecidableEq V] (i : V) (ψ : Finset V → ℝ) :
    spinDot i i ψ = (3 / 4 : ℝ) • ψ := by
  ext U
  simp only [spinDot, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sz_apply, Sp_apply, Sm_apply]
  by_cases h : i ∈ U
  · simp [h, insert_erase h]; ring
  · simp [h, erase_insert h]; ring

lemma fullSpin_of_perm {ψ : Finset (Parts m) → ℝ}
    (h : ∀ a b : Parts m, a.1 = b.1 → perm (Equiv.swap a b) ψ = ψ) : FullSpin m ψ := by
  intro x
  have h1 : ∀ i j : Fin (m x), spinDot (⟨x, i⟩ : Parts m) ⟨x, j⟩ ψ
      = (if i = j then (3 / 4 : ℝ) else 1 / 4) • ψ := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, spinDot_self]
    · rw [ite_eq_right hij, spinDot_lin (fun e => hij (by simpa using e)),
        h (⟨x, i⟩ : Parts m) ⟨x, j⟩ rfl]
      module
  simp only [atomDot, LinearMap.sum_apply, h1, ← sum_smul]
  congr 1
  have h2 : ∀ i : Fin (m x), ∑ j : Fin (m x), (if i = j then (3 / 4 : ℝ) else 1 / 4)
      = (m x : ℝ) / 4 + 1 / 2 := by
    intro i
    have h3 : ∀ j : Fin (m x), (if i = j then (3 / 4 : ℝ) else 1 / 4)
        = 1 / 4 + if i = j then (1 / 2 : ℝ) else 0 := by
      intro j; split_ifs <;> norm_num
    rw [sum_congr rfl fun j _ => h3 j, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### The couplings of the spins 1/2 are unfrustrated and connected -/

/-- The sublattice of the spins 1/2. -/
def liftA (A : Finset W) : Finset (Parts m) := A.sigma fun _ => univ

lemma mem_liftA {A : Finset W} {a : Parts m} : a ∈ liftA A ↔ a.1 ∈ A := by simp [liftA]

lemma lift_connected (hm : ∀ x, 0 < m x) {J : W → W → ℝ} [Nontrivial W]
    (hconn : (SimpleGraph.fromRel fun x y => J x y ≠ 0).Connected) :
    (SimpleGraph.fromRel fun a b : Parts m => liftJ J a b ≠ 0).Connected := by
  set g := SimpleGraph.fromRel fun x y => J x y ≠ 0 with hg
  set g' := SimpleGraph.fromRel fun a b : Parts m => liftJ J a b ≠ 0 with hg'
  have hadj : ∀ {x y : W}, g.Adj x y → ∀ (i : Fin (m x)) (j : Fin (m y)),
      g'.Adj (⟨x, i⟩ : Parts m) ⟨y, j⟩ := by
    intro x y h i j
    rw [hg, SimpleGraph.fromRel_adj] at h
    rw [hg', SimpleGraph.fromRel_adj]
    refine ⟨fun e => h.1 (congrArg Sigma.fst e), ?_⟩
    unfold liftJ
    rcases h.2 with h2 | h2
    · left; rw [ite_eq_right h.1]; exact h2
    · right; rw [ite_eq_right h.1.symm]; exact h2
  have hpath : ∀ (x y : W) (i : Fin (m x)), g.Reachable x y →
      y = x ∨ ∀ j : Fin (m y), g'.Reachable (⟨x, i⟩ : Parts m) ⟨y, j⟩ := by
    intro x y i h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hab ih =>
      rename_i z y _
      right
      intro j
      rcases ih with rfl | ih
      · exact (hadj hab i j).reachable
      · exact (ih ⟨0, hm z⟩).trans (hadj hab ⟨0, hm z⟩ j).reachable
  have hnb : ∀ x : W, ∃ z, g.Adj x z := by
    intro x
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact absurd rfl hy
    | cons h _ => exact ⟨_, h⟩
  have hne : Nonempty (Parts m) := by
    obtain ⟨x⟩ : Nonempty W := inferInstance
    exact ⟨⟨x, ⟨0, hm x⟩⟩⟩
  refine { preconnected := ?_, nonempty := hne }
  rintro ⟨x, i⟩ ⟨y, j⟩
  rcases hpath x y i (hconn.preconnected x y) with rfl | h
  · obtain ⟨z, hz⟩ := hnb y
    exact (hadj hz i ⟨0, hm z⟩).reachable.trans (hadj hz.symm ⟨0, hm z⟩ j).reachable
  · exact h j

/-- The spins 1/2 that make up the atoms form an unfrustrated magnet. -/
lemma Unfrustrated.lift [Nontrivial W] (hm : ∀ x, 0 < m x) {A : Finset W} {J : W → W → ℝ}
    (h : Unfrustrated A J) : Unfrustrated (liftA (m := m) A) (liftJ J) := by
  refine ⟨fun a b hab => ?_, fun a b _ hab => ?_, lift_connected hm h.connected⟩
  · rw [mem_liftA, mem_liftA] at hab
    unfold liftJ
    split_ifs
    · exact le_rfl
    · exact h.inter _ _ hab
  · rw [mem_liftA, mem_liftA] at hab
    unfold liftJ
    split_ifs with h1
    · exact le_rfl
    · exact h.intra _ _ h1 hab

/-- In a balanced magnet both sublattices contain atoms. -/
lemma both_nonempty [Nonempty W] (hm : ∀ x, 0 < m x) {A : Finset W}
    (hbal : ∑ x ∈ A, m x = ∑ x ∈ Aᶜ, m x) : A.Nonempty ∧ Aᶜ.Nonempty := by
  have h0 : 0 < ∑ x, m x := Finset.sum_pos (fun x _ => hm x) univ_nonempty
  rw [← sum_add_sum_compl A] at h0
  constructor
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [← hbal, h, sum_empty] at h0
    exact absurd h0 (lt_irrefl _)
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [hbal, h, sum_empty] at h0
    exact absurd h0 (lt_irrefl _)

lemma nontrivial_of_balanced [Nonempty W] (hm : ∀ x, 0 < m x) {A : Finset W}
    (hbal : ∑ x ∈ A, m x = ∑ x ∈ Aᶜ, m x) : Nontrivial W := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := both_nonempty hm hbal
  exact ⟨a, b, fun e => (mem_compl.mp hb) (e ▸ ha)⟩

/-! ### The theorem -/

/-- **The first excited state of a balanced unfrustrated magnet with atomic spins of any size is a
triplet.** -/
theorem first_excited_state_any_spin [Nonempty W] (hm : ∀ x, 0 < m x) {A : Finset W}
    {J : W → W → ℝ} (hbal : ∑ x ∈ A, m x = ∑ x ∈ Aᶜ, m x) (h : Unfrustrated A J) :
    ∃ (G T : Finset (Parts m) → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧ FullSpin m G ∧ FullSpin m T ∧
      magnet m J G = E₀ • G ∧ spinSq G = 0 ∧
      magnet m J T = E₁ • T ∧ spinSq T = (2 : ℝ) • T ∧
      E₀ < E₁ ∧ ∀ ψ, G ⬝ᵥ ψ = 0 → E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ magnet m J ψ := by
  classical
  have hnt : Nontrivial W := nontrivial_of_balanced hm hbal
  have hne : Nonempty (Parts m) := by
    obtain ⟨x⟩ : Nonempty W := inferInstance
    exact ⟨⟨x, ⟨0, hm x⟩⟩⟩
  have hbal' : 2 * (liftA (m := m) A).card = Fintype.card (Parts m) := by
    have h1 : (liftA (m := m) A).card = ∑ x ∈ A, m x := by
      unfold liftA; rw [card_sigma]; simp
    have h2 : Fintype.card (Parts m) = ∑ x, m x := by
      rw [Fintype.card_sigma]; simp
    rw [h1, h2, ← sum_add_sum_compl A, ← hbal]; ring
  have h' : Unfrustrated (liftA (m := m) A) (liftJ J) := h.lift hm
  obtain ⟨G, T, E₀, E₁, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := magnet_lowest_levels hbal' h'
  have hσ : ∀ a b : Parts m, a.1 = b.1 → ∀ c, (Equiv.swap a b c).1 = c.1 := by
    intro a b hab c
    rw [Equiv.swap_apply_def]
    split_ifs with e1 e2
    · rw [e1, hab]
    · rw [e2, hab]
    · rfl
  have hinv : ∀ a b : Parts m, a.1 = b.1 →
      perm (Equiv.swap a b) G = G ∧ perm (Equiv.swap a b) T = T := by
    intro a b hab
    refine h9 _ (fun c => ?_) fun c d => ?_
    · rw [mem_liftA, mem_liftA, hσ a b hab]
    · unfold liftJ; rw [hσ a b hab, hσ a b hab]
  refine ⟨G, T, E₀, E₁, h1, h2, fullSpin_of_perm fun a b hab => (hinv a b hab).1,
    fullSpin_of_perm fun a b hab => (hinv a b hab).2, ?_, h4, ?_, h6, h7, fun ψ hψ => ?_⟩
  · rw [magnet_eq, h3]
  · rw [magnet_eq, h5]
  · rw [magnet_eq]; exact h8 ψ hψ

end FirstTriplet
