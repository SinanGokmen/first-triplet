import FirstTriplet.AnySpin

/-!
# A strict separation of singlets and triplets

The main theorem states that no excited singlet lies below the lowest triplet.  If all couplings
inside the sublattices are at most `-lam`, then every excited singlet lies at least `2 lam` above
the lowest triplet (`singlets_separated` for spins 1/2, `singlets_separated_any_spin` for atomic
spins of any size).  The proof applies the main theorem to `H + lam S²`, which is still
unfrustrated: this operator moves all triplets up by `2 lam` and leaves the singlets where they are.
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Eigenvectors of a symmetric operator with different eigenvalues are orthogonal. -/
lemma orthogonal_of_ne {T : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ)} (hT : Sym T)
    {x y : Finset V → ℝ} {a b : ℝ} (hx : T x = a • x) (hy : T y = b • y) (hab : a ≠ b) :
    x ⬝ᵥ y = 0 := by
  have h1 := hT x y
  rw [hx, hy, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  have h2 : (b - a) * (x ⬝ᵥ y) = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab.symm)

/-- The comparison of two operators with `H' = H + lam S² - c` on a set `P` of states.  `G` is the
ground state of `H` with the gap `E₁ - E₀`, and `G'`, `T'` are the ground state and the first
excited state of `H'`.  Then every singlet in `P` that is orthogonal to `G` has at least the energy
`E₁ + 2 lam`. -/
lemma separation_core {H H' S : Op V} (hH : Sym H) (hH' : Sym H') {lam c : ℝ}
    {P : (Finset V → ℝ) → Prop} (key : ∀ ψ, P ψ → H' ψ = H ψ + lam • S ψ - c • ψ)
    {G G' T' : Finset V → ℝ} {E₀ E₁ F₀ F₁ : ℝ} (pG : P G) (pG' : P G') (pT' : P T')
    (hG0 : G ≠ 0) (hG : H G = E₀ • G) (hGs : S G = 0) (hlt : E₀ < E₁)
    (hmin : ∀ ψ, G ⬝ᵥ ψ = 0 → E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ)
    (hG0' : G' ≠ 0) (hT0' : T' ≠ 0) (hG' : H' G' = F₀ • G') (hGs' : S G' = 0)
    (hT' : H' T' = F₁ • T') (hTs' : S T' = (2 : ℝ) • T') (hlt' : F₀ < F₁)
    (hmin' : ∀ ψ, G' ⬝ᵥ ψ = 0 → F₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H' ψ) :
    ∀ ψ, P ψ → G ⬝ᵥ ψ = 0 → S ψ = 0 → (E₁ + 2 * lam) * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ := by
  -- the eigenvectors of one operator are eigenvectors of the other
  have eG : H G' = (F₀ + c) • G' := by
    have := key G' pG'
    rw [hG', hGs', smul_zero, add_zero] at this
    rw [add_smul, this]; abel
  have eT : H T' = (F₁ + c - 2 * lam) • T' := by
    have := key T' pT'
    rw [hT', hTs'] at this
    have e : H T' = F₁ • T' + c • T' - lam • (2 : ℝ) • T' := by rw [this]; abel
    rw [e]; module
  have eG2 : H' G = (E₀ - c) • G := by
    rw [key G pG, hG, hGs, smul_zero, add_zero, sub_smul]
  have pos : ∀ x : Finset V → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx => dot_self_pos hx
  -- both operators have the same ground state
  have same : ∀ ψ, G ⬝ᵥ ψ = 0 → G' ⬝ᵥ ψ = 0 := by
    have hne : G ⬝ᵥ G' ≠ 0 := by
      intro h0
      have a1 := hmin G' h0
      rw [eG, dotProduct_smul, smul_eq_mul] at a1
      have a2 := hmin' G (by rw [dotProduct_comm]; exact h0)
      rw [eG2, dotProduct_smul, smul_eq_mul] at a2
      have a3 := le_of_mul_le_mul_right a1 (pos _ hG0')
      have a4 := le_of_mul_le_mul_right a2 (pos _ hG0)
      linarith
    have he : E₀ = F₀ + c := by
      by_contra hcon
      exact hne (orthogonal_of_ne hH hG eG hcon)
    set k := (G ⬝ᵥ G') / (G ⬝ᵥ G) with hk
    have hw : G' - k • G = 0 := by
      by_contra hw0
      have b1 : G ⬝ᵥ (G' - k • G) = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hk,
          div_mul_cancel₀ _ (pos _ hG0).ne', sub_self]
      have b2 := hmin _ b1
      have b3 : H (G' - k • G) = E₀ • (G' - k • G) := by
        rw [map_sub, map_smul, eG, hG, ← he, smul_sub, smul_comm]
      rw [b3, dotProduct_smul, smul_eq_mul] at b2
      have b4 := le_of_mul_le_mul_right b2 (pos _ hw0)
      linarith
    intro ψ hψ
    rw [sub_eq_zero.mp hw, smul_dotProduct, hψ, smul_zero]
  -- the lowest triplets agree
  have hle : E₁ + 2 * lam ≤ F₁ + c := by
    have d2 : G ⬝ᵥ T' = 0 := by
      by_contra hcon
      have d3 : E₀ = F₁ + c - 2 * lam := by
        by_contra h3; exact hcon (orthogonal_of_ne hH hG eT h3)
      have d4 : E₀ - c = F₁ := by
        by_contra h3; exact hcon (orthogonal_of_ne hH' eG2 hT' h3)
      have d5 : G' ⬝ᵥ G = 0 := orthogonal_of_ne hH' hG' eG2 (by linarith)
      have d6 := same G' (by rw [dotProduct_comm]; exact d5)
      exact (pos _ hG0').ne' d6
    have d3 := hmin T' d2
    rw [eT, dotProduct_smul, smul_eq_mul] at d3
    linarith [le_of_mul_le_mul_right d3 (pos _ hT0')]
  intro ψ pψ hψ hs
  have f1 := hmin' ψ (same ψ hψ)
  rw [key ψ pψ, hs, smul_zero, add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul] at f1
  have f2 := mul_le_mul_of_nonneg_right hle (dot_self_nonneg ψ)
  linarith

end Core

/-! ### Spins 1/2 -/

section Half

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding the constant `lam` to all couplings adds `lam S²`, up to a constant. -/
lemma heisenberg_add (J : V → V → ℝ) (lam : ℝ) (ψ : Finset V → ℝ) :
    heisenberg (fun i j => J i j + lam) ψ
      = heisenberg J ψ + lam • spinSq ψ - (lam * (3 / 4 * Fintype.card V)) • ψ := by
  have h1 : spinSq ψ = ∑ i : V, ∑ j : V, spinDot i j ψ := by
    simp only [spinSq, LinearMap.sum_apply]
  have h2 : ∀ i : V, (∑ j, if i = j then (0 : Finset V → ℝ) else (J i j + lam) • spinDot i j ψ)
      = (∑ j, if i = j then (0 : Finset V → ℝ) else J i j • spinDot i j ψ)
        + lam • (∑ j, spinDot i j ψ) - (lam * (3 / 4)) • ψ := by
    intro i
    have h3 : (lam * (3 / 4)) • ψ = ∑ j, if i = j then lam • spinDot i j ψ else 0 := by
      rw [sum_ite_eq, ite_eq_left (mem_univ i), spinDot_self, smul_smul]
    rw [h3, smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> module
  rw [heisenberg_apply, heisenberg_apply, sum_congr rfl fun i _ => h2 i, sum_sub_distrib,
    sum_add_distrib, h1, smul_sum, sum_const, card_univ]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; ring

/-- If all couplings inside the sublattices are at most `-lam`, the sum `H + lam S²` is still
unfrustrated. -/
lemma Unfrustrated.add {A : Finset V} {J : V → V → ℝ} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (h : Unfrustrated A J) {lam : ℝ} (hlam : 0 ≤ lam)
    (hintra : ∀ i j, i ≠ j → (i ∈ A ↔ j ∈ A) → J i j ≤ -lam) :
    Unfrustrated A (fun i j => J i j + lam) := by
  refine ⟨fun i j hij => add_nonneg (h.inter i j hij) hlam,
    fun i j hne hij => by linarith [hintra i j hne hij], ?_⟩
  rcases hlam.eq_or_lt with h0 | h0
  · simpa [← h0] using h.connected
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hAc
    rw [mem_compl] at hb
    have adj : ∀ x y, x ∈ A → y ∉ A →
        (SimpleGraph.fromRel fun i j => J i j + lam ≠ 0).Adj x y := by
      intro x y hx hy
      rw [SimpleGraph.fromRel_adj]
      refine ⟨fun e => hy (e ▸ hx), Or.inl ?_⟩
      have := h.inter x y (by simp [hx, hy])
      linarith
    have reach : ∀ x, (SimpleGraph.fromRel fun i j => J i j + lam ≠ 0).Reachable x b := by
      intro x
      by_cases hx : x ∈ A
      · exact (adj x b hx hb).reachable
      · exact (adj a x ha hx).symm.reachable.trans (adj a b ha hb).reachable
    exact { preconnected := fun x y => (reach x).trans (reach y).symm, nonempty := ⟨a⟩ }

/-- **Strict separation.**  If all couplings inside the sublattices are at most `-lam`, then every
singlet orthogonal to the ground state lies at least `2 lam` above the lowest triplet. -/
theorem singlets_separated [Nonempty V] {A : Finset V} {J : V → V → ℝ} {lam : ℝ}
    (hbal : 2 * A.card = Fintype.card V) (h : Unfrustrated A J) (hlam : 0 ≤ lam)
    (hintra : ∀ i j, i ≠ j → (i ∈ A ↔ j ∈ A) → J i j ≤ -lam) :
    ∃ (G T : Finset V → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧
      heisenberg J G = E₀ • G ∧ spinSq G = 0 ∧
      heisenberg J T = E₁ • T ∧ spinSq T = (2 : ℝ) • T ∧
      E₀ < E₁ ∧ (∀ ψ, G ⬝ᵥ ψ = 0 → E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ heisenberg J ψ) ∧
      ∀ ψ, G ⬝ᵥ ψ = 0 → spinSq ψ = 0 →
        (E₁ + 2 * lam) * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ heisenberg J ψ := by
  have hpos := Fintype.card_pos (α := V)
  have h' := h.add (card_pos.mp (by omega)) (card_pos.mp (by rw [card_compl]; omega)) hlam hintra
  obtain ⟨G, T, E₀, E₁, hG0, hT0, hG, hGs, hT, hTs, hlt, hmin⟩ :=
    first_excited_state_is_triplet hbal h
  obtain ⟨G', T', F₀, F₁, hG0', hT0', hG', hGs', hT', hTs', hlt', hmin'⟩ :=
    first_excited_state_is_triplet hbal h'
  exact ⟨G, T, E₀, E₁, hG0, hT0, hG, hGs, hT, hTs, hlt, hmin, fun ψ =>
    separation_core h.sym h'.sym (P := fun _ => True)
      (fun ψ _ => heisenberg_add J lam ψ) trivial trivial trivial hG0 hG hGs hlt hmin
      hG0' hT0' hG' hGs' hT' hTs' hlt' hmin' ψ trivial⟩

end Half

/-! ### Atomic spins of any size -/

section Any

variable {W : Type*} [Fintype W] [DecidableEq W] {m : W → ℕ}

lemma magnet_apply (J : W → W → ℝ) (ψ : Finset (Parts m) → ℝ) :
    magnet m J ψ = ∑ x, ∑ y, if x = y then 0 else J x y • atomDot x y ψ := by
  simp only [magnet, LinearMap.sum_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

/-- The total spin is the sum of the atomic spins. -/
lemma spinSq_atoms (ψ : Finset (Parts m) → ℝ) :
    spinSq ψ = ∑ x : W, ∑ y : W, atomDot x y ψ := by
  simp only [spinSq, atomDot, LinearMap.sum_apply]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun i _ => Fintype.sum_sigma _, sum_comm]

/-- For states with the full atomic spins, adding the constant `lam` to all couplings adds
`lam S²`, up to a constant. -/
lemma magnet_add (J : W → W → ℝ) (lam : ℝ) {ψ : Finset (Parts m) → ℝ} (hψ : FullSpin m ψ) :
    magnet m (fun x y => J x y + lam) ψ
      = magnet m J ψ + lam • spinSq ψ
        - (lam * ∑ x, (m x : ℝ) / 2 * ((m x : ℝ) / 2 + 1)) • ψ := by
  have h2 : ∀ x : W,
      (∑ y, if x = y then (0 : Finset (Parts m) → ℝ) else (J x y + lam) • atomDot x y ψ)
      = (∑ y, if x = y then (0 : Finset (Parts m) → ℝ) else J x y • atomDot x y ψ)
        + lam • (∑ y, atomDot x y ψ) - (lam * ((m x : ℝ) / 2 * ((m x : ℝ) / 2 + 1))) • ψ := by
    intro x
    have h3 : (lam * ((m x : ℝ) / 2 * ((m x : ℝ) / 2 + 1))) • ψ
        = ∑ y, if x = y then lam • atomDot x y ψ else 0 := by
      rw [sum_ite_eq, ite_eq_left (mem_univ x), hψ x, smul_smul]
    rw [h3, smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> module
  rw [magnet_apply, magnet_apply, sum_congr rfl fun x _ => h2 x, sum_sub_distrib,
    sum_add_distrib, spinSq_atoms, smul_sum, mul_sum, sum_smul]

/-- **Strict separation for atomic spins of any size.**  If all couplings inside the sublattices
are at most `-lam`, then every singlet orthogonal to the ground state lies at least `2 lam` above
the lowest triplet. -/
theorem singlets_separated_any_spin [Nonempty W] (hm : ∀ x, 0 < m x) {A : Finset W}
    {J : W → W → ℝ} {lam : ℝ} (hbal : ∑ x ∈ A, m x = ∑ x ∈ Aᶜ, m x) (h : Unfrustrated A J)
    (hlam : 0 ≤ lam) (hintra : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → J x y ≤ -lam) :
    ∃ (G T : Finset (Parts m) → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧ FullSpin m G ∧ FullSpin m T ∧
      magnet m J G = E₀ • G ∧ spinSq G = 0 ∧
      magnet m J T = E₁ • T ∧ spinSq T = (2 : ℝ) • T ∧
      E₀ < E₁ ∧ (∀ ψ, G ⬝ᵥ ψ = 0 → E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ magnet m J ψ) ∧
      ∀ ψ, FullSpin m ψ → G ⬝ᵥ ψ = 0 → spinSq ψ = 0 →
        (E₁ + 2 * lam) * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ magnet m J ψ := by
  have hnt : Nontrivial W := nontrivial_of_balanced hm hbal
  obtain ⟨hA, hAc⟩ := both_nonempty hm hbal
  have h' := h.add hA hAc hlam hintra
  have hs : Sym (magnet m J) := by rw [magnet_eq]; exact (h.lift hm).sym
  have hs' : Sym (magnet m fun x y => J x y + lam) := by rw [magnet_eq]; exact (h'.lift hm).sym
  obtain ⟨G, T, E₀, E₁, hG0, hT0, pG, pT, hG, hGs, hT, hTs, hlt, hmin⟩ :=
    first_excited_state_any_spin hm hbal h
  obtain ⟨G', T', F₀, F₁, hG0', hT0', pG', pT', hG', hGs', hT', hTs', hlt', hmin'⟩ :=
    first_excited_state_any_spin hm hbal h'
  exact ⟨G, T, E₀, E₁, hG0, hT0, pG, pT, hG, hGs, hT, hTs, hlt, hmin,
    separation_core hs hs' (P := FullSpin m) (fun ψ hψ => magnet_add J lam hψ) pG pG' pT'
      hG0 hG hGs hlt hmin hG0' hT0' hG' hGs' hT' hTs' hlt' hmin'⟩

end Any

end FirstTriplet
