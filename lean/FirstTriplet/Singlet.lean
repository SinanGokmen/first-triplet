import FirstTriplet.Spin

/-!
# Singlets and reference states

* `singlet_flip`: a state with total spin zero is invariant, up to the sign `(-1)^n`, under
  turning all spins over.  The proof is a weighted double counting.
* `refState`: the lowest state of two coupled giant spins, with explicit amplitudes
  `(-1)^b a! b!`, where `a` and `b` are the numbers of up spins on the two sublattices.
  It is annihilated by `S⁺`, and in the Marshall gauge all its amplitudes are positive.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff Nat

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A state annihilated by `S⁺` with `Sᶻ = 0` is annihilated by `S⁻`. -/
lemma lower_eq_zero {n : ℕ} (hN : Fintype.card V = 2 * n) {ψ : Finset V → ℝ}
    (hψ : ψ ∈ (Num n : Submodule ℝ (Finset V → ℝ))) (h : raise ψ = 0) : lower ψ = 0 := by
  have h1 := raise_adj ψ (lower ψ)
  rw [raise_lower_of_num hψ, h, map_zero, hN] at h1
  have h2 : (2 * ((n : ℝ) - ((2 * n : ℕ) : ℝ) / 2)) = 0 := by push_cast; ring
  rw [h2, zero_smul, add_zero, dotProduct_zero] at h1
  exact dotProduct_self_eq_zero.mp h1.symm

lemma symmDiff_singleton_of_mem {U : Finset V} {i : V} (h : i ∈ U) : U ∆ {i} = U.erase i := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  by_cases hx : x = i
  · subst hx; simp [h]
  · simp [hx]

lemma symmDiff_singleton_of_notMem {U : Finset V} {i : V} (h : i ∉ U) :
    U ∆ {i} = insert i U := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  by_cases hx : x = i
  · subst hx; simp [h]
  · simp [hx]

lemma sum_toggle (ψ : Finset V → ℝ) (U : Finset V) :
    ∑ i, ψ (U ∆ {i}) = raise ψ U + lower ψ U := by
  rw [raise_apply, lower_apply, ← Finset.sum_add_sum_compl U]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [symmDiff_singleton_of_mem hi]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [symmDiff_singleton_of_notMem (Finset.mem_compl.mp hi)]

/-- The weights of the double counting. -/
private noncomputable def wt (n m : ℕ) : ℝ :=
  if Odd m then (-1) ^ (m / 2) * ((m / 2)! : ℝ) * ((n - 1 - m / 2)! : ℝ) else 0

private lemma wt_even (n j : ℕ) : wt n (2 * j) = 0 := by
  unfold wt; rw [ite_eq_right]; simp

private lemma wt_odd (n j : ℕ) : wt n (2 * j + 1) = (-1) ^ j * (j ! : ℝ) * ((n - 1 - j)! : ℝ) := by
  unfold wt
  have h : Odd (2 * j + 1) := ⟨j, rfl⟩
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [ite_eq_left h, h2]

private lemma wt_rec {n m : ℕ} (h0 : 0 < m) (h1 : m < 2 * n) :
    (m : ℝ) * wt n (m - 1) + ((2 * n : ℕ) - m : ℝ) * wt n (m + 1) = 0 := by
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
  · obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, n = p + q + 2 := ⟨n - p - 2, by omega⟩
    have e1 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
    rw [e1, wt_odd, wt_odd]
    have e2 : p + q + 2 - 1 - p = q + 1 := by omega
    have e3 : p + q + 2 - 1 - (p + 1) = q := by omega
    rw [e2, e3, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast; ring
  · have e1 : 2 * j + 1 - 1 = 2 * j := by omega
    have e2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [e1, e2, wt_even, wt_even]; ring

/-- **A singlet is even or odd under turning all spins over, with the sign `(-1)^n`.** -/
theorem singlet_flip {n : ℕ} (hn : 0 < n) (hN : Fintype.card V = 2 * n) {ψ : Finset V → ℝ}
    (hψ : ψ ∈ (Num n : Submodule ℝ (Finset V → ℝ))) (h : raise ψ = 0) (U : Finset V) :
    ψ Uᶜ = (-1) ^ n * ψ U := by
  have hX : ∀ W : Finset V, ∑ i, ψ (W ∆ {i}) = 0 := by
    intro W; rw [sum_toggle, h, lower_eq_zero hN hψ h]; simp
  -- double counting
  have h1 : ∑ T : Finset V, wt n T.card * ∑ i, ψ ((U ∆ T) ∆ {i}) = 0 :=
    Finset.sum_eq_zero fun T _ => by rw [hX, mul_zero]
  have h2 : ∑ T : Finset V, wt n T.card * ∑ i, ψ ((U ∆ T) ∆ {i})
      = ∑ T : Finset V, ψ (U ∆ T) * ∑ i, wt n (T ∆ {i}).card := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
      (f := fun T i => ψ (U ∆ T) * wt n (T ∆ {i}).card)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv : Involutive fun T : Finset V => T ∆ {i} := fun T => symmDiff_symmDiff_cancel_right _ _
    refine Fintype.sum_equiv hinv.toPerm _ _ fun T => ?_
    change _ = ψ (U ∆ (T ∆ {i})) * wt n ((T ∆ {i}) ∆ {i}).card
    rw [symmDiff_symmDiff_cancel_right, symmDiff_assoc, mul_comm]
  have h3 : ∀ T : Finset V, ∑ i, wt n (T ∆ {i}).card
      = (T.card : ℝ) * wt n (T.card - 1) + ((2 * n : ℕ) - T.card : ℝ) * wt n (T.card + 1) := by
    intro T
    rw [← Finset.sum_add_sum_compl T]
    congr 1
    · rw [Finset.sum_congr rfl fun i hi => by
        rw [symmDiff_singleton_of_mem hi, Finset.card_erase_of_mem hi]]
      rw [Finset.sum_const, nsmul_eq_mul]
    · rw [Finset.sum_congr rfl fun i hi => by
        rw [symmDiff_singleton_of_notMem (Finset.mem_compl.mp hi),
          Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, hN,
        Nat.cast_sub (by rw [← hN]; exact Finset.card_le_univ T)]
  rw [h2] at h1
  simp only [h3] at h1
  have hne : (∅ : Finset V) ≠ univ := by
    intro h0
    have := congrArg Finset.card h0
    rw [Finset.card_empty, Finset.card_univ, hN] at this
    omega
  rw [← Finset.add_sum_erase _ _ (mem_univ ∅),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, mem_univ univ⟩),
    Finset.sum_eq_zero] at h1
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have e1 : wt (p + 1) 1 = (p ! : ℝ) := by
      have := wt_odd (p + 1) 0
      simpa using this
    have e2 : wt (p + 1) (2 * (p + 1) - 1) = (-1) ^ p * (p ! : ℝ) := by
      have h4 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
      rw [h4, wt_odd]; simp
    have e3 : U ∆ (∅ : Finset V) = U := by rw [← Finset.bot_eq_empty, symmDiff_bot]
    have e4 : U ∆ (univ : Finset V) = Uᶜ := by
      ext x; simp [Finset.mem_symmDiff]
    rw [Finset.card_empty, Finset.card_univ, hN, zero_add, e1, e2, e3, e4] at h1
    push_cast at h1
    have hp : (p ! : ℝ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
    have hp1 : (2 * ((p : ℝ) + 1)) ≠ 0 := by positivity
    have h5 : (2 * ((p : ℝ) + 1)) * (p ! : ℝ) * (ψ U + (-1) ^ p * ψ Uᶜ) = 0 := by
      linear_combination h1
    have h6 := (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hp1 hp)
    have h7 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by
      rw [← mul_pow]; norm_num
    rw [pow_succ]
    linear_combination ((-1 : ℝ) ^ p) * h6 - ψ Uᶜ * h7
  · intro T hT
    simp only [Finset.mem_erase, mem_univ, and_true, ne_eq] at hT
    have h4 : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT.2)
    have h5 : T.card < 2 * n := by
      rw [← hN]
      exact lt_of_le_of_ne (Finset.card_le_univ T) fun h => hT.1 (Finset.card_eq_iff_eq_univ T |>.mp h)
    rw [wt_rec h4 h5, mul_zero]

/-! ### Reference states -/

/-- The state with amplitudes `(-1)^b a! b!`. -/
noncomputable def refState (A : Finset V) (k : ℕ) : Finset V → ℝ := fun U =>
  if U.card = k then (-1) ^ (U \ A).card * ((U ∩ A).card ! : ℝ) * ((U \ A).card ! : ℝ) else 0

lemma raise_refState {A : Finset V} {k : ℕ} (hA : A.card ≤ k) (hA' : Aᶜ.card ≤ k) :
    raise (refState A k) = 0 := by
  ext U
  rw [raise_apply, Pi.zero_apply]
  by_cases hU : U.card = k + 1
  · have hc := Finset.card_inter_add_card_sdiff U A
    have ha : (U ∩ A).card ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans hA
    have hb : (U \ A).card ≤ k := (Finset.card_le_card (fun x hx => by
      rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2)).trans hA'
    obtain ⟨a, haa⟩ : ∃ a, (U ∩ A).card = a + 1 := ⟨(U ∩ A).card - 1, by omega⟩
    obtain ⟨b, hbb⟩ : ∃ b, (U \ A).card = b + 1 := ⟨(U \ A).card - 1, by omega⟩
    rw [← Finset.sum_inter_add_sum_sdiff U A]
    have e1 : ∀ i ∈ U ∩ A, refState A k (U.erase i)
        = (-1) ^ (b + 1) * (a ! : ℝ) * ((b + 1)! : ℝ) := by
      intro i hi
      rw [Finset.mem_inter] at hi
      have c1 : (U.erase i).card = k := by rw [Finset.card_erase_of_mem hi.1]; omega
      have c2 : U.erase i \ A = U \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by rintro rfl; exact h2 hi.2, h1⟩, h2⟩
      have c3 : U.erase i ∩ A = (U ∩ A).erase i := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
      have c4 : (U.erase i ∩ A).card = a := by
        rw [c3, Finset.card_erase_of_mem (Finset.mem_inter.mpr hi), haa]; omega
      simp only [refState, c1, ite_true, c2, c4, hbb]
    have e2 : ∀ i ∈ U \ A, refState A k (U.erase i)
        = (-1) ^ b * ((a + 1)! : ℝ) * (b ! : ℝ) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      have c1 : (U.erase i).card = k := by rw [Finset.card_erase_of_mem hi.1]; omega
      have c2 : U.erase i ∩ A = U ∩ A := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by rintro rfl; exact hi.2 h2, h1⟩, h2⟩
      have c3 : U.erase i \ A = (U \ A).erase i := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have c4 : (U.erase i \ A).card = b := by
        rw [c3, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hi), hbb]; omega
      simp only [refState, c1, ite_true, c2, c4, haa]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, haa, hbb, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast; ring
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : (U.erase i).card ≠ k := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    simp [refState, this]

end FirstTriplet
