import FirstTriplet.Variational

/-!
# Spin operators

A state of a system of spins 1/2 is a function on the sets `U : Finset V` of up spins.
We define the local spin operators, the exchange `S i · S j`, the Heisenberg Hamiltonian and the
square of the total spin, and prove the algebra that is needed later:

* Dirac's identity `S i · S j = (swap i j)/2 - 1/4`;
* the total raising and lowering operators commute with every permutation of the sites;
* `S² = S⁻ S⁺ + Sᶻ (Sᶻ + 1)`.
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Sᶻ` at the site `i`. -/
noncomputable def Sz (i : V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun ψ U := (if i ∈ U then (1 / 2 : ℝ) else -(1 / 2)) * ψ U
  map_add' ψ φ := by ext U; simp [mul_add]
  map_smul' a ψ := by ext U; simp; split_ifs <;> ring

/-- `S⁺` at the site `i`: flips a down spin up. -/
def Sp (i : V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun ψ U := if i ∈ U then ψ (U.erase i) else 0
  map_add' ψ φ := by ext U; by_cases h : i ∈ U <;> simp [h]
  map_smul' a ψ := by ext U; by_cases h : i ∈ U <;> simp [h]

/-- `S⁻` at the site `i`: flips an up spin down. -/
def Sm (i : V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun ψ U := if i ∈ U then 0 else ψ (insert i U)
  map_add' ψ φ := by ext U; by_cases h : i ∈ U <;> simp [h]
  map_smul' a ψ := by ext U; by_cases h : i ∈ U <;> simp [h]

/-- The scalar product `S i · S j = Sᶻᵢ Sᶻⱼ + (S⁺ᵢ S⁻ⱼ + S⁻ᵢ S⁺ⱼ) / 2`. -/
noncomputable def spinDot (i j : V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) :=
  Sz i * Sz j + (1 / 2 : ℝ) • (Sp i * Sm j + Sm i * Sp j)

/-- The Heisenberg Hamiltonian `H = ∑ J i j S i · S j`, the sum over all pairs `i ≠ j`. -/
noncomputable def heisenberg (J : V → V → ℝ) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else J i j • spinDot i j

/-- The square of the total spin, `S² = ∑ i, ∑ j, S i · S j`. -/
noncomputable def spinSq : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) := ∑ i : V, ∑ j : V, spinDot i j

/-- Total raising operator. -/
def raise : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) := ∑ i : V, Sp i

/-- Total lowering operator. -/
def lower : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) := ∑ i : V, Sm i

lemma Sz_apply (i : V) (ψ : Finset V → ℝ) (U : Finset V) :
    Sz i ψ U = (if i ∈ U then (1 / 2 : ℝ) else -(1 / 2)) * ψ U := rfl

lemma Sp_apply (i : V) (ψ : Finset V → ℝ) (U : Finset V) :
    Sp i ψ U = if i ∈ U then ψ (U.erase i) else 0 := rfl

lemma Sm_apply (i : V) (ψ : Finset V → ℝ) (U : Finset V) :
    Sm i ψ U = if i ∈ U then 0 else ψ (insert i U) := rfl

lemma raise_apply (ψ : Finset V → ℝ) (U : Finset V) : raise ψ U = ∑ i ∈ U, ψ (U.erase i) := by
  simp [raise, LinearMap.sum_apply, Finset.sum_apply, Sp_apply, Finset.sum_ite_mem]

lemma lower_apply (ψ : Finset V → ℝ) (U : Finset V) :
    lower ψ U = ∑ i ∈ Uᶜ, ψ (insert i U) := by
  simp only [lower, LinearMap.sum_apply, Finset.sum_apply, Sm_apply]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => i ∈ U)]
  rw [Finset.sum_eq_zero, zero_add]
  · have : (univ.filter fun i => ¬ i ∈ U) = Uᶜ := by ext; simp
    rw [this]
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
  · intro i hi; simp at hi; simp [hi]

/-! ### Permutations of the sites -/

/-- Action of a permutation of the sites. -/
def perm (σ : Equiv.Perm V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun ψ U := ψ (U.map σ.toEmbedding)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma perm_apply (σ : Equiv.Perm V) (ψ : Finset V → ℝ) (U : Finset V) :
    perm σ ψ U = ψ (U.map σ.toEmbedding) := rfl

lemma mem_map_swap {i j x : V} {U : Finset V} :
    x ∈ U.map (Equiv.swap i j).toEmbedding ↔ Equiv.swap i j x ∈ U := by
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

/-- **Dirac's identity.** -/
theorem spinDot_eq {i j : V} (hij : i ≠ j) (ψ : Finset V → ℝ) (U : Finset V) :
    spinDot i j ψ U = perm (Equiv.swap i j) ψ U / 2 - ψ U / 4 := by
  simp only [spinDot, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sz_apply, Sp_apply, Sm_apply, perm_apply]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
  · have e : U.map (Equiv.swap i j).toEmbedding = U := by
      ext x; rw [mem_map_swap]
      by_cases h1 : x = i
      · subst h1; simp [hi, hj]
      · by_cases h2 : x = j
        · subst h2; simp [hi, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [hi, hj, hij.symm, e]; ring
  · have e : U.map (Equiv.swap i j).toEmbedding = insert j (U.erase i) := by
      ext x; rw [mem_map_swap]
      by_cases h1 : x = i
      · subst h1; simp [hj, hij]
      · by_cases h2 : x = j
        · subst h2; simp [hi]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
    simp [hi, hj, hij.symm, e]; ring
  · have e : U.map (Equiv.swap i j).toEmbedding = (insert i U).erase j := by
      ext x; rw [mem_map_swap]
      by_cases h1 : x = i
      · subst h1; simp [hj, hij]
      · by_cases h2 : x = j
        · subst h2; simp [hi]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
    simp [hi, hj, hij.symm, e]; ring
  · have e : U.map (Equiv.swap i j).toEmbedding = U := by
      ext x; rw [mem_map_swap]
      by_cases h1 : x = i
      · subst h1; simp [hi, hj]
      · by_cases h2 : x = j
        · subst h2; simp [hi, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [hi, hj, hij.symm, e]; ring

lemma raise_perm (σ : Equiv.Perm V) (ψ : Finset V → ℝ) :
    raise (perm σ ψ) = perm σ (raise ψ) := by
  ext U
  rw [raise_apply, perm_apply, raise_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [perm_apply, Finset.map_erase]

lemma lower_perm (σ : Equiv.Perm V) (ψ : Finset V → ℝ) :
    lower (perm σ ψ) = perm σ (lower ψ) := by
  ext U
  rw [lower_apply, perm_apply, lower_apply]
  have : (U.map σ.toEmbedding)ᶜ = Uᶜ.map σ.toEmbedding := by
    ext x; simp [Finset.mem_map_equiv]
  rw [this, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [perm_apply, Finset.map_insert]

/-! ### Total spin -/

lemma Sp_Sm_comm {i j : V} (hij : i ≠ j) : (Sp i * Sm j : (Finset V → ℝ) →ₗ[ℝ] _) = Sm j * Sp i := by
  refine LinearMap.ext fun ψ => funext fun U => ?_
  simp only [Module.End.mul_apply, Sp_apply, Sm_apply]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [hi, hj, hij, hij.symm, Finset.erase_insert_of_ne]

lemma Sp_Sm_self (i : V) :
    (Sp i * Sm i : (Finset V → ℝ) →ₗ[ℝ] _) = Sm i * Sp i + (2 : ℝ) • Sz i := by
  refine LinearMap.ext fun ψ => funext fun U => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, Sp_apply, Sm_apply, Sz_apply, smul_eq_mul]
  by_cases hi : i ∈ U
  · simp [hi]
  · simp [hi]

/-- Functions supported on sets of `k` up spins. -/
abbrev Num (k : ℕ) : Submodule ℝ (Finset V → ℝ) := supp fun U : Finset V => U.card = k

lemma sum_Sz_apply (ψ : Finset V → ℝ) (U : Finset V) :
    (∑ i : V, Sz i) ψ U = ((U.card : ℝ) - Fintype.card V / 2) * ψ U := by
  simp only [LinearMap.sum_apply, Finset.sum_apply, Sz_apply]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e1 : (univ.filter fun i => i ∈ U) = U := by ext; simp
  have e2 : (univ.filter fun i => ¬ i ∈ U) = Uᶜ := by ext; simp
  rw [e1, e2, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ U)]
  ring

lemma sum_Sz_of_num {k : ℕ} {ψ : Finset V → ℝ} (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) :
    (∑ i : V, Sz i) ψ = ((k : ℝ) - Fintype.card V / 2) • ψ := by
  ext U
  rw [sum_Sz_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hU : U.card = k
  · rw [hU]
  · rw [h U hU]; ring

/-- The commutator `[S⁺, S⁻] = 2 Sᶻ`. -/
lemma raise_mul_lower :
    (raise * lower : (Finset V → ℝ) →ₗ[ℝ] _) = lower * raise + (2 : ℝ) • ∑ i : V, Sz i := by
  have e1 : (raise * lower : (Finset V → ℝ) →ₗ[ℝ] _) = ∑ i : V, ∑ j : V, Sp i * Sm j := by
    rw [raise, lower, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have e2 : (lower * raise : (Finset V → ℝ) →ₗ[ℝ] _) = ∑ i : V, ∑ j : V, Sm j * Sp i := by
    rw [raise, lower, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  rw [e1, e2, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => Sm j * Sp i)
    (mem_univ i), Sp_Sm_self]
  rw [Finset.sum_congr rfl fun j hj => Sp_Sm_comm (Finset.ne_of_mem_erase hj).symm]
  abel

lemma spinSq_eq :
    (spinSq : (Finset V → ℝ) →ₗ[ℝ] _)
      = lower * raise + (∑ i : V, Sz i) * (∑ i : V, Sz i) + ∑ i : V, Sz i := by
  have e1 : (spinSq : (Finset V → ℝ) →ₗ[ℝ] _)
      = (∑ i : V, Sz i) * (∑ i : V, Sz i) + (1 / 2 : ℝ) • (raise * lower + lower * raise) := by
    unfold spinSq spinDot raise lower
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_mul_sum]
  rw [e1, raise_mul_lower]
  refine LinearMap.ext fun ψ => funext fun U => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma spinSq_of_num {k : ℕ} {ψ : Finset V → ℝ} (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) :
    spinSq ψ = lower (raise ψ) + (((k : ℝ) - Fintype.card V / 2)
      * ((k : ℝ) - Fintype.card V / 2 + 1)) • ψ := by
  rw [spinSq_eq, LinearMap.add_apply, LinearMap.add_apply, Module.End.mul_apply,
    Module.End.mul_apply, sum_Sz_of_num h, map_smul, sum_Sz_of_num h, smul_smul, add_assoc,
    ← add_smul]
  congr 2; ring

lemma raise_lower_of_num {k : ℕ} {ψ : Finset V → ℝ}
    (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) :
    raise (lower ψ) = lower (raise ψ) + (2 * ((k : ℝ) - Fintype.card V / 2)) • ψ := by
  have := congrArg (fun T : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) => T ψ) (raise_mul_lower (V := V))
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at this
  rw [this, sum_Sz_of_num h, smul_smul]

lemma raise_num {k : ℕ} {ψ : Finset V → ℝ} (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) :
    raise ψ ∈ (Num (k + 1) : Submodule ℝ (Finset V → ℝ)) := by
  intro U hU
  rw [raise_apply]
  refine Finset.sum_eq_zero fun i hi => h _ fun (h1 : (U.erase i).card = k) => hU ?_
  change U.card = k + 1
  rw [Finset.card_erase_of_mem hi] at h1
  have := Finset.card_pos.mpr ⟨i, hi⟩
  omega

lemma lower_num {k : ℕ} {ψ : Finset V → ℝ} (h : ψ ∈ (Num (k + 1) : Submodule ℝ (Finset V → ℝ))) :
    lower ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ)) := by
  intro U hU
  rw [lower_apply]
  refine Finset.sum_eq_zero fun i hi => h _ fun (h1 : (insert i U).card = k + 1) => hU ?_
  change U.card = k
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)] at h1
  omega

/-- `S⁺` and `S⁻` are adjoint to each other. -/
lemma raise_adj (x y : Finset V → ℝ) : x ⬝ᵥ raise y = lower x ⬝ᵥ y := by
  have h : ∀ i : V, x ⬝ᵥ Sp i y = Sm i x ⬝ᵥ y := by
    intro i
    unfold dotProduct
    refine Finset.sum_bij_ne_zero (fun U _ _ => U.erase i) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · intro U _ hU U' _ hU' h
      have h1 : i ∈ U := by by_contra h1; simp [Sp_apply, h1] at hU
      have h2 : i ∈ U' := by by_contra h2; simp [Sp_apply, h2] at hU'
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
    · intro U _ hU
      have h1 : i ∉ U := by intro h1; simp [Sm_apply, h1] at hU
      refine ⟨insert i U, mem_univ _, ?_, Finset.erase_insert h1⟩
      simpa [Sp_apply, Sm_apply, h1, Finset.erase_insert h1] using hU
    · intro U _ hU
      have h1 : i ∈ U := by by_contra h1; simp [Sp_apply, h1] at hU
      simp [Sp_apply, Sm_apply, h1, Finset.insert_erase h1]
  simp only [raise, lower, LinearMap.sum_apply]
  rw [dotProduct_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun i _ => h i

end FirstTriplet
