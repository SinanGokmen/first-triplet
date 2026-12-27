import FirstTriplet.HubbardMain

/-!
# The theorem for the Hubbard model in its usual form

`hubbardU t u = - ∑ x y σ, t x y c†_{xσ} c_{yσ} + u ∑ x, n_{x↑} n_{x↓}`.

With one electron per atom it differs from `hubbard t (fun _ => u)` by the constant `u |V| / 4`.
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The Hubbard Hamiltonian in its usual form. -/
noncomputable def hubbardU (t : V → V → ℝ) (u : ℝ) : Op (Mode V) :=
  -hop t + u • ∑ x, num (up x) ∘ₗ num (dn x)

lemma sum_hlf (α : Finset V) : ∑ x, hlf x α = (α.card : ℝ) - Fintype.card V / 2 := by
  unfold hlf
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e1 : (univ.filter fun x => x ∈ α) = α := by ext; simp
  have e2 : (univ.filter fun x => ¬ x ∈ α) = αᶜ := by ext; simp
  rw [e1, e2, card_compl, Nat.cast_sub (card_le_univ α)]; ring

/-- With one electron per atom the two forms differ by a constant. -/
lemma hubbardU_eq (t : V → V → ℝ) (u : ℝ) {ψ : Finset (Mode V) → ℝ}
    (hψ : nEl ψ = (Fintype.card V : ℝ) • ψ) :
    hubbardU t u ψ = hubbard t (fun _ => u) ψ + (u * Fintype.card V / 4) • ψ := by
  have h1 : hubbardU t u ψ = -hop t ψ + u • ∑ x, num (up x) (num (dn x) ψ) := by
    simp only [hubbardU, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply]
  rw [h1, hubbard_apply, add_assoc]
  congr 1
  refine state_ext fun α β => ?_
  have h2 := congrFun hψ (conf α β)
  rw [nEl_apply, Pi.smul_apply, smul_eq_mul, card_conf] at h2
  push_cast at h2
  have h3 : ∀ x, num (up x) (num (dn x) ψ) (conf α β)
      = (hlf x α * hlf x β + (hlf x α + hlf x β) / 2 + 1 / 4) * ψ (conf α β) := by
    intro x
    rw [num_apply, num_apply]
    simp only [up_mem_conf, dn_mem_conf]
    unfold hlf
    by_cases ha : x ∈ α <;> by_cases hb : x ∈ β <;> simp only [ha, hb, ite_true, ite_false] <;> ring
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, h3, onsite_apply]
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, ← sum_div, sum_add_distrib, sum_hlf, sum_hlf,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  linear_combination (u / 2) * h2

/-- **The first excited state of the half-filled Hubbard model on a balanced bipartite connected
graph is a triplet.** -/
theorem hubbardU_first_excited_triplet [Nonempty V] {A : Finset V} {t : V → V → ℝ} {u : ℝ}
    (hbal : 2 * A.card = Fintype.card V) (h : Alternant A t)
    (hconn : (SimpleGraph.fromRel fun x y => t x y ≠ 0).Connected) (hu : 0 < u) :
    ∃ (G T : Finset (Mode V) → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧
      nEl G = (Fintype.card V : ℝ) • G ∧ hubbardU t u G = E₀ • G ∧ sSq G = 0 ∧
      nEl T = (Fintype.card V : ℝ) • T ∧ hubbardU t u T = E₁ • T ∧ sSq T = (2 : ℝ) • T ∧
      E₀ < E₁ ∧ ∀ ψ, nEl ψ = (Fintype.card V : ℝ) • ψ → G ⬝ᵥ ψ = 0 →
        E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ hubbardU t u ψ := by
  obtain ⟨G, T, E₀, E₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hubbard_first_excited_triplet hbal h hconn (U := fun _ => u) fun _ => hu
  refine ⟨G, T, E₀ + u * Fintype.card V / 4, E₁ + u * Fintype.card V / 4, h1, h2, h3, ?_, h5, h6,
    ?_, h8, by linarith, fun ψ hψ hG => ?_⟩
  · rw [hubbardU_eq t u h3, h4, ← add_smul]
  · rw [hubbardU_eq t u h6, h7, ← add_smul]
  · rw [hubbardU_eq t u hψ, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul]
    linarith [h10 ψ hψ hG]

end FirstTriplet
