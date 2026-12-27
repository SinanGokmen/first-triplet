import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Connected couplings

A set of up spins can be moved to every other set with the same number of elements by swaps along
the edges of a connected graph.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Swaps along the edges of a connected graph generate all permutations. -/
lemma closure_swaps_eq_top {r : V → V → Prop}
    (hconn : (SimpleGraph.fromRel r).Connected) :
    Subgroup.closure {σ : Equiv.Perm V | ∃ i j, i ≠ j ∧ r i j ∧ σ = Equiv.swap i j} = ⊤ := by
  set P : Set (Equiv.Perm V) := {σ | ∃ i j, i ≠ j ∧ r i j ∧ σ = Equiv.swap i j} with hP
  have hS : ∀ σ ∈ P, σ.IsSwap := by
    rintro σ ⟨i, j, hij, -, rfl⟩; exact ⟨i, j, hij, rfl⟩
  have hreach : ∀ x y : V, (SimpleGraph.fromRel r).Reachable x y →
      Equiv.swap x y ∈ Subgroup.closure P := by
    intro x y h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rw [Equiv.swap_self]; exact Subgroup.one_mem _
    | tail _ hab ih =>
      rename_i b c _
      rw [SimpleGraph.fromRel_adj] at hab
      have h1 : Equiv.swap b c ∈ Subgroup.closure P := by
        rcases hab.2 with h | h
        · exact Subgroup.subset_closure ⟨b, c, hab.1, h, rfl⟩
        · rw [Equiv.swap_comm]
          exact Subgroup.subset_closure ⟨c, b, hab.1.symm, h, rfl⟩
      exact SubmonoidClass.swap_mem_trans (Subgroup.closure P) ih h1
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨x, y, -, rfl⟩
  exact hreach x y (hconn.preconnected x y)

/-- Two finite sets of the same size are related by a permutation. -/
lemma exists_perm_map {S S' : Finset V} (h : S.card = S'.card) :
    ∃ σ : Equiv.Perm V, S.map σ.toEmbedding = S' := by
  have e : {x // x ∈ S} ≃ {x // x ∈ S'} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact e.extendSubtype_mem x hx
  · intro hy
    refine ⟨(e.extendSubtype).symm y, ?_, by simp⟩
    by_contra hx
    exact e.extendSubtype_not_mem _ hx (by simpa using hy)

/-- A family of sets that is stable under swaps along the edges of a connected graph contains with
one set all sets of the same size. -/
theorem all_of_swaps {r : V → V → Prop} (hconn : (SimpleGraph.fromRel r).Connected)
    {P : Finset V → Prop}
    (hP : ∀ i j, i ≠ j → r i j → ∀ U, P U → P (U.map (Equiv.swap i j).toEmbedding))
    {U U' : Finset V} (hU : P U) (hcard : U.card = U'.card) : P U' := by
  obtain ⟨σ, rfl⟩ := exists_perm_map hcard
  have hσ : σ ∈ Subgroup.closure {σ : Equiv.Perm V | ∃ i j, i ≠ j ∧ r i j ∧ σ = Equiv.swap i j} := by
    rw [closure_swaps_eq_top hconn]; exact Subgroup.mem_top σ
  have key : ∀ U : Finset V, P U ↔ P (U.map σ.toEmbedding) := by
    clear hcard
    induction hσ using Subgroup.closure_induction with
    | mem σ h =>
      obtain ⟨i, j, hij, hr, rfl⟩ := h
      intro U
      refine ⟨hP i j hij hr U, fun h => ?_⟩
      have := hP i j hij hr _ h
      rwa [Finset.map_map, show (Equiv.swap i j).toEmbedding.trans (Equiv.swap i j).toEmbedding
        = Function.Embedding.refl V by ext x; simp, Finset.map_refl] at this
    | one =>
      intro U
      have : U.map (1 : Equiv.Perm V).toEmbedding = U := Finset.map_refl
      rw [this]
    | mul σ τ _ _ ih1 ih2 =>
      intro U
      have : U.map (σ * τ).toEmbedding = (U.map τ.toEmbedding).map σ.toEmbedding := by
        rw [Finset.map_map]; rfl
      rw [this, ← ih1, ← ih2]
    | inv σ _ ih =>
      intro U
      have : (U.map (σ⁻¹).toEmbedding).map σ.toEmbedding = U := by
        rw [Finset.map_map, show (σ⁻¹).toEmbedding.trans σ.toEmbedding
          = Function.Embedding.refl V by ext x; simp, Finset.map_refl]
      rw [ih (U.map (σ⁻¹).toEmbedding), this]
  exact (key U).mp hU

end FirstTriplet
