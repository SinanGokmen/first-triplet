import FirstTriplet.Standard
import FirstTriplet.AnySpin

/-!
# Checks of the definitions

Small facts that identify the operators of this project with the usual ones of the textbooks.

* `S i · S j` has the value `-3/4` in the singlet and `1/4` in the triplet of two spins;
* the field operators satisfy the canonical anticommutation relations, `c†` is the adjoint of `c`,
  and the vacuum is annihilated by all `c`;
* `S² ψ = 0` and `S² ψ = 2 ψ` are the values `S (S + 1)` for `S = 0` and `S = 1`: on the simplest
  states of two electrons they are attained by the covalent singlet and by the triplet.
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

section Spins

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem spinDot_singlet {i j : V} (hij : i ≠ j) {ψ : Finset V → ℝ}
    (h : perm (Equiv.swap i j) ψ = -ψ) : spinDot i j ψ = (-(3 / 4) : ℝ) • ψ := by
  rw [spinDot_lin hij, h]; module

theorem spinDot_triplet {i j : V} (hij : i ≠ j) {ψ : Finset V → ℝ}
    (h : perm (Equiv.swap i j) ψ = ψ) : spinDot i j ψ = (1 / 4 : ℝ) • ψ := by
  rw [spinDot_lin hij, h]; module

end Spins

section Fermions

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The canonical anticommutation relations. -/
theorem car (i j : ι) (ψ : Finset ι → ℝ) :
    ann i (cre j ψ) + cre j (ann i ψ) = (if i = j then ψ else 0) ∧
      ann i (ann j ψ) + ann j (ann i ψ) = 0 ∧ cre i (cre j ψ) + cre j (cre i ψ) = 0 := by
  refine ⟨by rw [ann_cre]; abel, by rw [ann_ann]; abel, by rw [cre_cre]; abel⟩

/-- `c†` is the adjoint of `c`. -/
theorem cre_adjoint (i : ι) (φ ψ : Finset ι → ℝ) : φ ⬝ᵥ ann i ψ = cre i φ ⬝ᵥ ψ := dot_ann i φ ψ

/-- The vacuum is annihilated by all `c`. -/
theorem ann_vacuum (i : ι) : ann i (Pi.single ∅ 1 : Finset ι → ℝ) = 0 := by
  ext S
  rw [ann_apply, Pi.zero_apply]
  split_ifs
  · rfl
  · rw [Pi.single_eq_of_ne (insert_ne_empty i S), mul_zero]

end Fermions

section TwoElectrons

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Two electrons with spin up, on the atoms `x` and `y`. -/
noncomputable def upUp (x y : V) : Finset (Mode V) → ℝ := Pi.single (conf {x, y} ∅) 1

/-- Two electrons with parallel spins form a triplet. -/
theorem sSq_upUp {x y : V} (hxy : x ≠ y) : sSq (upUp x y) = (2 : ℝ) • upUp x y := by
  have h1 : upUp x y ∈ (Sec 2 0 : Submodule ℝ (Finset (Mode V) → ℝ)) := by
    rw [mem_sec]
    intro α β h
    unfold upUp
    rw [Pi.single_eq_of_ne]
    intro e
    have e1 := congrArg ups e
    have e2 := congrArg dns e
    rw [ups_conf, ups_conf] at e1
    rw [dns_conf, dns_conf] at e2
    exact h ⟨by rw [e1, card_pair hxy], by rw [e2, card_empty]⟩
  have h2 : sPlus (upUp x y) = 0 := by
    refine state_ext fun α β => ?_
    rw [sPlus_def, Finset.sum_apply, Pi.zero_apply]
    refine sum_eq_zero fun z _ => ?_
    rw [mv_up_dn]
    split_ifs
    · unfold upUp
      rw [Pi.single_eq_of_ne, mul_zero, mul_zero, mul_zero]
      intro e
      have e2 := congrArg dns e
      rw [dns_conf, dns_conf] at e2
      exact insert_ne_empty z β e2
    · rfl
  rw [sSq_sec h1, h2, map_zero, zero_add]
  norm_num

end TwoElectrons

end FirstTriplet
