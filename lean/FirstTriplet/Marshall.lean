import FirstTriplet.Generator
import FirstTriplet.Connected
import FirstTriplet.Spin

/-!
# Marshall gauge and sublattice rotation

The map `theta A` multiplies the amplitude of `U` by the Marshall sign and writes the
configuration relative to the Néel state `A`.  It turns the Heisenberg Hamiltonian of an
unfrustrated magnet into `energyShift - ∑ |J i j| bond i j`.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Marshall sign `(-1)^(number of up spins outside A)`. -/
noncomputable def sgn (A U : Finset V) : ℝ := ∏ x ∈ U, if x ∈ A then (1 : ℝ) else -1

lemma sgn_eq_pow (A U : Finset V) : sgn A U = (-1) ^ (U \ A).card := by
  unfold sgn
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  ext x; simp

lemma sgn_mul_self (A U : Finset V) : sgn A U * sgn A U = 1 := by
  rw [sgn_eq_pow, ← mul_pow]; norm_num

lemma sgn_tog {A U : Finset V} {i j : V} (h : ¬ (i ∈ U ↔ j ∈ U)) :
    sgn A (tog i j U) = (if (i ∈ A ↔ j ∈ A) then 1 else -1) * sgn A U := by
  have main : ∀ a b : V, a ≠ b → a ∈ U → b ∉ U →
      sgn A (tog a b U) = (if (a ∈ A ↔ b ∈ A) then 1 else -1) * sgn A U := by
    intro a b hab ha hb
    have e : tog a b U = insert b (U.erase a) := by
      ext x; simp only [mem_tog, Finset.mem_insert, Finset.mem_erase]
      by_cases h1 : x = a
      · subst h1; simp [ha, hab]
      · by_cases h2 : x = b
        · subst h2; simp [hb]
        · simp [h1, h2]
    have e2 : sgn A U = (if a ∈ A then (1 : ℝ) else -1) * ∏ x ∈ U.erase a,
        if x ∈ A then (1 : ℝ) else -1 := (Finset.mul_prod_erase U _ ha).symm
    rw [e2, e, sgn, Finset.prod_insert (by simp [hb])]
    by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> simp [h1, h2]
  have hij : i ≠ j := by rintro rfl; exact h Iff.rfl
  by_cases hi : i ∈ U
  · have hj : j ∉ U := fun hj => h ⟨fun _ => hj, fun _ => hi⟩
    exact main i j hij hi hj
  · have hj : j ∈ U := by by_contra hj; exact h ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    have : tog i j U = tog j i U := by simp [tog, Finset.pair_comm]
    rw [this, main j i hij.symm hj hi]
    simp only [iff_comm]

/-- Marshall gauge and rotation to the frame of the Néel state `A`. -/
noncomputable def theta (A : Finset V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun ψ S := sgn A (S ∆ A) * ψ (S ∆ A)
  map_add' ψ φ := by ext S; simp [mul_add]
  map_smul' a ψ := by ext S; simp; ring

/-- The inverse of `theta`. -/
noncomputable def thetaInv (A : Finset V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun φ U := sgn A U * φ (U ∆ A)
  map_add' ψ φ := by ext S; simp [mul_add]
  map_smul' a ψ := by ext S; simp; ring

lemma theta_apply (A : Finset V) (ψ : Finset V → ℝ) (S : Finset V) :
    theta A ψ S = sgn A (S ∆ A) * ψ (S ∆ A) := rfl

lemma thetaInv_apply (A : Finset V) (φ : Finset V → ℝ) (U : Finset V) :
    thetaInv A φ U = sgn A U * φ (U ∆ A) := rfl

lemma theta_thetaInv (A : Finset V) (φ : Finset V → ℝ) : theta A (thetaInv A φ) = φ := by
  ext S
  rw [theta_apply, thetaInv_apply, symmDiff_symmDiff_cancel_right, ← mul_assoc, sgn_mul_self,
    one_mul]

lemma thetaInv_theta (A : Finset V) (ψ : Finset V → ℝ) : thetaInv A (theta A ψ) = ψ := by
  ext U
  rw [thetaInv_apply, theta_apply, symmDiff_symmDiff_cancel_right, ← mul_assoc, sgn_mul_self,
    one_mul]

lemma theta_injective (A : Finset V) : Injective (theta A) :=
  LeftInverse.injective (thetaInv_theta A)

lemma dot_theta (A : Finset V) (x y : Finset V → ℝ) : theta A x ⬝ᵥ theta A y = x ⬝ᵥ y := by
  have hinv : Involutive fun S : Finset V => S ∆ A := fun S => symmDiff_symmDiff_cancel_right _ _
  unfold dotProduct
  refine Fintype.sum_equiv hinv.toPerm _ _ fun S => ?_
  change sgn A (S ∆ A) * x (S ∆ A) * (sgn A (S ∆ A) * y (S ∆ A)) = x (S ∆ A) * y (S ∆ A)
  linear_combination (x (S ∆ A) * y (S ∆ A)) * sgn_mul_self A (S ∆ A)

lemma theta_mem {A : Finset V} {k : ℕ} {ψ : Finset V → ℝ}
    (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) : theta A ψ ∈ supp (Sector A k) := by
  intro S hS
  rw [theta_apply, h (S ∆ A) hS, mul_zero]

lemma thetaInv_mem {A : Finset V} {k : ℕ} {φ : Finset V → ℝ} (h : φ ∈ supp (Sector A k)) :
    thetaInv A φ ∈ (Num k : Submodule ℝ (Finset V → ℝ)) := by
  intro U hU
  rw [thetaInv_apply, h, mul_zero]
  unfold Sector
  rw [symmDiff_symmDiff_cancel_right]; exact hU

lemma map_swap_eq (i j : V) (U : Finset V) : U.map (Equiv.swap i j).toEmbedding
    = if (i ∈ U ↔ j ∈ U) then U else tog i j U := by
  ext x
  rw [mem_map_swap]
  by_cases h : (i ∈ U ↔ j ∈ U)
  · rw [ite_eq_left h]
    by_cases h1 : x = i
    · subst h1; simp [h]
    · by_cases h2 : x = j
      · subst h2; simp [h]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [ite_eq_right h, mem_tog]
    by_cases h1 : x = i
    · subst h1; simp; tauto
    · by_cases h2 : x = j
      · subst h2; simp; tauto
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

/-- One exchange term in the rotated frame. -/
theorem theta_spinDot (A : Finset V) {i j : V} (hij : i ≠ j) (ψ : Finset V → ℝ) :
    theta A (spinDot i j ψ) =
      if (i ∈ A ↔ j ∈ A) then bond true i j (theta A ψ) - (3 / 4 : ℝ) • theta A ψ
      else (1 / 4 : ℝ) • theta A ψ - bond false i j (theta A ψ) := by
  ext S
  have hs : ∀ same : Bool, (same = true ↔ (i ∈ A ↔ j ∈ A)) →
      (Mix same i j S ↔ ¬ (i ∈ S ∆ A ↔ j ∈ S ∆ A)) := fun same h => mix_iff h S
  rw [theta_apply, spinDot_eq hij, perm_apply, map_swap_eq]
  by_cases hA : (i ∈ A ↔ j ∈ A)
  · have h1 := hs true (by simp [hA])
    rw [ite_eq_left hA]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bond_apply, theta_apply]
    by_cases hU : (i ∈ S ∆ A ↔ j ∈ S ∆ A)
    · have h2 : ¬ Mix true i j S := fun h => (h1.mp h) hU
      rw [ite_eq_left hU, ite_eq_right h2]; simp; ring
    · have h2 : Mix true i j S := h1.mpr hU
      rw [ite_eq_right hU, ite_eq_left h2, tog_symmDiff, sgn_tog hU, ite_eq_left hA]; ring
  · have h1 := hs false (by simp [hA])
    rw [ite_eq_right hA]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bond_apply, theta_apply]
    by_cases hU : (i ∈ S ∆ A ↔ j ∈ S ∆ A)
    · have h2 : ¬ Mix false i j S := fun h => (h1.mp h) hU
      rw [ite_eq_left hU, ite_eq_right h2]; simp; ring
    · have h2 : Mix false i j S := h1.mpr hU
      rw [ite_eq_right hU, ite_eq_left h2, tog_symmDiff, sgn_tog hU, ite_eq_right hA]; ring

/-! ### The list of bonds -/

/-- Weight of a bond. -/
noncomputable def wgt (J : V → V → ℝ) (i j : V) : ℝ := if i = j then 0 else |J i j|

/-- The admissible operators of the Hamiltonian. -/
noncomputable def bondList (A : Finset V) (J : V → V → ℝ) : List (Op V) :=
  (univ : Finset (V × V)).toList.map fun e =>
    wgt J e.1 e.2 • bond (decide (e.1 ∈ A ↔ e.2 ∈ A)) e.1 e.2

/-- The energy energyShift. -/
noncomputable def energyShift (A : Finset V) (J : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, wgt J i j * if (i ∈ A ↔ j ∈ A) then 3 / 4 else 1 / 4

lemma good_bondList (A : Finset V) (J : V → V → ℝ) : ∀ a ∈ bondList A J, Good A a := by
  intro a ha
  simp only [bondList, List.mem_map] at ha
  obtain ⟨⟨i, j⟩, -, rfl⟩ := ha
  by_cases hij : i = j
  · simp only [wgt, hij, ite_true, zero_smul]; exact good_zero A
  · refine (good_bond hij (by simp)).smul ?_
    simp [wgt, hij]

lemma bondList_sum (A : Finset V) (J : V → V → ℝ) : (bondList A J).sum
    = ∑ i, ∑ j, wgt J i j • bond (decide (i ∈ A ↔ j ∈ A)) i j := by
  unfold bondList
  rw [Finset.sum_map_toList, ← Finset.univ_product_univ, Finset.sum_product]

/-- **The Hamiltonian in the rotated frame.** -/
theorem theta_heisenberg {A : Finset V} {J : V → V → ℝ}
    (hAF : ∀ i j, ¬ (i ∈ A ↔ j ∈ A) → 0 ≤ J i j)
    (hF : ∀ i j, i ≠ j → (i ∈ A ↔ j ∈ A) → J i j ≤ 0) (ψ : Finset V → ℝ) :
    theta A (heisenberg J ψ) = energyShift A J • theta A ψ - (bondList A J).sum (theta A ψ) := by
  rw [bondList_sum, heisenberg, energyShift]
  simp only [LinearMap.sum_apply, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij, wgt]
  · simp only [hij, ite_false, LinearMap.smul_apply, map_smul, wgt, theta_spinDot A hij]
    by_cases hA : (i ∈ A ↔ j ∈ A)
    · rw [ite_eq_left hA, ite_eq_left hA, abs_of_nonpos (hF i j hij hA)]
      simp only [hA, decide_true]
      ext S; simp; ring
    · rw [ite_eq_right hA, ite_eq_right hA, abs_of_nonneg (hAF i j hA)]
      simp only [hA, decide_false]
      ext S; simp; ring

/-- A connected coupling graph makes the Hamiltonian irreducible in every sector. -/
theorem irr_bondList {A : Finset V} {J : V → V → ℝ}
    (hconn : (SimpleGraph.fromRel fun i j => J i j ≠ 0).Connected) (k : ℕ) :
    Irr A k (bondList A J) := by
  intro x hx _ hz S₀ hS₀ hxS₀
  have key : ∀ U' : Finset V, U'.card = k → U'.card = k ∧ x (U' ∆ A) = 0 := by
    intro U' hU'
    refine all_of_swaps hconn (P := fun U => U.card = k ∧ x (U ∆ A) = 0) ?_ (U := S₀ ∆ A)
      ⟨hS₀, by rw [symmDiff_symmDiff_cancel_right]; exact hxS₀⟩ (by rw [hU']; exact hS₀)
    rintro i j hij hJ U ⟨hU, hxU⟩
    refine ⟨by rw [Finset.card_map, hU], ?_⟩
    rw [map_swap_eq]
    by_cases h : (i ∈ U ↔ j ∈ U)
    · rw [ite_eq_left h]; exact hxU
    · rw [ite_eq_right h, tog_symmDiff]
      have h1 : Sector A k (U ∆ A) := by
        unfold Sector; rw [symmDiff_symmDiff_cancel_right]; exact hU
      have h2 := hz _ h1 hxU (wgt J i j • bond (decide (i ∈ A ↔ j ∈ A)) i j) (by
        simp only [bondList, List.mem_map, Finset.mem_toList]
        exact ⟨(i, j), mem_univ _, rfl⟩)
      have hw : wgt J i j ≠ 0 := by simp [wgt, hij, hJ]
      rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h2
      have h3 := (mul_eq_zero.mp h2).resolve_left hw
      have hm : Mix (decide (i ∈ A ↔ j ∈ A)) i j (U ∆ A) := by
        rw [mix_iff (A := A) (by simp), symmDiff_symmDiff_cancel_right]; exact h
      rw [bond_apply, ite_eq_left hm, hxU] at h3
      linarith
  ext S
  by_cases hS : Sector A k S
  · have := (key (S ∆ A) hS).2
    rwa [symmDiff_symmDiff_cancel_right] at this
  · exact hx S hS

end FirstTriplet
