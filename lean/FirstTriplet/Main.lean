import FirstTriplet.Marshall
import FirstTriplet.Singlet

/-!
# The first excited state of an unfrustrated magnet is a triplet

Spins 1/2 sit on a finite set `V` of sites that is divided into two sublattices `A` and `Aᶜ` of
equal size.  The exchange `J i j` is antiferromagnetic (`≥ 0`) between the sublattices and
ferromagnetic (`≤ 0`) inside them, and the couplings connect all sites.

`first_excited_state_is_triplet`: the ground state is a singlet, and the lowest energy in its
orthogonal complement is attained by a triplet.  No singlet other than the ground state lies below
the lowest triplet.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Symmetries of the Hamiltonian -/

lemma spinDot_lin {i j : V} (hij : i ≠ j) (ψ : Finset V → ℝ) :
    spinDot i j ψ = (1 / 2 : ℝ) • perm (Equiv.swap i j) ψ - (1 / 4 : ℝ) • ψ := by
  ext U
  rw [spinDot_eq hij]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma heisenberg_apply (J : V → V → ℝ) (ψ : Finset V → ℝ) :
    heisenberg J ψ = ∑ i, ∑ j, if i = j then 0 else J i j • spinDot i j ψ := by
  simp only [heisenberg, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

/-- An operator that commutes with all permutations of the sites commutes with the Hamiltonian. -/
lemma heisenberg_comm (F : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ))
    (hF : ∀ σ ψ, F (perm σ ψ) = perm σ (F ψ)) (J : V → V → ℝ) (ψ : Finset V → ℝ) :
    F (heisenberg J ψ) = heisenberg J (F ψ) := by
  rw [heisenberg_apply, heisenberg_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, ite_false, map_smul, spinDot_lin h, map_sub, hF]

/-- Turning all spins over. -/
def flipL : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun := flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection to the states with `k` up spins. -/
def proj (k : ℕ) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun ψ U := if U.card = k then ψ U else 0
  map_add' ψ φ := by ext U; by_cases h : U.card = k <;> simp [h]
  map_smul' a ψ := by ext U; by_cases h : U.card = k <;> simp [h]

lemma proj_apply (k : ℕ) (ψ : Finset V → ℝ) (U : Finset V) :
    proj k ψ U = if U.card = k then ψ U else 0 := rfl

lemma proj_mem (k : ℕ) (ψ : Finset V → ℝ) :
    proj k ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ)) := by
  intro U hU
  rw [proj_apply, ite_eq_right hU]

lemma proj_of_mem {k : ℕ} {ψ : Finset V → ℝ} (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) :
    proj k ψ = ψ := by
  ext U
  rw [proj_apply]
  by_cases hU : U.card = k
  · rw [ite_eq_left hU]
  · rw [ite_eq_right hU, h U hU]

lemma flipL_perm (σ : Equiv.Perm V) (ψ : Finset V → ℝ) :
    flipL (perm σ ψ) = perm σ (flipL ψ) := by
  ext U
  change ψ (Uᶜ.map σ.toEmbedding) = ψ (U.map σ.toEmbedding)ᶜ
  congr 1
  ext x; simp [Finset.mem_map_equiv]

lemma proj_perm (k : ℕ) (σ : Equiv.Perm V) (ψ : Finset V → ℝ) :
    proj k (perm σ ψ) = perm σ (proj k ψ) := by
  ext U
  rw [proj_apply, perm_apply, perm_apply, proj_apply, Finset.card_map]

lemma heisenberg_num {J : V → V → ℝ} {k : ℕ} {ψ : Finset V → ℝ}
    (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) :
    heisenberg J ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ)) := by
  rw [← proj_of_mem h, ← heisenberg_comm _ (proj_perm k)]
  exact proj_mem k _

lemma flipL_num {k l : ℕ} (hkl : k + l = Fintype.card V) {ψ : Finset V → ℝ}
    (h : ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ))) :
    flipL ψ ∈ (Num l : Submodule ℝ (Finset V → ℝ)) := by
  intro U hU
  refine h Uᶜ fun (h1 : Uᶜ.card = k) => hU ?_
  change U.card = l
  rw [Finset.card_compl] at h1
  have := Finset.card_le_univ U
  omega

/-! ### Energies in the rotated frame -/

section Energies

variable {A : Finset V} {J : V → V → ℝ}

/-- Assumptions: antiferromagnetic between the sublattices, ferromagnetic inside, connected. -/
structure Unfrustrated (A : Finset V) (J : V → V → ℝ) : Prop where
  inter : ∀ i j, ¬ (i ∈ A ↔ j ∈ A) → 0 ≤ J i j
  intra : ∀ i j, i ≠ j → (i ∈ A ↔ j ∈ A) → J i j ≤ 0
  connected : (SimpleGraph.fromRel fun i j => J i j ≠ 0).Connected

lemma Unfrustrated.theta_eq (h : Unfrustrated A J) (ψ : Finset V → ℝ) :
    theta A (heisenberg J ψ) = energyShift A J • theta A ψ - (bondList A J).sum (theta A ψ) :=
  theta_heisenberg h.inter h.intra ψ

lemma Unfrustrated.eig_iff (h : Unfrustrated A J) {ψ : Finset V → ℝ} {E : ℝ} :
    heisenberg J ψ = E • ψ ↔ (bondList A J).sum (theta A ψ) = (energyShift A J - E) • theta A ψ := by
  rw [← (theta_injective A).eq_iff, h.theta_eq, map_smul, sub_smul]
  constructor
  · intro h1; rw [← h1]; abel
  · intro h1; rw [h1]; abel

lemma Unfrustrated.energy (h : Unfrustrated A J) (ψ : Finset V → ℝ) :
    ψ ⬝ᵥ heisenberg J ψ
      = energyShift A J * (ψ ⬝ᵥ ψ) - theta A ψ ⬝ᵥ (bondList A J).sum (theta A ψ) := by
  rw [← dot_theta A ψ (heisenberg J ψ), h.theta_eq, dotProduct_sub, dotProduct_smul, dot_theta,
    smul_eq_mul]

lemma Unfrustrated.sym (h : Unfrustrated A J) : Sym (heisenberg J) := by
  intro x y
  rw [← dot_theta A x, ← dot_theta A _ y, h.theta_eq, h.theta_eq, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, sum_sym (good_bondList A J)]

/-- The lowest state with `k` up spins: it is unique and obeys the Marshall sign rule. -/
theorem Unfrustrated.lowest (h : Unfrustrated A J) {k : ℕ} (hk : ∃ U : Finset V, U.card = k) :
    ∃ P ∈ (Num k : Submodule ℝ (Finset V → ℝ)), (∀ U : Finset V, U.card = k → 0 < sgn A U * P U) ∧
      ∃ E : ℝ, heisenberg J P = E • P ∧
        (∀ ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ)), E * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ heisenberg J ψ) ∧
        ∀ ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ)), heisenberg J ψ = E • ψ →
          ∃ c : ℝ, ψ = c • P := by
  obtain ⟨U₀, hU₀⟩ := hk
  obtain ⟨G, hG, hpos, l, hl, htop, huniq⟩ := pf_sum (good_bondList A J) (k := k)
    ⟨U₀ ∆ A, by unfold Sector; rw [symmDiff_symmDiff_cancel_right]; exact hU₀⟩
    (irr_bondList h.connected k)
  refine ⟨thetaInv A G, thetaInv_mem hG, ?_, energyShift A J - l, ?_, ?_, ?_⟩
  · intro U hU
    rw [thetaInv_apply, ← mul_assoc, sgn_mul_self, one_mul]
    refine hpos _ ?_
    unfold Sector; rw [symmDiff_symmDiff_cancel_right]; exact hU
  · rw [h.eig_iff, theta_thetaInv, hl]; congr 1; ring
  · intro ψ hψ
    have := htop _ (theta_mem (A := A) hψ)
    rw [dot_theta] at this
    rw [h.energy]; linarith
  · intro ψ hψ hE
    rw [h.eig_iff, sub_sub_cancel] at hE
    obtain ⟨c, hc⟩ := huniq _ (theta_mem (A := A) hψ) hE
    exact ⟨c, by rw [← map_smul, ← hc, thetaInv_theta]⟩

/-- The lowest state with `k ≥ |A|, |Aᶜ|` up spins is annihilated by `S⁺`. -/
lemma Unfrustrated.raise_lowest {k : ℕ} (hA : A.card ≤ k) (hA' : Aᶜ.card ≤ k)
    (hk : ∃ U : Finset V, U.card = k) {P : Finset V → ℝ}
    (hP : P ∈ (Num k : Submodule ℝ (Finset V → ℝ)))
    (hpos : ∀ U : Finset V, U.card = k → 0 < sgn A U * P U) {E : ℝ} (hE : heisenberg J P = E • P)
    (huniq : ∀ ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ)), heisenberg J ψ = E • ψ →
      ∃ c : ℝ, ψ = c • P) : raise P = 0 := by
  obtain ⟨s, hs⟩ := huniq (lower (raise P)) (lower_num (raise_num hP)) (by
    rw [← heisenberg_comm lower lower_perm, ← heisenberg_comm raise raise_perm, hE, map_smul,
      map_smul])
  have h1 : lower (raise P) ⬝ᵥ refState A k = 0 := by
    rw [← raise_adj, raise_refState hA hA', dotProduct_zero]
  have h2 : 0 < P ⬝ᵥ refState A k := by
    obtain ⟨U₀, hU₀⟩ := hk
    have e : ∀ U : Finset V, U.card = k → P U * refState A k U
        = (sgn A U * P U) * (((U ∩ A).card.factorial : ℝ) * ((U \ A).card.factorial : ℝ)) := by
      intro U hU
      simp only [refState, hU, ite_true, sgn_eq_pow]; ring
    have pos : ∀ U : Finset V, U.card = k → 0 < P U * refState A k U := by
      intro U hU
      rw [e U hU]
      have := hpos U hU
      have f1 : (0 : ℝ) < ((U ∩ A).card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have f2 : (0 : ℝ) < ((U \ A).card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      positivity
    refine Finset.sum_pos' (fun U _ => ?_) ⟨U₀, mem_univ _, pos U₀ hU₀⟩
    by_cases hU : U.card = k
    · exact (pos U hU).le
    · simp [hP U hU]
  rw [hs, smul_dotProduct, smul_eq_mul] at h1
  have h3 : s = 0 := (mul_eq_zero.mp h1).resolve_right h2.ne'
  have h4 : raise P ⬝ᵥ raise P = 0 := by
    rw [raise_adj, hs, h3, zero_smul, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp h4

end Energies

/-! ### Symmetries of the lowest states -/

lemma perm_perm (σ τ : Equiv.Perm V) (ψ : Finset V → ℝ) :
    perm σ (perm τ ψ) = perm (τ * σ) ψ := by
  ext U
  rw [perm_apply, perm_apply, perm_apply, Finset.map_map]; rfl

lemma dot_perm (σ : Equiv.Perm V) (φ ψ : Finset V → ℝ) : perm σ φ ⬝ᵥ perm σ ψ = φ ⬝ᵥ ψ := by
  unfold dotProduct
  exact Equiv.sum_comp (Equiv.finsetCongr σ) fun U => φ U * ψ U

lemma perm_spinDot (σ : Equiv.Perm V) {i j : V} (hij : i ≠ j) (ψ : Finset V → ℝ) :
    perm σ (spinDot (σ i) (σ j) ψ) = spinDot i j (perm σ ψ) := by
  rw [spinDot_lin (σ.injective.ne hij), spinDot_lin hij, map_sub, map_smul, map_smul, perm_perm,
    perm_perm]
  have h : Equiv.swap (σ i) (σ j) * σ = σ * Equiv.swap i j := by
    rw [Equiv.swap_apply_apply]; group
  rw [h]

/-- A symmetry of the couplings commutes with the Hamiltonian. -/
lemma heisenberg_perm {J : V → V → ℝ} {σ : Equiv.Perm V} (hJ : ∀ i j, J (σ i) (σ j) = J i j)
    (ψ : Finset V → ℝ) : heisenberg J (perm σ ψ) = perm σ (heisenberg J ψ) := by
  rw [heisenberg_apply, heisenberg_apply, map_sum]
  rw [← Equiv.sum_comp σ fun i => perm σ (∑ j, if i = j then 0 else J i j • spinDot i j ψ)]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum, ← Equiv.sum_comp σ fun j => perm σ (if σ i = j then 0 else J (σ i) j • spinDot (σ i) j ψ)]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (σ.injective.ne h), map_smul, perm_spinDot σ h, hJ]

lemma sgn_map {A : Finset V} {σ : Equiv.Perm V} (hA : ∀ i, σ i ∈ A ↔ i ∈ A) (U : Finset V) :
    sgn A (U.map σ.toEmbedding) = sgn A U := by
  have h : U.map σ.toEmbedding \ A = (U \ A).map σ.toEmbedding := by
    ext x
    simp only [mem_sdiff, Finset.mem_map_equiv]
    rw [← hA (σ.symm x), Equiv.apply_symm_apply]
  rw [sgn_eq_pow, sgn_eq_pow, h, card_map]

/-- A lowest state that obeys the Marshall sign rule is invariant under the symmetries. -/
lemma perm_lowest {A : Finset V} {J : V → V → ℝ} {k : ℕ} {P : Finset V → ℝ}
    (hk : ∃ U : Finset V, U.card = k) (hP : P ∈ (Num k : Submodule ℝ (Finset V → ℝ)))
    (hpos : ∀ U : Finset V, U.card = k → 0 < sgn A U * P U) {E : ℝ} (hE : heisenberg J P = E • P)
    (huniq : ∀ ψ ∈ (Num k : Submodule ℝ (Finset V → ℝ)), heisenberg J ψ = E • ψ →
      ∃ c : ℝ, ψ = c • P) {σ : Equiv.Perm V} (hA : ∀ i, σ i ∈ A ↔ i ∈ A)
    (hJ : ∀ i j, J (σ i) (σ j) = J i j) : perm σ P = P := by
  obtain ⟨U, hU⟩ := hk
  have h1 : perm σ P ∈ (Num k : Submodule ℝ (Finset V → ℝ)) := by
    intro W hW
    exact hP _ fun h : (W.map σ.toEmbedding).card = k => hW (by rwa [card_map] at h)
  obtain ⟨c, hc⟩ := huniq _ h1 (by rw [heisenberg_perm hJ, hE, map_smul])
  have h2 : 0 < c := by
    have h3 := hpos (U.map σ.toEmbedding) (by rw [card_map, hU])
    have h4 := hpos U hU
    have h5 := congrFun hc U
    rw [perm_apply, Pi.smul_apply, smul_eq_mul] at h5
    rw [sgn_map hA, h5] at h3
    have h6 : 0 < c * (sgn A U * P U) := by linarith [h3]
    exact pos_of_mul_pos_left h6 h4.le
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := hpos U hU
    simp at this
  have h3 := dot_perm σ P P
  rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h3
  have h4 : c * c = 1 := by
    have h5 := dot_self_pos hP0
    exact mul_right_cancel₀ h5.ne' (by rw [h3, one_mul])
  have h5 : c = 1 := by nlinarith
  rw [hc, h5, one_smul]

/-! ### The theorem -/

/-- A singlet is even in the rotated frame. -/
lemma theta_singlet {A : Finset V} {n : ℕ} (hn : 0 < n) (hA : A.card = n)
    (hN : Fintype.card V = 2 * n) {ψ : Finset V → ℝ}
    (hψ : ψ ∈ (Num n : Submodule ℝ (Finset V → ℝ))) (h : raise ψ = 0) :
    flip (theta A ψ) = theta A ψ := by
  ext S
  change theta A ψ Sᶜ = theta A ψ S
  rw [theta_apply, theta_apply]
  have e : Sᶜ ∆ A = (S ∆ A)ᶜ := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto
  rw [e, singlet_flip hn hN hψ h, sgn_eq_pow, sgn_eq_pow]
  set U := S ∆ A
  have h1 : (Uᶜ \ A).card + (U \ A).card = n := by
    have h2 : Aᶜ.card = n := by rw [Finset.card_compl, hN, hA]; omega
    rw [← h2, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]; tauto
    · exact Finset.disjoint_left.mpr fun x hx hx' => by simp at hx hx'; exact hx.1 hx'.1
  have h3 : ((-1 : ℝ)) ^ (Uᶜ \ A).card * (-1) ^ n = (-1) ^ (U \ A).card := by
    rw [← h1, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [← mul_assoc, h3]

/-- **The lowest levels of a balanced unfrustrated magnet.**  The ground state `G` is a singlet, the
lowest energy in its orthogonal complement is attained by a triplet `T`, and both states are
invariant under all permutations of the sites that respect the sublattices and the couplings. -/
theorem magnet_lowest_levels [Nonempty V] {A : Finset V} {J : V → V → ℝ}
    (hbal : 2 * A.card = Fintype.card V) (h : Unfrustrated A J) :
    ∃ (G T : Finset V → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧
      heisenberg J G = E₀ • G ∧ spinSq G = 0 ∧
      heisenberg J T = E₁ • T ∧ spinSq T = (2 : ℝ) • T ∧
      E₀ < E₁ ∧ (∀ ψ, G ⬝ᵥ ψ = 0 → E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ heisenberg J ψ) ∧
      ∀ σ : Equiv.Perm V, (∀ i, σ i ∈ A ↔ i ∈ A) → (∀ i j, J (σ i) (σ j) = J i j) →
        perm σ G = G ∧ perm σ T = T := by
  classical
  set n := A.card with hn
  have hN : Fintype.card V = 2 * n := hbal.symm
  have hn0 : 0 < n := by have := Fintype.card_pos (α := V); omega
  have hAc : Aᶜ.card = n := by rw [Finset.card_compl, hN]; omega
  -- the lowest states with `n` and `n + 1` up spins
  have k0 : ∃ U : Finset V, U.card = n := ⟨A, rfl⟩
  have k1 : ∃ U : Finset V, U.card = n + 1 := by
    obtain ⟨j, hj⟩ : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨insert j A, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)]⟩
  obtain ⟨G, hG, hGpos, E₀, hGE, hGmin, hGuniq⟩ := h.lowest k0
  obtain ⟨T, hT, hTpos, E₁, hTE, hTmin, hTuniq⟩ := h.lowest k1
  have hG0 : G ≠ 0 := by
    rintro rfl
    have := hGpos A rfl
    simp at this
  have hT0 : T ≠ 0 := by
    rintro rfl
    obtain ⟨U, hU⟩ := k1
    have := hTpos U hU
    simp at this
  have hGraise : raise G = 0 :=
    Unfrustrated.raise_lowest le_rfl hAc.le k0 hG hGpos hGE hGuniq
  have hTraise : raise T = 0 :=
    Unfrustrated.raise_lowest (by omega) (by omega) k1 hT hTpos hTE hTuniq
  have hGS : spinSq G = 0 := by
    rw [spinSq_of_num hG, hGraise, map_zero, hN]
    have : ((n : ℝ) - ((2 * n : ℕ) : ℝ) / 2) * ((n : ℝ) - ((2 * n : ℕ) : ℝ) / 2 + 1) = 0 := by
      push_cast; ring
    rw [this, zero_smul, add_zero]
  have hTS : spinSq T = (2 : ℝ) • T := by
    rw [spinSq_of_num hT, hTraise, map_zero, hN, zero_add]
    congr 1
    push_cast; ring
  -- the triplet component with `n` up spins
  have hTlower : raise (lower T) = (2 : ℝ) • T := by
    rw [raise_lower_of_num hT, hTraise, map_zero, hN, zero_add]
    congr 1
    push_cast; ring
  have hx : lower T ∈ (Num n : Submodule ℝ (Finset V → ℝ)) := lower_num hT
  have hxE : heisenberg J (lower T) = E₁ • lower T := by
    rw [← heisenberg_comm lower lower_perm, hTE, map_smul]
  have hx0 : lower T ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hTlower
    exact hT0 ((smul_eq_zero.mp hTlower.symm).resolve_left two_ne_zero)
  have hE : E₀ < E₁ := by
    have h1 := hGmin _ hx
    rw [hxE, dotProduct_smul, smul_eq_mul] at h1
    refine lt_of_le_of_ne (le_of_mul_le_mul_right h1 (dot_self_pos hx0)) ?_
    rintro rfl
    obtain ⟨c, hc⟩ := hGuniq _ hx hxE
    rw [hc, map_smul, hGraise, smul_zero] at hTlower
    exact hT0 ((smul_eq_zero.mp hTlower.symm).resolve_left two_ne_zero)
  refine ⟨G, T, E₀, E₁, hG0, hT0, hGE, hGS, hTE, hTS, hE, ?_, fun σ hσA hσJ =>
    ⟨perm_lowest k0 hG hGpos hGE hGuniq hσA hσJ, perm_lowest k1 hT hTpos hTE hTuniq hσA hσJ⟩⟩
  -- energies of the states with `k > n` up spins
  have ladder : ∀ d : ℕ, ∀ x ∈ (Num (n + 1 + d) : Submodule ℝ (Finset V → ℝ)), x ≠ 0 →
      ∀ E : ℝ, heisenberg J x = E • x → E₁ ≤ E := by
    intro d
    induction d with
    | zero =>
      intro x hx hx0 E hE
      have h1 := hTmin x hx
      rw [hE, dotProduct_smul, smul_eq_mul] at h1
      exact le_of_mul_le_mul_right h1 (dot_self_pos hx0)
    | succ d ih =>
      intro x hx hx0 E hE
      refine ih (lower x) (lower_num hx) ?_ E (by
        rw [← heisenberg_comm lower lower_perm, hE, map_smul])
      intro h0
      have h1 := raise_lower_of_num hx
      rw [h0, map_zero, hN] at h1
      have h2 := congrArg (fun y => y ⬝ᵥ x) h1
      simp only [zero_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h2
      rw [← raise_adj] at h2
      have h3 := dot_self_nonneg (raise x)
      have h4 := dot_self_pos hx0
      push_cast at h2
      have h5 : 0 < (2 * ((n : ℝ) + 1 + (d + 1) - 2 * n / 2)) * (x ⬝ᵥ x) := by
        refine mul_pos ?_ h4
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
      linarith
  -- odd states with `n` up spins
  have hodd : ∀ φ ∈ supp (Sector A n), flip φ = -φ →
      φ ⬝ᵥ (bondList A J).sum φ ≤ (energyShift A J - E₁) * (φ ⬝ᵥ φ) := by
    intro φ hφ hφo
    by_cases hφ0 : φ = 0
    · simp [hφ0]
    let W : Submodule ℝ (Finset V → ℝ) :=
      { carrier := {x | x ∈ supp (Sector A n) ∧ flip x = -x}
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          exact ⟨(supp _).add_mem ha hb, by rw [flip_add, ha', hb']; abel⟩
        zero_mem' := ⟨(supp _).zero_mem, by ext S; simp [flip]⟩
        smul_mem' := by
          rintro c x ⟨hx, hx'⟩
          exact ⟨(supp _).smul_mem c hx, by rw [flip_smul, hx', smul_neg]⟩ }
    obtain ⟨φ₀, ⟨hφ₀, hφ₀o⟩, hφ₀0, t₀, ht₀, htop⟩ :=
      exists_top_on (bondList A J).sum (sum_sym (good_bondList A J)) W (by
        rintro x ⟨hx, hx'⟩
        exact ⟨sum_sec (good_bondList A J) n hx, by
          rw [← sum_flip (good_bondList A J), hx', map_neg]⟩) ⟨φ, ⟨hφ, hφo⟩, hφ0⟩
    have h1 := htop φ ⟨hφ, hφo⟩
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg φ))
    -- `S⁺` maps the odd state to a nonzero state with `n + 1` up spins
    set y := thetaInv A φ₀ with hy
    have hyn : y ∈ (Num n : Submodule ℝ (Finset V → ℝ)) := thetaInv_mem hφ₀
    have hyθ : theta A y = φ₀ := theta_thetaInv A φ₀
    have hyE : heisenberg J y = (energyShift A J - t₀) • y := by
      rw [h.eig_iff, hyθ, ht₀]; congr 1; ring
    have hr0 : raise y ≠ 0 := by
      intro h0
      have h2 := theta_singlet hn0 rfl hN hyn h0
      rw [hyθ, hφ₀o] at h2
      apply hφ₀0
      ext S
      have := congrFun h2 S
      simp only [Pi.neg_apply] at this
      change φ₀ S = 0
      linarith
    have h3 := ladder 0 (raise y) (raise_num hyn) hr0 (energyShift A J - t₀) (by
      rw [← heisenberg_comm raise raise_perm, hyE, map_smul])
    linarith
  -- the lowest state orthogonal to `G`
  intro ψ hψ
  by_cases hψ0 : ψ = 0
  · simp [hψ0]
  let W : Submodule ℝ (Finset V → ℝ) :=
    { carrier := {x | G ⬝ᵥ x = 0}
      add_mem' := by
        intro a b (ha : G ⬝ᵥ a = 0) (hb : G ⬝ᵥ b = 0)
        change G ⬝ᵥ (a + b) = 0
        rw [dotProduct_add, ha, hb, add_zero]
      zero_mem' := dotProduct_zero _
      smul_mem' := by
        intro c x (hx : G ⬝ᵥ x = 0)
        change G ⬝ᵥ (c • x) = 0
        rw [dotProduct_smul, hx, smul_zero] }
  obtain ⟨x, hxW, hx0', μ, hxμ, htop⟩ := exists_top_on (-heisenberg J) (by
      intro a b
      rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, h.sym]) W (by
      intro y (hy : G ⬝ᵥ y = 0)
      change G ⬝ᵥ (-heisenberg J) y = 0
      rw [LinearMap.neg_apply, dotProduct_neg, h.sym, hGE, smul_dotProduct, hy, smul_zero,
        neg_zero]) ⟨ψ, hψ, hψ0⟩
  have hxE' : heisenberg J x = (-μ) • x := by
    rw [LinearMap.neg_apply] at hxμ
    rw [neg_smul, ← hxμ, neg_neg]
  have hmin : -μ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ heisenberg J ψ := by
    have := htop ψ hψ
    rw [LinearMap.neg_apply, dotProduct_neg] at this
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg ψ)) hmin
  -- a component with a definite number of up spins
  obtain ⟨U₀, hU₀⟩ : ∃ U, x U ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0' (funext hcon)
  set k := U₀.card with hk
  set y := proj k x with hy
  have hyk : y ∈ (Num k : Submodule ℝ (Finset V → ℝ)) := proj_mem k x
  have hy0 : y ≠ 0 := by
    intro h0
    have := congrFun h0 U₀
    rw [hy, proj_apply, ite_eq_left hk.symm] at this
    exact hU₀ this
  have hyE : heisenberg J y = (-μ) • y := by
    rw [hy, ← heisenberg_comm _ (proj_perm k), hxE', map_smul]
  rcases lt_trichotomy k n with hkn | hkn | hkn
  · -- fewer up spins: turn all spins over
    obtain ⟨d, hd⟩ : ∃ d, k + (n + 1 + d) = Fintype.card V := ⟨2 * n - k - n - 1, by omega⟩
    refine ladder d (flipL y) (flipL_num hd hyk) ?_ _ (by
      rw [← heisenberg_comm _ flipL_perm, hyE, map_smul])
    intro h0
    apply hy0
    have : flipL (flipL y) = y := flip_flip y
    rw [← this, h0, map_zero]
  · -- the balanced sector: core theorem
    have hyn : y ∈ (Num n : Submodule ℝ (Finset V → ℝ)) := hkn ▸ hyk
    have hGy : G ⬝ᵥ y = 0 := by
      have h1 : G ⬝ᵥ y = G ⬝ᵥ x := by
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hU : U.card = n
        · rw [hy, proj_apply, ite_eq_left (hU.trans hkn.symm)]
        · rw [hG U hU, zero_mul, zero_mul]
      rw [h1]; exact hxW
    have hcore := generator_core (A := A) hbal (good_bondList A J) (irr_bondList h.connected n)
      (G := theta A G) (theta_mem hG) (fun S hS => hGpos _ hS) (l := energyShift A J - E₀)
      (h.eig_iff.mp hGE) (fun z hz => by
        have h1 := hGmin _ (thetaInv_mem hz)
        rw [h.energy, theta_thetaInv, ← dot_theta A, theta_thetaInv] at h1
        linarith) hodd (u := theta A y) (theta_mem hyn) (by rw [dot_theta]; exact hGy)
    rw [h.eig_iff.mp hyE, dotProduct_smul, smul_eq_mul, dot_theta] at hcore
    have := le_of_mul_le_mul_right hcore (dot_self_pos hy0)
    linarith
  · -- more up spins
    obtain ⟨d, hd⟩ : ∃ d, k = n + 1 + d := ⟨k - n - 1, by omega⟩
    exact ladder d y (hd ▸ hyk) hy0 _ hyE

/-- **The first excited state of a balanced unfrustrated magnet is a triplet.** -/
theorem first_excited_state_is_triplet [Nonempty V] {A : Finset V} {J : V → V → ℝ}
    (hbal : 2 * A.card = Fintype.card V) (h : Unfrustrated A J) :
    ∃ (G T : Finset V → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧
      heisenberg J G = E₀ • G ∧ spinSq G = 0 ∧
      heisenberg J T = E₁ • T ∧ spinSq T = (2 : ℝ) • T ∧
      E₀ < E₁ ∧ ∀ ψ, G ⬝ᵥ ψ = 0 → E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ heisenberg J ψ := by
  obtain ⟨G, T, E₀, E₁, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := magnet_lowest_levels hbal h
  exact ⟨G, T, E₀, E₁, h1, h2, h3, h4, h5, h6, h7, h8⟩

end FirstTriplet
