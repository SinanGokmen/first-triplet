import FirstTriplet.Modes
import FirstTriplet.Walk

/-!
# The Hubbard model of a molecule

`hubbard t U = - ∑ x y σ, t x y c†_{xσ} c_{yσ} + ∑ x, U x (n_{x↑} - 1/2) (n_{x↓} - 1/2)`.

At half filling and with the same repulsion on every atom the last term differs from the usual
`U ∑ x, n_{x↑} n_{x↓}` by a constant.  We define the total spin and prove that it is conserved.
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

/-! ### Quadratic operators -/

section General

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The operator `c†ᵢ cⱼ`: an electron moves from `j` to `i`. -/
def mv (i j : ι) : Op ι := cre i ∘ₗ ann j

/-- The occupation number of the mode `i`. -/
def num (i : ι) : Op ι := mv i i

lemma mv_apply (i j : ι) (ψ : Finset ι → ℝ) : mv i j ψ = cre i (ann j ψ) := rfl

lemma num_apply (i : ι) (ψ : Finset ι → ℝ) (S : Finset ι) :
    num i ψ S = if i ∈ S then ψ S else 0 := by
  change cre i (ann i ψ) S = _
  rw [cre_apply]
  by_cases h : i ∈ S
  · rw [ite_eq_left h, ite_eq_left h, ann_apply, ite_eq_right (notMem_erase i S), jw_erase_self,
      insert_erase h, ← mul_assoc, jw_sq, one_mul]
  · rw [ite_eq_right h, ite_eq_right h]

lemma ann_cre (i j : ι) (ψ : Finset ι → ℝ) :
    ann i (cre j ψ) = (if i = j then ψ else 0) - cre j (ann i ψ) := by
  by_cases h : i = j
  · subst h; rw [ann_cre_self, ite_eq_left rfl]
  · rw [ann_cre_of_ne h, ite_eq_right h, zero_sub]

/-- The commutator `[c†ᵢ cⱼ, c†ₖ cₗ] = δⱼₖ c†ᵢ cₗ - δᵢₗ c†ₖ cⱼ`. -/
lemma mv_mv (i j k l : ι) (ψ : Finset ι → ℝ) :
    mv i j (mv k l ψ) = mv k l (mv i j ψ) + (if j = k then mv i l ψ else 0)
      - (if l = i then mv k j ψ else 0) := by
  simp only [mv_apply]
  rw [ann_cre j k, ann_cre l i, map_sub, map_sub, cre_cre i k, ann_ann j l, map_neg, map_neg,
    neg_neg]
  have h1 : cre i (if j = k then ann l ψ else 0) = if j = k then cre i (ann l ψ) else 0 := by
    split_ifs <;> simp
  have h2 : cre k (if l = i then ann j ψ else 0) = if l = i then cre k (ann j ψ) else 0 := by
    split_ifs <;> simp
  rw [h1, h2]; abel

lemma dot_mv (i j : ι) (φ ψ : Finset ι → ℝ) : φ ⬝ᵥ mv i j ψ = mv j i φ ⬝ᵥ ψ := by
  rw [mv_apply, mv_apply, dot_cre, dot_ann]

/-- If `A` commutes with a symmetric operator, so does its adjoint. -/
lemma comm_of_adj {H A B : Op ι} (hH : Sym H) (hAB : ∀ φ ψ, φ ⬝ᵥ A ψ = B φ ⬝ᵥ ψ)
    (h : ∀ ψ, H (A ψ) = A (H ψ)) (ψ : Finset ι → ℝ) : H (B ψ) = B (H ψ) := by
  refine dotProduct_eq _ _ fun φ => ?_
  calc H (B ψ) ⬝ᵥ φ = B ψ ⬝ᵥ H φ := (hH _ _).symm
    _ = ψ ⬝ᵥ A (H φ) := (hAB _ _).symm
    _ = ψ ⬝ᵥ H (A φ) := by rw [h]
    _ = H ψ ⬝ᵥ A φ := hH _ _
    _ = B (H ψ) ⬝ᵥ φ := hAB _ _

end General

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ### The Hamiltonian -/

/-- The kinetic term `∑ x y σ, t x y c†_{xσ} c_{yσ}`. -/
def hop (t : V → V → ℝ) : Op (Mode V) :=
  ∑ x, ∑ y, t x y • (mv (up x) (up y) + mv (dn x) (dn y))

/-- The term `(n_{x↑} - 1/2) (n_{x↓} - 1/2)`. -/
noncomputable def onsite (x : V) : Op (Mode V) :=
  (num (up x) - (1 / 2 : ℝ) • LinearMap.id) ∘ₗ (num (dn x) - (1 / 2 : ℝ) • LinearMap.id)

/-- **The Hubbard Hamiltonian** with hopping `t` and repulsion `U x` on the atom `x`. -/
noncomputable def hubbard (t : V → V → ℝ) (U : V → ℝ) : Op (Mode V) :=
  -hop t + ∑ x, U x • onsite x

/-- `1/2` if `x` is in the set and `-1/2` otherwise. -/
noncomputable def hlf (x : V) (α : Finset V) : ℝ := if x ∈ α then 1 / 2 else -(1 / 2)

lemma hlf_compl (x : V) (α : Finset V) : hlf x αᶜ = -hlf x α := by
  unfold hlf; by_cases h : x ∈ α <;> simp [h]

lemma onsite_apply (x : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    onsite x ψ (conf α β) = hlf x α * hlf x β * ψ (conf α β) := by
  have h : ∀ (i : Mode V) (φ : Finset (Mode V) → ℝ) (S : Finset (Mode V)),
      (num i - (1 / 2 : ℝ) • LinearMap.id : Op (Mode V)) φ S
        = (if i ∈ S then 1 / 2 else -(1 / 2)) * φ S := by
    intro i φ S
    rw [LinearMap.sub_apply, Pi.sub_apply, num_apply, LinearMap.smul_apply, Pi.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    split_ifs <;> ring
  change (num (up x) - (1 / 2 : ℝ) • LinearMap.id : Op (Mode V))
    ((num (dn x) - (1 / 2 : ℝ) • LinearMap.id : Op (Mode V)) ψ) (conf α β) = _
  rw [h, h, ← mul_assoc]
  simp only [up_mem_conf, dn_mem_conf]; rfl

lemma hop_apply (t : V → V → ℝ) (ψ : Finset (Mode V) → ℝ) :
    hop t ψ = ∑ x, ∑ y, t x y • (mv (up x) (up y) ψ + mv (dn x) (dn y) ψ) := by
  simp only [hop, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply]

lemma hubbard_apply (t : V → V → ℝ) (U : V → ℝ) (ψ : Finset (Mode V) → ℝ) :
    hubbard t U ψ = -hop t ψ + ∑ x, U x • onsite x ψ := by
  simp only [hubbard, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]

lemma hop_sym {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x) : Sym (hop t) := by
  intro φ ψ
  rw [hop_apply, hop_apply, dotProduct_sum, sum_dotProduct]
  have h1 : ∀ x, φ ⬝ᵥ ∑ y, t x y • (mv (up x) (up y) ψ + mv (dn x) (dn y) ψ)
      = ∑ y, t x y * (φ ⬝ᵥ mv (up x) (up y) ψ + φ ⬝ᵥ mv (dn x) (dn y) ψ) := by
    intro x; rw [dotProduct_sum]
    exact sum_congr rfl fun y _ => by rw [dotProduct_smul, dotProduct_add, smul_eq_mul]
  have h2 : ∀ x, (∑ y, t x y • (mv (up x) (up y) φ + mv (dn x) (dn y) φ)) ⬝ᵥ ψ
      = ∑ y, t x y * (mv (up x) (up y) φ ⬝ᵥ ψ + mv (dn x) (dn y) φ ⬝ᵥ ψ) := by
    intro x; rw [sum_dotProduct]
    exact sum_congr rfl fun y _ => by rw [smul_dotProduct, add_dotProduct, smul_eq_mul]
  simp only [h1, h2]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [ht x y, dot_mv, dot_mv]

lemma onsite_sym (x : V) : Sym (onsite x) := by
  intro φ ψ
  unfold dotProduct
  rw [sum_mode, sum_mode]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  rw [onsite_apply, onsite_apply]; ring

lemma hubbard_sym {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x) (U : V → ℝ) :
    Sym (hubbard t U) := by
  intro φ ψ
  rw [hubbard_apply, hubbard_apply, dotProduct_add, add_dotProduct, dotProduct_neg, neg_dotProduct,
    hop_sym ht, dotProduct_sum, sum_dotProduct]
  congr 1
  exact sum_congr rfl fun x _ => by rw [dotProduct_smul, smul_dotProduct, onsite_sym x]

/-! ### Total spin -/

/-- Total raising operator `S⁺ = ∑ x, c†_{x↑} c_{x↓}`. -/
def sPlus : Op (Mode V) := ∑ x, mv (up x) (dn x)

/-- Total lowering operator `S⁻ = ∑ x, c†_{x↓} c_{x↑}`. -/
def sMinus : Op (Mode V) := ∑ x, mv (dn x) (up x)

/-- `Sᶻ = ∑ x, (n_{x↑} - n_{x↓}) / 2`. -/
noncomputable def sZ : Op (Mode V) := (1 / 2 : ℝ) • ∑ x, (num (up x) - num (dn x))

/-- The square of the total spin, `S² = (S⁺ S⁻ + S⁻ S⁺) / 2 + Sᶻ Sᶻ`. -/
noncomputable def sSq : Op (Mode V) :=
  (1 / 2 : ℝ) • (sPlus ∘ₗ sMinus + sMinus ∘ₗ sPlus) + sZ ∘ₗ sZ

/-- The number of electrons. -/
def nEl : Op (Mode V) := ∑ i, num i

lemma sPlus_def (ψ : Finset (Mode V) → ℝ) : sPlus ψ = ∑ x, mv (up x) (dn x) ψ := by
  simp only [sPlus, LinearMap.sum_apply]

lemma sMinus_def (ψ : Finset (Mode V) → ℝ) : sMinus ψ = ∑ x, mv (dn x) (up x) ψ := by
  simp only [sMinus, LinearMap.sum_apply]

lemma sPlus_adj (φ ψ : Finset (Mode V) → ℝ) : φ ⬝ᵥ sPlus ψ = sMinus φ ⬝ᵥ ψ := by
  rw [sPlus_def, sMinus_def, dotProduct_sum, sum_dotProduct]
  exact sum_congr rfl fun x _ => dot_mv _ _ _ _

lemma nEl_apply (ψ : Finset (Mode V) → ℝ) (S : Finset (Mode V)) :
    nEl ψ S = (S.card : ℝ) * ψ S := by
  simp only [nEl, LinearMap.sum_apply, Finset.sum_apply, num_apply]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

lemma sZ_apply (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    sZ ψ (conf α β) = (((α.card : ℝ) - β.card) / 2) * ψ (conf α β) := by
  simp only [sZ, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, Pi.smul_apply,
    Finset.sum_apply, Pi.sub_apply, num_apply, up_mem_conf, dn_mem_conf, smul_eq_mul,
    sum_sub_distrib]
  rw [sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  ring

/-- `S⁺ S⁻ = S⁻ S⁺ + 2 Sᶻ`. -/
lemma sPlus_sMinus (ψ : Finset (Mode V) → ℝ) :
    sPlus (sMinus ψ) = sMinus (sPlus ψ) + (2 : ℝ) • sZ ψ := by
  have h1 : sPlus (sMinus ψ) = ∑ x : V, ∑ z : V, mv (up x) (dn x) (mv (dn z) (up z) ψ) := by
    rw [sPlus_def, sMinus_def]; exact sum_congr rfl fun x _ => map_sum _ _ _
  have h2 : sMinus (sPlus ψ) = ∑ x : V, ∑ z : V, mv (dn z) (up z) (mv (up x) (dn x) ψ) := by
    rw [sMinus_def, sPlus_def, sum_comm]; exact sum_congr rfl fun x _ => map_sum _ _ _
  have h3 : (2 : ℝ) • sZ ψ = ∑ x : V, (num (up x) ψ - num (dn x) ψ) := by
    simp only [sZ, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, smul_smul]
    norm_num
  rw [h1, h2, h3, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [mv_mv (up x) (dn x), dn_inj, up_inj, sum_sub_distrib, sum_add_distrib]
  rw [sum_ite_eq, sum_ite_eq', ite_eq_left (mem_univ x), ite_eq_left (mem_univ x), add_sub_assoc]
  rfl

lemma sSq_apply (ψ : Finset (Mode V) → ℝ) :
    sSq ψ = sMinus (sPlus ψ) + sZ (sZ ψ) + sZ ψ := by
  change (1 / 2 : ℝ) • (sPlus (sMinus ψ) + sMinus (sPlus ψ)) + sZ (sZ ψ) = _
  rw [sPlus_sMinus]; module

/-! ### Conservation of the spin -/

lemma hop_sPlus (t : V → V → ℝ) (ψ : Finset (Mode V) → ℝ) :
    hop t (sPlus ψ) = sPlus (hop t ψ) := by
  rw [hop_apply, hop_apply, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul]
  congr 1
  simp only [sPlus_def, map_sum, map_add]
  rw [← sum_add_distrib]
  simp only [mv_mv _ _ (up _) (dn _), up_inj, dn_inj, dn_ne_up, ite_false, add_zero, sub_zero,
    sum_add_distrib, sum_sub_distrib]
  rw [sum_ite_eq, sum_ite_eq', ite_eq_left (mem_univ x), ite_eq_left (mem_univ y)]
  abel

lemma mv_up_dn (x : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    mv (up x) (dn x) ψ (conf α β) = if x ∈ α ∧ x ∉ β then
      jw ℝ x α * ((-1) ^ (α.erase x).card * (jw ℝ x β * ψ (conf (α.erase x) (insert x β)))) else 0 := by
  rw [mv_apply, cre_apply, erase_up, ann_dn, ann_apply, jw_up]
  simp only [up_mem_conf]
  by_cases h1 : x ∈ α <;> by_cases h2 : x ∈ β <;> simp [h1, h2, row]

lemma mv_dn_up (x : V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    mv (dn x) (up x) ψ (conf α β) = if x ∉ α ∧ x ∈ β then
      (-1) ^ α.card * jw ℝ x β * (jw ℝ x α * ψ (conf (insert x α) (β.erase x))) else 0 := by
  rw [mv_apply, cre_apply, erase_dn, ann_up, ann_apply, jw_dn]
  simp only [dn_mem_conf]
  by_cases h1 : x ∈ α <;> by_cases h2 : x ∈ β <;> simp [h1, h2, col]

lemma onsite_sPlus (x : V) (ψ : Finset (Mode V) → ℝ) : onsite x (sPlus ψ) = sPlus (onsite x ψ) := by
  rw [sPlus_def, sPlus_def, map_sum]
  refine sum_congr rfl fun z _ => state_ext fun α β => ?_
  rw [onsite_apply, mv_up_dn, mv_up_dn]
  by_cases h : z ∈ α ∧ z ∉ β
  · rw [ite_eq_left h, ite_eq_left h, onsite_apply]
    have e : hlf x (α.erase z) * hlf x (insert z β) = hlf x α * hlf x β := by
      unfold hlf
      by_cases hx : x = z
      · subst hx; simp [h.1, h.2]
      · simp [hx]
    rw [e]; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The Hamiltonian commutes with `S⁺`. -/
theorem hubbard_sPlus (t : V → V → ℝ) (U : V → ℝ) (ψ : Finset (Mode V) → ℝ) :
    hubbard t U (sPlus ψ) = sPlus (hubbard t U ψ) := by
  rw [hubbard_apply, hubbard_apply, hop_sPlus, map_add, map_neg, map_sum]
  congr 1
  exact sum_congr rfl fun x _ => by rw [onsite_sPlus, map_smul]

/-- The Hamiltonian commutes with `S⁻`. -/
theorem hubbard_sMinus {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x) (U : V → ℝ)
    (ψ : Finset (Mode V) → ℝ) : hubbard t U (sMinus ψ) = sMinus (hubbard t U ψ) :=
  comm_of_adj (hubbard_sym ht U) sPlus_adj (hubbard_sPlus t U) ψ

/-! ### Sectors -/

/-- States with `p` electrons with spin up and `q` with spin down. -/
abbrev Sec (p q : ℕ) : Submodule ℝ (Finset (Mode V) → ℝ) :=
  supp fun S : Finset (Mode V) => (ups S).card = p ∧ (dns S).card = q

lemma mem_sec {p q : ℕ} {ψ : Finset (Mode V) → ℝ} : ψ ∈ (Sec p q : Submodule ℝ _) ↔
    ∀ α β : Finset V, ¬ (α.card = p ∧ β.card = q) → ψ (conf α β) = 0 := by
  rw [mem_supp]
  constructor
  · intro h α β hαβ
    exact h _ (by rwa [ups_conf, dns_conf])
  · intro h S hS
    rw [← conf_ups_dns S]; exact h _ _ hS

lemma sPlus_sec {p q : ℕ} {ψ : Finset (Mode V) → ℝ} (h : ψ ∈ (Sec p (q + 1) : Submodule ℝ _)) :
    sPlus ψ ∈ (Sec (p + 1) q : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  rw [mem_sec] at h ⊢
  intro α β hαβ
  rw [sPlus_def, Finset.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [mv_up_dn]
  by_cases hx : x ∈ α ∧ x ∉ β
  · rw [ite_eq_left hx, h, mul_zero, mul_zero, mul_zero]
    rw [card_erase_of_mem hx.1, card_insert_of_notMem hx.2]
    have := card_pos.mpr ⟨x, hx.1⟩
    omega
  · rw [ite_eq_right hx]

lemma sMinus_sec {p q : ℕ} {ψ : Finset (Mode V) → ℝ} (h : ψ ∈ (Sec (p + 1) q : Submodule ℝ _)) :
    sMinus ψ ∈ (Sec p (q + 1) : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  rw [mem_sec] at h ⊢
  intro α β hαβ
  rw [sMinus_def, Finset.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [mv_dn_up]
  by_cases hx : x ∉ α ∧ x ∈ β
  · rw [ite_eq_left hx, h, mul_zero, mul_zero]
    rw [card_erase_of_mem hx.2, card_insert_of_notMem hx.1]
    have := card_pos.mpr ⟨x, hx.2⟩
    omega
  · rw [ite_eq_right hx]

lemma sZ_sec {p q : ℕ} {ψ : Finset (Mode V) → ℝ} (h : ψ ∈ (Sec p q : Submodule ℝ _)) :
    sZ ψ = (((p : ℝ) - q) / 2) • ψ := by
  refine state_ext fun α β => ?_
  rw [sZ_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hαβ : α.card = p ∧ β.card = q
  · rw [hαβ.1, hαβ.2]
  · rw [mem_sec.mp h α β hαβ, mul_zero, mul_zero]

lemma sSq_sec {p q : ℕ} {ψ : Finset (Mode V) → ℝ} (h : ψ ∈ (Sec p q : Submodule ℝ _)) :
    sSq ψ = sMinus (sPlus ψ) + (((p : ℝ) - q) / 2 * (((p : ℝ) - q) / 2 + 1)) • ψ := by
  rw [sSq_apply, sZ_sec h, map_smul, sZ_sec h]; module

lemma nEl_sec {p q : ℕ} {ψ : Finset (Mode V) → ℝ} (h : ψ ∈ (Sec p q : Submodule ℝ _)) :
    nEl ψ = ((p : ℝ) + q) • ψ := by
  refine state_ext fun α β => ?_
  rw [nEl_apply, Pi.smul_apply, smul_eq_mul, card_conf]
  by_cases hαβ : α.card = p ∧ β.card = q
  · rw [hαβ.1, hαβ.2]; push_cast; ring
  · rw [mem_sec.mp h α β hαβ, mul_zero, mul_zero]

end FirstTriplet
