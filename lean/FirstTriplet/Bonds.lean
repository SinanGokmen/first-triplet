import FirstTriplet.Core

/-!
# Bond operators

After the sublattice rotation every bond of an unfrustrated magnet acts on configurations
`S : Finset V` as one of two projectors:

* `bond false i j` (opposite sublattices): on the configurations in which `i` and `j` are both
  empty or both occupied it averages the two, and it kills the rest;
* `bond true i j` (same sublattice): it averages `S` and the configuration with `i, j` swapped.

Both are symmetric, positive, commute with `flip` and preserve the Lee–Yang property.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Toggle the occupation of `i` and `j`. -/
def tog (i j : V) (S : Finset V) : Finset V := S ∆ {i, j}

lemma mem_tog {i j x : V} {S : Finset V} : x ∈ tog i j S ↔ (x ∈ S ↔ ¬ (x = i ∨ x = j)) := by
  simp only [tog, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma tog_tog (i j : V) (S : Finset V) : tog i j (tog i j S) = S := by
  simp [tog]

lemma tog_involutive (i j : V) : Involutive (tog i j) := fun S => tog_tog i j S

lemma tog_compl (i j : V) (S : Finset V) : tog i j Sᶜ = (tog i j S)ᶜ := by
  ext x; simp only [mem_tog, Finset.mem_compl]; tauto

/-- Configurations that are mixed by a bond. -/
def Mix (same : Bool) (i j : V) (S : Finset V) : Prop :=
  if same then ¬ (i ∈ S ↔ j ∈ S) else (i ∈ S ↔ j ∈ S)

instance (same : Bool) (i j : V) (S : Finset V) : Decidable (Mix same i j S) := by
  unfold Mix; infer_instance

lemma mix_tog {same : Bool} {i j : V} {S : Finset V} : Mix same i j (tog i j S) ↔ Mix same i j S := by
  unfold Mix
  cases same <;> simp only [mem_tog, true_or, or_true, not_true_eq_false, iff_false, ite_true,
    Bool.false_eq_true, ite_false] <;> tauto

lemma mix_compl {same : Bool} {i j : V} {S : Finset V} : Mix same i j Sᶜ ↔ Mix same i j S := by
  unfold Mix
  cases same <;> simp only [Finset.mem_compl, ite_true, Bool.false_eq_true, ite_false] <;> tauto

/-- The bond projector. -/
noncomputable def bond (same : Bool) (i j : V) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun ψ S := if Mix same i j S then (ψ S + ψ (tog i j S)) / 2 else if same then ψ S else 0
  map_add' ψ φ := by
    ext S; by_cases h : Mix same i j S <;> cases same <;> simp [h]; ring; ring
  map_smul' a ψ := by
    ext S; by_cases h : Mix same i j S <;> cases same <;> simp [h]; ring; ring

lemma bond_apply (same : Bool) (i j : V) (ψ : Finset V → ℝ) (S : Finset V) :
    bond same i j ψ S =
      if Mix same i j S then (ψ S + ψ (tog i j S)) / 2 else if same then ψ S else 0 := rfl

lemma bond_idem (same : Bool) (i j : V) (ψ : Finset V → ℝ) :
    bond same i j (bond same i j ψ) = bond same i j ψ := by
  ext S
  by_cases h : Mix same i j S
  · have h' : Mix same i j (tog i j S) := mix_tog.mpr h
    simp only [bond_apply, h, h', ite_true, tog_tog]; ring
  · cases same <;> simp [bond_apply, h]

lemma bond_sym (same : Bool) (i j : V) : Sym (bond same i j) := by
  intro x y
  have e : ∀ a b : Finset V → ℝ, a ⬝ᵥ bond same i j b
      = (∑ S, if Mix same i j S then a S * b S / 2 else if same then a S * b S else 0)
        + ∑ S, if Mix same i j S then a S * b (tog i j S) / 2 else 0 := by
    intro a b
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : Mix same i j S <;> cases same <;> simp [bond_apply, h]; ring; ring
  rw [e, dotProduct_comm, e]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : Mix same i j S <;> cases same <;> simp [h, mul_comm]
  · refine Fintype.sum_equiv (tog_involutive i j).toPerm _ _ fun S => ?_
    change _ = if Mix same i j (tog i j S) then y (tog i j S) * x (tog i j (tog i j S)) / 2 else 0
    rw [tog_tog]
    by_cases h : Mix same i j S
    · have h' : Mix same i j (tog i j S) := mix_tog.mpr h
      simp [h, h', mul_comm]
    · have h' : ¬ Mix same i j (tog i j S) := fun h' => h (mix_tog.mp h')
      simp [h, h']

lemma bond_psd (same : Bool) (i j : V) (x : Finset V → ℝ) : 0 ≤ x ⬝ᵥ bond same i j x := by
  rw [← bond_idem, bond_sym]; exact dot_self_nonneg _

lemma bond_pos (same : Bool) (i j : V) (x : Finset V → ℝ) (hx : ∀ S, 0 ≤ x S) (S : Finset V) :
    0 ≤ bond same i j x S := by
  rw [bond_apply]
  have h1 := hx S
  have h2 := hx (tog i j S)
  split_ifs <;> positivity

lemma bond_flip (same : Bool) (i j : V) (ψ : Finset V → ℝ) :
    bond same i j (flip ψ) = flip (bond same i j ψ) := by
  ext S
  simp only [flip, bond_apply, mix_compl, tog_compl]

/-! ### Lee–Yang property -/

lemma poly_split2 (ψ : Finset V → ℝ) (z : V → ℂ) (i j : V) :
    poly ψ z = poly (loF i (loF j ψ)) z + poly (hiF i (loF j ψ)) z * z i
      + poly (loF i (hiF j ψ)) z * z j + poly (hiF i (hiF j ψ)) z * (z i * z j) := by
  rw [poly_split ψ z j, poly_split (loF j ψ) z i, poly_split (hiF j ψ) z i]; ring

/-- The four coefficients of the polynomial with respect to the sites `i` and `j`. -/
lemma LY.bidisc {ψ₁ ψ₂ : Finset V → ℝ} (h : LY ψ₁ ψ₂) (i j : V) {z : V → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      cpoly (loF i (loF j ψ₁)) (loF i (loF j ψ₂)) z
        + cpoly (hiF i (loF j ψ₁)) (hiF i (loF j ψ₂)) z * x
        + cpoly (loF i (hiF j ψ₁)) (loF i (hiF j ψ₂)) z * y
        + cpoly (hiF i (hiF j ψ₁)) (hiF i (hiF j ψ₂)) z * (x * y) ≠ 0 := by
  intro x y hx hy
  have h1 := h (update (update z i x) j y) (fun k => by
    by_cases hk : k = j
    · subst hk; simpa using hy
    · by_cases hk' : k = i
      · subst hk'; simpa [hk] using hx
      · simpa [hk, hk'] using hz k)
  rw [cpoly_update, cpoly_update, cpoly_update] at h1
  intro h0; apply h1; rw [← h0]; ring

lemma tog_of_notMem {i j : V} {S : Finset V} (hi : i ∉ S) (hj : j ∉ S) :
    tog i j S = insert j (insert i S) := by
  ext x; simp only [mem_tog, Finset.mem_insert]
  by_cases h1 : x = i
  · subst h1; simp [hi]
  · by_cases h2 : x = j
    · subst h2; simp [hj]
    · simp [h1, h2]

lemma tog_insert_insert {i j : V} {S : Finset V} (hi : i ∉ S) (hj : j ∉ S) :
    tog i j (insert j (insert i S)) = S := by
  rw [← tog_of_notMem hi hj, tog_tog]

lemma tog_insert_left {i j : V} (hij : i ≠ j) {S : Finset V} (hi : i ∉ S) (hj : j ∉ S) :
    tog i j (insert i S) = insert j S := by
  ext x; simp only [mem_tog, Finset.mem_insert]
  by_cases h1 : x = i
  · subst h1; simp [hi, hij]
  · by_cases h2 : x = j
    · subst h2; simp [hj, h1]
    · simp [h1, h2]

lemma tog_insert_right {i j : V} (hij : i ≠ j) {S : Finset V} (hi : i ∉ S) (hj : j ∉ S) :
    tog i j (insert j S) = insert i S := by
  rw [← tog_insert_left hij hi hj, tog_tog]

lemma poly_bond_false {i j : V} (hij : i ≠ j) (ψ : Finset V → ℝ) (z : V → ℂ) :
    poly (bond false i j ψ) z =
      (poly (loF i (loF j ψ)) z + poly (hiF i (hiF j ψ)) z) / 2 * (1 + z i * z j) := by
  rw [poly_split2 _ z i j]
  have e1 : loF i (loF j (bond false i j ψ))
      = (1 / 2 : ℝ) • (loF i (loF j ψ) + hiF i (hiF j ψ)) := by
    ext S
    by_cases hi : i ∈ S
    · simp [loF, hiF, hi]
    · by_cases hj : j ∈ S
      · simp [loF, hiF, hi, hj]
      · simp [loF, hiF, hi, hj, bond_apply, Mix, tog_of_notMem hi hj, hij.symm]; ring
  have e2 : hiF i (loF j (bond false i j ψ)) = 0 := by
    ext S
    by_cases hi : i ∈ S
    · simp [hiF, hi]
    · by_cases hj : j ∈ S
      · simp [loF, hiF, hi, hj]
      · simp [loF, hiF, hi, hj, bond_apply, Mix, hij.symm]
  have e3 : loF i (hiF j (bond false i j ψ)) = 0 := by
    ext S
    by_cases hi : i ∈ S
    · simp [loF, hi]
    · by_cases hj : j ∈ S
      · simp [loF, hiF, hi, hj]
      · simp [loF, hiF, hi, hj, bond_apply, Mix, hij]
  have e4 : hiF i (hiF j (bond false i j ψ))
      = (1 / 2 : ℝ) • (loF i (loF j ψ) + hiF i (hiF j ψ)) := by
    ext S
    by_cases hi : i ∈ S
    · simp [loF, hiF, hi]
    · by_cases hj : j ∈ S
      · simp [loF, hiF, hi, hj]
      · simp [loF, hiF, hi, hj, bond_apply, Mix, tog_insert_insert hi hj, hij.symm]; ring
  rw [e1, e2, e3, e4, poly_smul, poly_add, poly_zero]
  push_cast; ring

lemma poly_bond_true {i j : V} (hij : i ≠ j) (ψ : Finset V → ℝ) (z : V → ℂ) :
    poly (bond true i j ψ) z =
      poly (loF i (loF j ψ)) z
        + (poly (hiF i (loF j ψ)) z + poly (loF i (hiF j ψ)) z) / 2 * (z i + z j)
        + poly (hiF i (hiF j ψ)) z * (z i * z j) := by
  rw [poly_split2 _ z i j]
  have e1 : loF i (loF j (bond true i j ψ)) = loF i (loF j ψ) := by
    ext S
    by_cases hi : i ∈ S
    · simp [loF, hi]
    · by_cases hj : j ∈ S
      · simp [loF, hi, hj]
      · simp [loF, hi, hj, bond_apply, Mix]
  have e2 : hiF i (loF j (bond true i j ψ))
      = (1 / 2 : ℝ) • (hiF i (loF j ψ) + loF i (hiF j ψ)) := by
    ext S
    by_cases hi : i ∈ S
    · simp [hiF, loF, hi]
    · by_cases hj : j ∈ S
      · simp [loF, hiF, hi, hj]
      · simp [loF, hiF, hi, hj, bond_apply, Mix, hij.symm, tog_insert_left hij hi hj]; ring
  have e3 : loF i (hiF j (bond true i j ψ))
      = (1 / 2 : ℝ) • (hiF i (loF j ψ) + loF i (hiF j ψ)) := by
    ext S
    by_cases hi : i ∈ S
    · simp [hiF, loF, hi]
    · by_cases hj : j ∈ S
      · simp [loF, hiF, hi, hj]
      · simp [loF, hiF, hi, hj, bond_apply, Mix, hij, hij.symm, tog_insert_right hij hi hj]; ring
  have e4 : hiF i (hiF j (bond true i j ψ)) = hiF i (hiF j ψ) := by
    ext S
    by_cases hi : i ∈ S
    · simp [hiF, hi]
    · by_cases hj : j ∈ S
      · simp [hiF, hi, hj]
      · simp [hiF, hi, hj, bond_apply, Mix, hij.symm]
  rw [e1, e2, e3, e4, poly_smul, poly_add]
  push_cast; ring

/-- `1 + κ · bond` preserves the Lee–Yang property for `κ ≥ 0`. -/
theorem bond_ly (same : Bool) {i j : V} (hij : i ≠ j) {κ : ℝ} (hκ : 0 ≤ κ)
    {ψ₁ ψ₂ : Finset V → ℝ} (h : LY ψ₁ ψ₂) :
    LY (ψ₁ + κ • bond same i j ψ₁) (ψ₂ + κ • bond same i j ψ₂) := by
  intro z hz
  have hb := h.bidisc i j hz
  cases same with
  | false =>
    have h1 := bidisc_opposite (κ := κ / 2) (by positivity) hb (hz i) (hz j)
    have e : cpoly (ψ₁ + κ • bond false i j ψ₁) (ψ₂ + κ • bond false i j ψ₂) z
        = cpoly (loF i (loF j ψ₁)) (loF i (loF j ψ₂)) z
        + cpoly (hiF i (loF j ψ₁)) (hiF i (loF j ψ₂)) z * z i
        + cpoly (loF i (hiF j ψ₁)) (loF i (hiF j ψ₂)) z * z j
        + cpoly (hiF i (hiF j ψ₁)) (hiF i (hiF j ψ₂)) z * (z i * z j)
        + ((κ / 2 : ℝ) : ℂ) * ((cpoly (loF i (loF j ψ₁)) (loF i (loF j ψ₂)) z
          + cpoly (hiF i (hiF j ψ₁)) (hiF i (hiF j ψ₂)) z) * (1 + z i * z j)) := by
      unfold cpoly
      rw [poly_add, poly_add, poly_smul, poly_smul, poly_bond_false hij, poly_bond_false hij,
        poly_split2 ψ₁ z i j, poly_split2 ψ₂ z i j]
      push_cast; ring
    rw [e]; exact h1
  | true =>
    have hk : 0 < 1 + κ / 2 := by positivity
    have h1 := bidisc_same (κ := κ / 2 / (1 + κ / 2)) (by positivity) hb (hz i) (hz j)
    have e : cpoly (ψ₁ + κ • bond true i j ψ₁) (ψ₂ + κ • bond true i j ψ₂) z
        = ((1 + κ / 2 : ℝ) : ℂ) * (cpoly (loF i (loF j ψ₁)) (loF i (loF j ψ₂)) z
        + cpoly (hiF i (loF j ψ₁)) (hiF i (loF j ψ₂)) z * z i
        + cpoly (loF i (hiF j ψ₁)) (loF i (hiF j ψ₂)) z * z j
        + cpoly (hiF i (hiF j ψ₁)) (hiF i (hiF j ψ₂)) z * (z i * z j)
        + ((κ / 2 / (1 + κ / 2) : ℝ) : ℂ) * (cpoly (loF i (loF j ψ₁)) (loF i (loF j ψ₂)) z
          + cpoly (hiF i (loF j ψ₁)) (hiF i (loF j ψ₂)) z * z j
          + cpoly (loF i (hiF j ψ₁)) (loF i (hiF j ψ₂)) z * z i
          + cpoly (hiF i (hiF j ψ₁)) (hiF i (hiF j ψ₂)) z * (z i * z j))) := by
      have hk' : ((1 + κ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have e0 : ((1 + κ / 2 : ℝ) : ℂ) * ((κ / 2 / (1 + κ / 2) : ℝ) : ℂ) = κ / 2 := by
        rw [Complex.ofReal_div, mul_div_cancel₀ _ hk']; push_cast; ring
      rw [mul_add, ← mul_assoc _ (((κ / 2 / (1 + κ / 2) : ℝ) : ℂ)), e0]
      unfold cpoly
      rw [poly_add, poly_add, poly_smul, poly_smul, poly_bond_true hij, poly_bond_true hij,
        poly_split2 ψ₁ z i j, poly_split2 ψ₂ z i j]
      push_cast; ring
    rw [e]; exact mul_ne_zero (by exact_mod_cast hk.ne') h1

/-! ### Sectors -/

/-- Configurations with `k` up spins; `A` is the sublattice that is up in the reference state. -/
def Sector (A : Finset V) (k : ℕ) (S : Finset V) : Prop := (S ∆ A).card = k

lemma tog_symmDiff (i j : V) (S A : Finset V) : tog i j S ∆ A = tog i j (S ∆ A) := by
  simp only [tog]; rw [symmDiff_right_comm]

/-- Toggling two sites of which exactly one is occupied does not change the number. -/
lemma card_tog {i j : V} {U : Finset V} (h : ¬ (i ∈ U ↔ j ∈ U)) : (tog i j U).card = U.card := by
  have hij : i ≠ j := by rintro rfl; exact h Iff.rfl
  have main : ∀ a b : V, a ≠ b → a ∈ U → b ∉ U → (tog a b U).card = U.card := by
    intro a b hab ha hb
    have e : tog a b U = insert b (U.erase a) := by
      ext x; simp only [mem_tog, Finset.mem_insert, Finset.mem_erase]
      by_cases h1 : x = a
      · subst h1; simp [ha, hab]
      · by_cases h2 : x = b
        · subst h2; simp [hb]
        · simp [h1, h2]
    rw [e, Finset.card_insert_of_notMem (by simp [hb]), Finset.card_erase_of_mem ha]
    have : 0 < U.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  by_cases hi : i ∈ U
  · have hj : j ∉ U := fun hj => h ⟨fun _ => hj, fun _ => hi⟩
    exact main i j hij hi hj
  · have hj : j ∈ U := by by_contra hj; exact h ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    have : tog i j U = tog j i U := by simp [tog, Finset.pair_comm]
    rw [this]; exact main j i hij.symm hj hi

lemma mix_iff {A : Finset V} {same : Bool} {i j : V} (hs : same = true ↔ (i ∈ A ↔ j ∈ A))
    (S : Finset V) : Mix same i j S ↔ ¬ (i ∈ S ∆ A ↔ j ∈ S ∆ A) := by
  unfold Mix
  cases same
  · have : ¬ (i ∈ A ↔ j ∈ A) := fun h => by simpa using hs.mpr h
    simp only [Bool.false_eq_true, ite_false, Finset.mem_symmDiff]; tauto
  · have : (i ∈ A ↔ j ∈ A) := hs.mp rfl
    simp only [ite_true, Finset.mem_symmDiff]; tauto

lemma bond_sector {A : Finset V} {same : Bool} {i j : V} (hs : same = true ↔ (i ∈ A ↔ j ∈ A))
    (k : ℕ) {x : Finset V → ℝ} (hx : x ∈ supp (Sector A k)) :
    bond same i j x ∈ supp (Sector A k) := by
  intro S hS
  rw [bond_apply]
  have h1 := hx S hS
  by_cases h : Mix same i j S
  · have h2 : x (tog i j S) = 0 := by
      refine hx _ fun h2 => hS ?_
      unfold Sector at h2 ⊢
      rw [tog_symmDiff, card_tog ((mix_iff hs S).mp h)] at h2
      exact h2
    simp [h, h1, h2]
  · simp [h, h1]

/-! ### Admissible operators -/

/-- The properties of a bond that are used later. -/
structure Good (A : Finset V) (a : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ)) : Prop where
  sym : Sym a
  psd : ∀ x, 0 ≤ x ⬝ᵥ a x
  pos : ∀ x : Finset V → ℝ, (∀ S, 0 ≤ x S) → ∀ S, 0 ≤ a x S
  flip : ∀ ψ, a (flip ψ) = flip (a ψ)
  ly : ∀ κ : ℝ, 0 ≤ κ → ∀ ψ₁ ψ₂, LY ψ₁ ψ₂ → LY (ψ₁ + κ • a ψ₁) (ψ₂ + κ • a ψ₂)
  sec : ∀ k, ∀ x ∈ supp (Sector A k), a x ∈ supp (Sector A k)

theorem good_bond {A : Finset V} {same : Bool} {i j : V} (hij : i ≠ j)
    (hs : same = true ↔ (i ∈ A ↔ j ∈ A)) : Good A (bond same i j) where
  sym := bond_sym same i j
  psd := bond_psd same i j
  pos := bond_pos same i j
  flip := bond_flip same i j
  ly := fun _ hκ _ _ h => bond_ly same hij hκ h
  sec := fun k _ hx => bond_sector hs k hx

lemma good_zero (A : Finset V) : Good A 0 where
  sym := fun x y => by simp
  psd := fun x => by simp
  pos := fun x _ S => by simp
  flip := fun ψ => by ext S; simp [FirstTriplet.flip]
  ly := fun κ _ ψ₁ ψ₂ h => by simpa using h
  sec := fun k x _ => (supp _).zero_mem

lemma Good.smul {A : Finset V} {a : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ)} (h : Good A a) {w : ℝ}
    (hw : 0 ≤ w) : Good A (w • a) where
  sym := fun x y => by
    simp only [LinearMap.smul_apply, dotProduct_smul, smul_dotProduct, h.sym x y]
  psd := fun x => by
    simp only [LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hw (h.psd x)
  pos := fun x hx S => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hw (h.pos x hx S)
  flip := fun ψ => by rw [LinearMap.smul_apply, h.flip]; rfl
  ly := fun κ hκ ψ₁ ψ₂ hL => by
    simp only [LinearMap.smul_apply, smul_smul]
    exact h.ly (κ * w) (mul_nonneg hκ hw) ψ₁ ψ₂ hL
  sec := fun k x hx => (supp _).smul_mem _ (h.sec k x hx)

end FirstTriplet
