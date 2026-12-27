import FirstTriplet.Gauss

/-!
# The Lee–Yang class of fermionic states

A state `ψ` is in the class `LYf` if its overlap with every Gaussian state is different from zero.
This is the replacement of the Lee–Yang property.  It is preserved by the pair gates and by the
gates `1 + κ E`, `κ ≥ 0`, and it holds for all states sufficiently close to the vacuum.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex ComplexConjugate

namespace FirstTriplet

/-! ### Two complex variables on the closed bidisc -/

private lemma exists_unit_mul (w : ℂ) : ∃ x : ℂ, ‖x‖ = 1 ∧ w * x = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  · have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    refine ⟨conj w / ‖w‖, ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hw)]
    · rw [mul_div_assoc', mul_conj, normSq_eq_norm_sq]; push_cast; field_simp

private lemma bidisc_half {A B C D : ℂ}
    (h : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    2 * ‖conj C * D - conj A * B‖ < normSq A + normSq B - normSq C - normSq D := by
  obtain ⟨x, hx, hxw⟩ := exists_unit_mul (conj C * D - conj A * B)
  have h2 : ‖C + D * x‖ < ‖A + B * x‖ := by
    by_contra hle
    push Not at hle
    by_cases h0 : C + D * x = 0
    · rw [h0, norm_zero] at hle
      have h3 : A + B * x = 0 := norm_le_zero_iff.mp hle
      exact h x 0 hx.le (by simp) (by rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, h3])
    · refine h x (-(A + B * x) / (C + D * x)) hx.le ?_ ?_
      · rw [norm_div, norm_neg]
        exact div_le_one_of_le₀ hle (norm_nonneg _)
      · have e : ∀ y, A + B * x + C * y + D * (x * y) = (A + B * x) + y * (C + D * x) :=
          fun y => by ring
        rw [e, div_mul_cancel₀ _ h0]; ring
  have h3 : normSq (C + D * x) < normSq (A + B * x) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  have h4 : normSq x = 1 := by rw [normSq_eq_norm_sq, hx]; norm_num
  have h5 : normSq (C + D * x) = normSq C + normSq D + 2 * (conj C * D * x).re := by
    have : normSq (C + D * x) = normSq C + normSq D * normSq x + 2 * (conj C * D * x).re := by
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]; ring
    rw [this, h4, mul_one]
  have h6 : normSq (A + B * x) = normSq A + normSq B + 2 * (conj A * B * x).re := by
    have : normSq (A + B * x) = normSq A + normSq B * normSq x + 2 * (conj A * B * x).re := by
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]; ring
    rw [this, h4, mul_one]
  have h7 : (conj C * D * x).re - (conj A * B * x).re = ‖conj C * D - conj A * B‖ := by
    rw [← sub_re, ← sub_mul, hxw, ofReal_re]
  linarith

/-- If `A + B x + C y + D x y` has no zero in the closed bidisc, then its value at `(1, 1)` stays
different from zero when a positive multiple of `A + D` is added. -/
theorem closed_bidisc {A B C D : ℂ}
    (h : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → A + B * x + C * y + D * (x * y) ≠ 0) {κ : ℝ}
    (hκ : 0 ≤ κ) : A + B + C + D + κ * (A + D) ≠ 0 := by
  intro h0
  have h1 := bidisc_half h
  have h2 := bidisc_half (A := A) (B := C) (C := B) (D := D) fun x y hx hy h3 =>
    h y x hy hx (by rw [← h3]; ring)
  have h3 : (conj C * D - conj A * B) + (conj B * D - conj A * C)
      = ((1 + κ) * (normSq A - normSq D) : ℝ) := by
    have e : B + C = -(1 + κ : ℂ) * (A + D) := by linear_combination h0
    have e' : conj B + conj C = -(1 + κ : ℂ) * (conj A + conj D) := by
      have := congrArg conj e
      simpa using this
    have e1 : (normSq A : ℂ) = conj A * A := normSq_eq_conj_mul_self
    have e2 : (normSq D : ℂ) = conj D * D := normSq_eq_conj_mul_self
    push_cast
    rw [e1, e2]
    linear_combination D * e' - conj A * e
  have h4 : (1 + κ) * (normSq A - normSq D)
      ≤ ‖conj C * D - conj A * B‖ + ‖conj B * D - conj A * C‖ := by
    refine le_trans ?_ (norm_add_le _ _)
    rw [h3, norm_real]; exact le_abs_self _
  have h5 := norm_nonneg (conj C * D - conj A * B)
  have h6 := norm_nonneg (conj B * D - conj A * C)
  have h7 : 0 < normSq A - normSq D := by linarith
  nlinarith

/-! ### The class -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The Lee–Yang class: the overlap with every Gaussian state is nonzero. -/
def LYf (ψ : Finset ι → ℂ) : Prop := ∀ φ, Gauss φ → φ ⬝ᵥ ψ ≠ 0

lemma LYf.gate {ψ : Finset ι → ℂ} (h : LYf ψ) {u v : ι} (huv : u ≠ v) {δ : ℝ} (hδ : δ ^ 2 < 1) :
    LYf (gate u v (δ : ℂ) ψ) := by
  intro φ hφ
  rw [dot_gate]
  exact h _ (hφ.gate huv hδ)

lemma LYf.dia {ψ : Finset ι → ℂ} (h : LYf ψ) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    LYf (dia z ψ) := by
  intro φ hφ
  rw [dot_dia]
  exact h _ (hφ.dia hz)

lemma LYf.smul {ψ : Finset ι → ℂ} (h : LYf ψ) {c : ℂ} (hc : c ≠ 0) : LYf (c • ψ) := by
  intro φ hφ
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_ne_zero hc (h φ hφ)

lemma LYf.eq_gate {ψ : Finset ι → ℂ} (h : LYf ψ) (u v : ι) {κ : ℝ} (hκ : 0 ≤ κ) :
    LYf (ψ + (κ : ℂ) • eqOp u v ψ) := by
  classical
  by_cases huv : u = v
  · subst huv
    have h1 : ψ + (κ : ℂ) • eqOp u u ψ = ((1 + κ : ℝ) : ℂ) • ψ := by
      ext S; simp [eqOp_apply]; ring
    rw [h1]
    refine h.smul ?_
    rw [Ne, ofReal_eq_zero]; linarith
  intro φ hφ
  -- the four parts of the overlap
  set f : Bool → Bool → ℂ := fun a b => ∑ S : Finset ι,
    if (decide (u ∈ S) = a ∧ decide (v ∈ S) = b) then φ S * ψ S else 0 with hf
  have key : ∀ x y : ℂ, φ ⬝ᵥ FirstTriplet.dia
      (fun i => (if i = u then x else 1) * (if i = v then y else 1)) ψ
      = f false false + f true false * x + f false true * y + f true true * (x * y) := by
    intro x y
    simp only [hf, sum_mul, ← sum_add_distrib]
    unfold dotProduct
    refine sum_congr rfl fun S _ => ?_
    rw [dia_apply, prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S <;> simp [h1, h2] <;> ring
  have h1 := closed_bidisc (A := f false false) (B := f true false) (C := f false true)
    (D := f true true) (fun x y hx hy => by
      rw [← key]
      refine h.dia (fun i => ?_) φ hφ
      rw [norm_mul]
      have e1 : ‖(if i = u then x else 1 : ℂ)‖ ≤ 1 := by
        split_ifs
        · exact hx
        · simp
      have e2 : ‖(if i = v then y else 1 : ℂ)‖ ≤ 1 := by
        split_ifs
        · exact hy
        · simp
      exact (mul_le_mul e1 e2 (norm_nonneg _) zero_le_one).trans (by norm_num)) hκ
  have h2 : φ ⬝ᵥ (ψ + (κ : ℂ) • eqOp u v ψ) = f false false + f true false + f false true
      + f true true + κ * (f false false + f true true) := by
    simp only [hf, mul_add, mul_sum, ← sum_add_distrib]
    unfold dotProduct
    refine sum_congr rfl fun S _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, eqOp_apply, smul_eq_mul]
    by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S <;> simp [h1, h2] <;> ring
  rw [h2]; exact h1

/-- All states sufficiently close to the vacuum are in the class. -/
theorem LYf.near (q : Finset ι → ℂ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℂ, ‖τ‖ ≤ τ₀ → LYf (vac ℂ + τ • q) := by
  set M : ℝ := ((Fintype.card ι : ℝ) + 1) ^ Fintype.card ι with hM
  have hM0 : 0 ≤ M := by positivity
  set K : ℝ := M * ∑ S, ‖q S‖ with hK
  have hK0 : 0 ≤ K := mul_nonneg hM0 (sum_nonneg fun S _ => norm_nonneg _)
  refine ⟨1 / (K + 1), by positivity, fun τ hτ φ hφ h0 => ?_⟩
  have h1 : φ ⬝ᵥ vac ℂ = φ ∅ := by
    unfold vac; rw [dotProduct_single, mul_one]
  rw [dotProduct_add, h1, dotProduct_smul, smul_eq_mul] at h0
  have hpos : 0 < ‖φ ∅‖ := norm_pos_iff.mpr hφ.empty_ne
  have h2 : ‖φ ⬝ᵥ q‖ ≤ K * ‖φ ∅‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans ?_
    rw [hK, mul_right_comm, mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((hφ.amp S).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine pow_le_pow_right₀ ?_ (card_le_univ S)
    linarith [(Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _)]
  have h3 : ‖φ ∅‖ = ‖τ‖ * ‖φ ⬝ᵥ q‖ := by
    rw [← norm_mul, ← norm_neg (τ * _), eq_neg_of_add_eq_zero_left h0]
  have h4 : ‖τ‖ * ‖φ ⬝ᵥ q‖ ≤ 1 / (K + 1) * (K * ‖φ ∅‖) :=
    mul_le_mul hτ h2 (norm_nonneg _) (by positivity)
  have h5 : 1 / (K + 1) * (K * ‖φ ∅‖) < ‖φ ∅‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end FirstTriplet
