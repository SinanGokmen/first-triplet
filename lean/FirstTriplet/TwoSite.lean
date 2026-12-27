import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Two-variable inequalities

`f(x, y) = A + B x + C y + D x y` is a polynomial that has no zero in the open bidisc
`|x| < 1, |y| < 1`.  We show that two operations keep this property:

* `f ↦ f + κ (A + D)(1 + x y)`   (bond between opposite sublattices), and
* `f ↦ f + κ f(y, x)`            (bond inside one sublattice),

for every `κ ≥ 0`.  Only the Möbius maps of the disc and the triangle inequality are used.
-/

open Complex ComplexConjugate

namespace FirstTriplet

/-- An affine function without zero in the open unit disc has a dominant constant term. -/
lemma norm_le_of_affine_ne_zero {a b : ℂ} (h : ∀ x : ℂ, ‖x‖ < 1 → a + b * x ≠ 0) : ‖b‖ ≤ ‖a‖ := by
  by_contra hlt
  push Not at hlt
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg a))
  have hx : ‖-a / b‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hb)]
    exact hlt
  exact h _ hx (by field_simp; ring)

/-- Coefficient bounds for a polynomial without zeros in the open bidisc. -/
lemma bidisc_bounds {A B C D : ℂ}
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    A ≠ 0 ∧ ‖B‖ ≤ ‖A‖ ∧ ‖C‖ ≤ ‖A‖ ∧ ‖D‖ ≤ ‖A‖ := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hA : A ≠ 0 := by simpa using h 0 0 h0 h0
  have hB : ‖B‖ ≤ ‖A‖ := norm_le_of_affine_ne_zero fun x hx => by simpa using h x 0 hx h0
  have hC : ‖C‖ ≤ ‖A‖ := norm_le_of_affine_ne_zero fun y hy => by simpa using h 0 y h0 hy
  have key : ∀ P Q R S : ℂ,
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → P + Q * x + R * y + S * (x * y) ≠ 0) →
      ‖Q‖ ^ 2 + ‖S‖ ^ 2 ≤ ‖P‖ ^ 2 + ‖R‖ ^ 2 := by
    intro P Q R S hh
    have h1 : ∀ y ∈ Metric.ball (0 : ℂ) 1, ‖Q + S * y‖ ≤ ‖P + R * y‖ := by
      intro y hy
      have hy' : ‖y‖ < 1 := by simpa using hy
      refine norm_le_of_affine_ne_zero fun x hx => ?_
      have := hh x y hx hy'
      intro h0; apply this; rw [← h0]; ring
    have h2 : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖Q + S * y‖ ≤ ‖P + R * y‖ := by
      intro y hy
      have hy' : y ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]; simpa using hy
      exact le_on_closure h1 (by fun_prop) (by fun_prop) hy'
    have e1 := h2 1 (by simp)
    have e2 := h2 (-1) (by simp)
    have p1 := parallelogram_law_with_norm ℝ Q S
    have p2 := parallelogram_law_with_norm ℝ P R
    have e1' : ‖Q + S‖ ≤ ‖P + R‖ := by simpa using e1
    have e2' : ‖Q - S‖ ≤ ‖P - R‖ := by simpa [sub_eq_add_neg] using e2
    have q1 := mul_self_le_mul_self (norm_nonneg _) e1'
    have q2 := mul_self_le_mul_self (norm_nonneg _) e2'
    nlinarith
  have k1 := key A B C D h
  have k2 := key A C B D fun x y hx hy => by
    have := h y x hy hx
    intro h0; apply this; rw [← h0]; ring
  refine ⟨hA, hB, hC, ?_⟩
  have : ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 := by linarith
  exact le_of_sq_le_sq this (norm_nonneg _)

lemma normSq_mobius (x y : ℂ) :
    ‖1 + x * y‖ ^ 2 - ‖y + conj x‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
    one_re, one_im, conj_re, conj_im]
  ring

lemma norm_lt_of_mobius {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖y + conj x‖ < ‖1 + x * y‖ := by
  have h := normSq_mobius x y
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h3 := mul_pos h1 h2
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- The Möbius map `v ↦ (v + conj x) / (1 + x v)` maps the open disc into itself. -/
lemma mobius_mem {x v : ℂ} (hx : ‖x‖ < 1) (hv : ‖v‖ < 1) :
    1 + x * v ≠ 0 ∧ ‖(v + conj x) / (1 + x * v)‖ < 1 := by
  have h := norm_lt_of_mobius hx hv
  have h0 : 0 < ‖1 + x * v‖ := lt_of_le_of_lt (norm_nonneg _) h
  refine ⟨norm_pos_iff.mp h0, ?_⟩
  rw [norm_div, div_lt_one h0]
  exact h

lemma one_sub_mul_conj (x : ℂ) (hx : ‖x‖ < 1) : (1 - x * conj x : ℂ) ≠ 0 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : (0 : ℝ) < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact_mod_cast this.ne'

/-- **Bond between opposite sublattices.** -/
theorem bidisc_opposite {A B C D : ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    A + B * x + C * y + D * (x * y) + κ * ((A + D) * (1 + x * y)) ≠ 0 := by
  set A' : ℂ := A + B * x - C * conj x - D * (x * conj x) with hA'
  set B' : ℂ := A * conj x + B - C * conj x ^ 2 - D * conj x with hB'
  set C' : ℂ := -A * x - B * x ^ 2 + C + D * x with hC'
  set D' : ℂ := -A * (x * conj x) - B * x + C * conj x + D with hD'
  have hx' : ‖conj x‖ < 1 := by rwa [Complex.norm_conj]
  have hxn : ‖-x‖ < 1 := by rwa [norm_neg]
  have h' : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A' + B' * u + C' * v + D' * (u * v) ≠ 0 := by
    intro u v hu hv
    obtain ⟨n1, m1⟩ := mobius_mem hx' hu
    obtain ⟨n2, m2⟩ := mobius_mem hxn hv
    set P := (u + conj (conj x)) / (1 + conj x * u) with hPdef
    set Q := (v + conj (-x)) / (1 + -x * v) with hQdef
    have hP : P * (1 + conj x * u) = u + x := by
      rw [hPdef, div_mul_cancel₀ _ n1, Complex.conj_conj]
    have hQ : Q * (1 + -x * v) = v - conj x := by
      rw [hQdef, div_mul_cancel₀ _ n2, map_neg, sub_eq_add_neg]
    have := h _ _ m1 m2
    have e : A' + B' * u + C' * v + D' * (u * v)
        = (1 + conj x * u) * (1 + -x * v) * (A + B * P + C * Q + D * (P * Q)) := by
      rw [hA', hB', hC', hD']
      linear_combination (-B * (1 + -x * v) - D * Q * (1 + -x * v)) * hP
        + (-C * (1 + conj x * u) - D * (u + x)) * hQ
    rw [e]
    exact mul_ne_zero (mul_ne_zero n1 n2) this
  obtain ⟨a0, -, c1, d1⟩ := bidisc_bounds h'
  intro hz
  have id1 : (1 - x * conj x) *
      (A + B * x + C * y + D * (x * y) + κ * ((A + D) * (1 + x * y)))
      = (1 + κ) * (A' * (1 + x * y)) + (C' * (y + conj x) + κ * (D' * (1 + x * y))) := by
    rw [hA', hC', hD']; ring
  rw [hz, mul_zero] at id1
  have id2 : (1 + κ : ℂ) * (A' * (1 + x * y))
      = -(C' * (y + conj x) + κ * (D' * (1 + x * y))) := by
    linear_combination -id1
  have n := congrArg norm id2
  rw [norm_neg, norm_mul, norm_mul] at n
  have nk : ‖(1 + κ : ℂ)‖ = 1 + κ := by
    have : (1 + κ : ℂ) = ((1 + κ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ‖C' * (y + conj x) + κ * (D' * (1 + x * y))‖
      ≤ ‖A'‖ * ‖y + conj x‖ + κ * (‖A'‖ * ‖1 + x * y‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
    gcongr
  have hlt := norm_lt_of_mobius hx hy
  have ha : 0 < ‖A'‖ := norm_pos_iff.mpr a0
  rw [nk] at n
  nlinarith [mul_lt_mul_of_pos_left hlt ha]

/-- **Bond inside one sublattice.** -/
theorem bidisc_same {A B C D : ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    A + B * x + C * y + D * (x * y) + κ * (A + B * y + C * x + D * (x * y)) ≠ 0 := by
  set A' : ℂ := A + B * x + C * x + D * x ^ 2 with hA'
  set B' : ℂ := A * conj x + B + C * (x * conj x) + D * x with hB'
  set C' : ℂ := A * conj x + B * (x * conj x) + C + D * x with hC'
  set D' : ℂ := A * conj x ^ 2 + B * conj x + C * conj x + D with hD'
  have hx' : ‖conj x‖ < 1 := by rwa [Complex.norm_conj]
  have h' : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A' + B' * u + C' * v + D' * (u * v) ≠ 0 := by
    intro u v hu hv
    obtain ⟨n1, m1⟩ := mobius_mem hx' hu
    obtain ⟨n2, m2⟩ := mobius_mem hx' hv
    set P := (u + conj (conj x)) / (1 + conj x * u) with hPdef
    set Q := (v + conj (conj x)) / (1 + conj x * v) with hQdef
    have hP : P * (1 + conj x * u) = u + x := by
      rw [hPdef, div_mul_cancel₀ _ n1, Complex.conj_conj]
    have hQ : Q * (1 + conj x * v) = v + x := by
      rw [hQdef, div_mul_cancel₀ _ n2, Complex.conj_conj]
    have := h _ _ m1 m2
    have e : A' + B' * u + C' * v + D' * (u * v)
        = (1 + conj x * u) * (1 + conj x * v) * (A + B * P + C * Q + D * (P * Q)) := by
      rw [hA', hB', hC', hD']
      linear_combination (-B * (1 + conj x * v) - D * Q * (1 + conj x * v)) * hP
        + (-C * (1 + conj x * u) - D * (u + x)) * hQ
    rw [e]
    exact mul_ne_zero (mul_ne_zero n1 n2) this
  obtain ⟨a0, b1, c1, -⟩ := bidisc_bounds h'
  intro hz
  have id1 : (1 - x * conj x) *
      (A + B * x + C * y + D * (x * y) + κ * (A + B * y + C * x + D * (x * y)))
      = (1 + κ) * (A' * (1 - conj x * y)) + (C' + κ * B') * (y - x) := by
    rw [hA', hB', hC']; ring
  rw [hz, mul_zero] at id1
  have id2 : (1 + κ : ℂ) * (A' * (1 - conj x * y)) = -((C' + κ * B') * (y - x)) := by
    linear_combination -id1
  have n := congrArg norm id2
  rw [norm_neg, norm_mul, norm_mul, norm_mul] at n
  have nk : ‖(1 + κ : ℂ)‖ = 1 + κ := by
    have : (1 + κ : ℂ) = ((1 + κ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ‖C' + κ * B'‖ ≤ (1 + κ) * ‖A'‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
    nlinarith
  have hlt : ‖y - x‖ < ‖1 - conj x * y‖ := by
    have := norm_lt_of_mobius (x := -conj x) (y := y) (by rwa [norm_neg]) hy
    simpa [sub_eq_add_neg] using this
  have ha : 0 < ‖A'‖ := norm_pos_iff.mpr a0
  rw [nk] at n
  have h1k : 0 < 1 + κ := by linarith
  have n3 := mul_le_mul_of_nonneg_right n2 (norm_nonneg (y - x))
  have n4 := mul_lt_mul_of_pos_left hlt (mul_pos h1k ha)
  nlinarith

end FirstTriplet
