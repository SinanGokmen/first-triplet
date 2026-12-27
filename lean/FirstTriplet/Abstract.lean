import FirstTriplet.Variational
import Mathlib.Analysis.Complex.Basic

/-!
# The abstract theorem

`R` is a symmetric positive operator on a space `W = We ⊕ Wo` of real states ("even" and "odd").
A class `L` of complex states `x + I y` is given, with the following properties:

* `R` maps `L` to `L`;
* every small perturbation of a reference state `p₀` belongs to `L`;
* on `L` a family of quadratic forms `|α|² - |β|²` is nonnegative;
* on even states these forms come in pairs of opposite sign;
* the forms are rigid: they distinguish different even states.

Then at most one eigenvalue of `R`, counted with multiplicity, lies above the odd states
(`second_level`).  `passage` transfers this statement from the steps `R = 1 + ε T + o(ε)` to the
generator `T`.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology Complex ComplexConjugate

namespace FirstTriplet

variable {κ : Type*} [Fintype κ]

/-- The form `|α|² - |β|²` on the complex state `x + I y`. -/
noncomputable def dform (α β : (κ → ℝ) →ₗ[ℝ] ℂ) (x y : κ → ℝ) : ℝ :=
  normSq (α x + I * α y) - normSq (β x + I * β y)

/-- Real part of the associated sesquilinear form. -/
noncomputable def pform (α β : (κ → ℝ) →ₗ[ℝ] ℂ) (x y : κ → ℝ) : ℝ :=
  (conj (α x) * α y - conj (β x) * β y).re

/-- Imaginary part of the associated sesquilinear form. -/
noncomputable def qform (α β : (κ → ℝ) →ₗ[ℝ] ℂ) (x y : κ → ℝ) : ℝ :=
  (conj (α x) * α y - conj (β x) * β y).im

section Forms

variable (α β : (κ → ℝ) →ₗ[ℝ] ℂ)

lemma dform_smul (c : ℝ) (x y : κ → ℝ) : dform α β (c • x) (c • y) = c ^ 2 * dform α β x y := by
  simp only [dform, map_smul, normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im, real_smul,
    ofReal_re, ofReal_im]
  ring

lemma dform_expand (A b x : κ → ℝ) (τ q : ℝ) :
    dform α β (A + q • b) ((τ * q) • x) = dform α β A ((τ * q) • x)
      + q * (2 * pform α β A b + q * pform α β b b - 2 * τ * q * qform α β b x) := by
  simp only [dform, pform, qform, map_smul, map_add, normSq_apply, add_re, add_im, sub_re, sub_im,
    mul_re, mul_im, I_re, I_im, real_smul, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

lemma dform_sub (A x : κ → ℝ) (τ q : ℝ) :
    dform α β A ((τ * q) • x) - dform α β A ((-τ * q) • x) = -4 * τ * q * qform α β A x := by
  simp only [dform, qform, map_smul, normSq_apply, add_re, add_im, sub_im,
    mul_re, mul_im, I_re, I_im, real_smul, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

private lemma normSq_real_aux (a b x : ℂ) (s q : ℝ) :
    normSq (a + s * x + q * b) = normSq (a + s * x)
      + q * (2 * (conj a * b).re + 2 * s * (conj x * b).re + q * (conj b * b).re) := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

private lemma normSq_real_aux' (a x : ℂ) (s : ℝ) :
    normSq (a + s * x) - normSq (a + (-s : ℝ) * x) = 4 * s * (conj a * x).re := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

lemma dform_expand_real (A b x : κ → ℝ) (τ q : ℝ) :
    dform α β (A + (τ * q) • x + q • b) 0 = dform α β (A + (τ * q) • x) 0
      + q * (2 * pform α β A b + 2 * (τ * q) * pform α β x b + q * pform α β b b) := by
  have h : ∀ γ : (κ → ℝ) →ₗ[ℝ] ℂ, normSq (γ (A + (τ * q) • x + q • b) + I * γ 0)
      = normSq (γ (A + (τ * q) • x) + I * γ 0) + q * (2 * (conj (γ A) * γ b).re
        + 2 * (τ * q) * (conj (γ x) * γ b).re + q * (conj (γ b) * γ b).re) := by
    intro γ
    have e1 : γ (A + (τ * q) • x + q • b) = γ A + ((τ * q : ℝ) : ℂ) * γ x + (q : ℂ) * γ b := by
      rw [γ.map_add, γ.map_add, γ.map_smul, γ.map_smul, real_smul, real_smul]
    have e2 : γ (A + (τ * q) • x) = γ A + ((τ * q : ℝ) : ℂ) * γ x := by
      rw [γ.map_add, γ.map_smul, real_smul]
    rw [γ.map_zero, mul_zero, add_zero, add_zero, e1, e2]
    exact normSq_real_aux _ _ _ _ _
  unfold dform pform
  rw [h α, h β, sub_re, sub_re, sub_re]
  ring

lemma dform_sub_real (A x : κ → ℝ) (τ q : ℝ) :
    dform α β (A + (τ * q) • x) 0 - dform α β (A + (-τ * q) • x) 0
      = 4 * τ * q * pform α β A x := by
  have h : ∀ γ : (κ → ℝ) →ₗ[ℝ] ℂ, normSq (γ (A + (τ * q) • x) + I * γ 0)
      - normSq (γ (A + (-τ * q) • x) + I * γ 0) = 4 * (τ * q) * (conj (γ A) * γ x).re := by
    intro γ
    have e : ∀ s : ℝ, γ (A + s • x) = γ A + (s : ℂ) * γ x := fun s => by
      rw [γ.map_add, γ.map_smul, real_smul]
    rw [γ.map_zero, mul_zero, add_zero, add_zero, e, e, neg_mul]
    exact normSq_real_aux' _ _ _
  have h1 := h α
  have h2 := h β
  unfold dform pform
  rw [sub_re]
  linear_combination h1 - h2

lemma tendsto_pform {u v : ℕ → κ → ℝ} {a b : κ → ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun k => pform α β (u k) (v k)) atTop (𝓝 (pform α β a b)) := by
  have hα : Continuous α := α.continuous_of_finiteDimensional
  have hβ : Continuous β := β.continuous_of_finiteDimensional
  have a1 := (hα.tendsto a).comp hu
  have a2 := (hα.tendsto b).comp hv
  have b1 := (hβ.tendsto a).comp hu
  have b2 := (hβ.tendsto b).comp hv
  have h := (((Complex.continuous_conj.tendsto _).comp a1).mul a2).sub
    (((Complex.continuous_conj.tendsto _).comp b1).mul b2)
  exact (Complex.continuous_re.tendsto _).comp h

lemma tendsto_qform {u v : ℕ → κ → ℝ} {a b : κ → ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun k => qform α β (u k) (v k)) atTop (𝓝 (qform α β a b)) := by
  have hα : Continuous α := α.continuous_of_finiteDimensional
  have hβ : Continuous β := β.continuous_of_finiteDimensional
  have a1 := (hα.tendsto a).comp hu
  have a2 := (hα.tendsto b).comp hv
  have b1 := (hβ.tendsto a).comp hu
  have b2 := (hβ.tendsto b).comp hv
  have h := (((Complex.continuous_conj.tendsto _).comp a1).mul a2).sub
    (((Complex.continuous_conj.tendsto _).comp b1).mul b2)
  exact (Complex.continuous_im.tendsto _).comp h

@[simp] lemma pform_zero_right (x : κ → ℝ) : pform α β x 0 = 0 := by simp [pform]

@[simp] lemma qform_zero_left (x : κ → ℝ) : qform α β 0 x = 0 := by simp [qform]

end Forms

/-- The data of the abstract theorem. -/
structure Setting (R : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (W We Wo : Submodule ℝ (κ → ℝ))
    (L : (κ → ℝ) → (κ → ℝ) → Prop) (p₀ : κ → ℝ) (𝒥 : Type*)
    (α β : 𝒥 → (κ → ℝ) →ₗ[ℝ] ℂ) : Prop where
  sym : Sym R
  pos : ∀ x ∈ W, x ≠ 0 → 0 < x ⬝ᵥ R x
  mapsW : ∀ x ∈ W, R x ∈ W
  mapsE : ∀ x ∈ We, R x ∈ We
  mapsO : ∀ x ∈ Wo, R x ∈ Wo
  leE : We ≤ W
  leO : Wo ≤ W
  split : ∀ x ∈ W, ∃ a ∈ We, ∃ b ∈ Wo, x = a + b
  orth : ∀ a ∈ We, ∀ b ∈ Wo, a ⬝ᵥ b = 0
  step : ∀ x y, L x y → L (R x) (R y)
  refW : p₀ ∈ W
  nearRe : ∀ q ∈ W, ∃ τ₀ > 0, ∀ τ : ℝ, |τ| ≤ τ₀ → L (p₀ + τ • q) 0
  nearIm : ∀ q ∈ W, ∃ τ₀ > 0, ∀ τ : ℝ, |τ| ≤ τ₀ → L p₀ (τ • q)
  nonneg : ∀ x y, L x y → ∀ j, 0 ≤ dform (α j) (β j) x y
  mirror : ∀ j, ∃ j', ∀ x ∈ We, ∀ y ∈ We, dform (α j') (β j') x y = -dform (α j) (β j) x y
  bound : ∃ C : ℝ, ∀ x ∈ W, L x 0 → ∀ s, |x s| ≤ C * |p₀ ⬝ᵥ x|
  rigid : ∀ G ∈ We, ∀ x ∈ We, p₀ ⬝ᵥ G ≠ 0 →
    (∀ j, conj (α j G) * α j G = conj (β j G) * β j G) →
    (∀ j, conj (α j G) * α j x = conj (β j G) * β j x) → ∃ c : ℝ, x = c • G

/-- **Second level theorem.** At most one eigenvalue of `R` lies above the odd states. -/
theorem second_level {R : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)} {W We Wo : Submodule ℝ (κ → ℝ)}
    {L : (κ → ℝ) → (κ → ℝ) → Prop} {p₀ : κ → ℝ} {𝒥 : Type*}
    {α β : 𝒥 → (κ → ℝ) →ₗ[ℝ] ℂ} (S : Setting R W We Wo L p₀ 𝒥 α β) {r : ℝ}
    (hr : ∀ b ∈ Wo, b ⬝ᵥ R b ≤ r * (b ⬝ᵥ b)) :
    ∃ G ∈ W, ∀ w ∈ W, G ⬝ᵥ w = 0 → w ⬝ᵥ R w ≤ r * (w ⬝ᵥ w) := by
  classical
  by_cases hW : ∃ x ∈ W, x ≠ 0
  swap
  · push Not at hW
    exact ⟨0, W.zero_mem, fun w hw _ => by rw [hW w hw]; simp⟩
  obtain ⟨x', hx'W, hx'0, l, hx'l, htop⟩ := exists_top_on R S.sym W S.mapsW hW
  by_cases hlr : l ≤ r
  · exact ⟨0, W.zero_mem, fun w hw _ => (htop w hw).trans
      (mul_le_mul_of_nonneg_right hlr (dot_self_nonneg w))⟩
  push Not at hlr
  -- eigenvalues are positive
  have hev : ∀ x ∈ W, x ≠ 0 → ∀ μ : ℝ, R x = μ • x → 0 < μ := by
    intro x hx hx0 μ hμ
    have h1 := S.pos x hx hx0
    rw [hμ, dotProduct_smul, smul_eq_mul] at h1
    by_contra hneg
    push Not at hneg
    exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hneg (dot_self_nonneg x)))
  have hl0 : 0 < l := hev x' hx'W hx'0 l hx'l
  have hposW : ∀ x ∈ W, 0 ≤ x ⬝ᵥ R x := by
    intro x hx
    by_cases h : x = 0
    · simp [h]
    · exact (S.pos x hx h).le
  -- an eigenvector above `r` is even
  have heven : ∀ x ∈ W, ∀ μ : ℝ, r < μ → R x = μ • x → x ∈ We := by
    intro x hx μ hμ hRx
    obtain ⟨a, ha, b, hb, rfl⟩ := S.split x hx
    have h1 : R a - μ • a = -(R b - μ • b) := by
      rw [map_add, smul_add] at hRx
      have : R a + R b - (μ • a + μ • b) = 0 := sub_eq_zero.mpr hRx
      rw [eq_neg_iff_add_eq_zero, ← this]; abel
    have h2 : (R b - μ • b) ∈ Wo := Wo.sub_mem (S.mapsO b hb) (Wo.smul_mem _ hb)
    have h3 : (R a - μ • a) ∈ We := We.sub_mem (S.mapsE a ha) (We.smul_mem _ ha)
    have h4 : (R b - μ • b) ⬝ᵥ (R b - μ • b) = 0 := by
      have h5 := S.orth _ h3 _ h2
      rw [h1, neg_dotProduct, neg_eq_zero] at h5
      exact h5
    have h5 : R b = μ • b := sub_eq_zero.mp (dotProduct_self_eq_zero.mp h4)
    have h6 := hr b hb
    rw [h5, dotProduct_smul, smul_eq_mul] at h6
    have h7 : b = 0 := by
      by_contra hne
      have := dot_self_pos hne
      nlinarith
    rw [h7, add_zero]; exact ha
  -- powers on the odd part decay relative to every eigenvalue above `r`
  have hdecay : ∀ b ∈ Wo, ∀ μ : ℝ, r < μ → 0 < μ →
      Tendsto (fun k : ℕ => (μ ^ k)⁻¹ • (R ^ k) b) atTop (𝓝 0) := by
    intro b hb μ hμ hμ0
    obtain ⟨y, hy, hRy, hlim, -⟩ := power_limit R S.sym Wo S.mapsO hμ0
      (fun z hz => hposW z (S.leO hz))
      (fun z hz => (hr z hz).trans (mul_le_mul_of_nonneg_right hμ.le (dot_self_nonneg z))) hb
    have : y = 0 := by
      by_contra hne
      have h1 := hr y hy
      rw [hRy, dotProduct_smul, smul_eq_mul] at h1
      have := dot_self_pos hne
      nlinarith
    rwa [this] at hlim
  -- iterates
  have hpowL : ∀ k : ℕ, ∀ x y, L x y → L ((R ^ k) x) ((R ^ k) y) := by
    intro k
    induction k with
    | zero => intro x y h; simpa using h
    | succ k ih =>
      intro x y h
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact S.step _ _ (ih _ _ h)
  have hpowW : ∀ k : ℕ, ∀ x ∈ W, (R ^ k) x ∈ W := by
    intro k
    induction k with
    | zero => intro x h; simpa using h
    | succ k ih =>
      intro x h
      rw [pow_succ', Module.End.mul_apply]; exact S.mapsW _ (ih _ h)
  have hpowE : ∀ k : ℕ, ∀ x ∈ We, (R ^ k) x ∈ We := by
    intro k
    induction k with
    | zero => intro x h; simpa using h
    | succ k ih =>
      intro x h
      rw [pow_succ', Module.End.mul_apply]; exact S.mapsE _ (ih _ h)
  have hpowev : ∀ k : ℕ, ∀ x : κ → ℝ, ∀ μ : ℝ, R x = μ • x → (R ^ k) x = μ ^ k • x := by
    intro k x μ hμ
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hμ, smul_smul, pow_succ]
  -- the top state reached from the reference state
  obtain ⟨G, hGW, hGl, hGlim, hGdot⟩ :=
    power_limit R S.sym W S.mapsW hl0 hposW htop S.refW
  have hGe : G ∈ We := heven G hGW l hlr hGl
  -- the reference state overlaps with the top level
  have hG0 : G ≠ 0 := by
    intro hG
    obtain ⟨C, hC⟩ := S.bound
    obtain ⟨τ, hτ, hL⟩ := S.nearRe x' hx'W
    have hort : p₀ ⬝ᵥ x' = 0 := by
      have := hGdot x' hx'W hx'l
      rw [hG, dotProduct_zero] at this
      rw [dotProduct_comm]; exact this.symm
    set φ : ℕ → κ → ℝ := fun k => (l ^ k)⁻¹ • (R ^ k) p₀ with hφ
    have hφ0 : Tendsto φ atTop (𝓝 0) := by rw [← hG]; exact hGlim
    apply hx'0
    ext s
    have hk : ∀ k, |φ k s + τ * x' s| ≤ C * |p₀ ⬝ᵥ φ k| := by
      intro k
      have h1 := hC _ (hpowW k _ (W.add_mem S.refW (W.smul_mem τ hx'W)))
        (by simpa using hpowL k _ _ (hL τ (by rw [abs_of_pos hτ]))) s
      have hlk : 0 < (l ^ k)⁻¹ := inv_pos.mpr (pow_pos hl0 k)
      have h2 : (R ^ k) (p₀ + τ • x') = (R ^ k) p₀ + (τ * l ^ k) • x' := by
        rw [map_add, map_smul, hpowev k x' l hx'l, smul_smul]
      rw [h2, dotProduct_add, dotProduct_smul, hort, smul_zero, add_zero] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hlk.le
      have h4 : (l ^ k)⁻¹ * |((R ^ k) p₀ + (τ * l ^ k) • x') s| = |φ k s + τ * x' s| := by
        have h5 : ∀ y : ℝ, (l ^ k)⁻¹ * |y| = |(l ^ k)⁻¹ * y| := fun y => by
          rw [abs_mul, abs_of_pos hlk]
        rw [h5]
        congr 1
        simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := (pow_pos hl0 k).ne'
        field_simp
      have h5 : (l ^ k)⁻¹ * (C * |p₀ ⬝ᵥ (R ^ k) p₀|) = C * |p₀ ⬝ᵥ φ k| := by
        simp only [hφ, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hlk]; ring
      rw [h4, h5] at h3
      exact h3
    have lim1 : Tendsto (fun k => |φ k s + τ * x' s|) atTop (𝓝 |0 + τ * x' s|) :=
      ((((continuous_apply s).tendsto _).comp hφ0).add_const _).abs
    have lim2 : Tendsto (fun k => C * |p₀ ⬝ᵥ φ k|) atTop (𝓝 (C * |p₀ ⬝ᵥ (0 : κ → ℝ)|)) :=
      ((((continuous_dot p₀).tendsto _).comp hφ0).abs).const_mul C
    have h6 := le_of_tendsto_of_tendsto' lim1 lim2 hk
    rw [dotProduct_zero, abs_zero, mul_zero, zero_add] at h6
    have h7 : τ * x' s = 0 := abs_nonpos_iff.mp h6
    exact (mul_eq_zero.mp h7).resolve_left (ne_of_gt hτ)
  have hGG := dot_self_pos hG0
  have hpG : p₀ ⬝ᵥ G ≠ 0 := by
    have := hGdot G hGW hGl
    rw [dotProduct_comm, ← this]; exact hGG.ne'
  -- the forms vanish between `G` and every eigenvector above `r`
  obtain ⟨a₀, ha₀, b₀, hb₀, hp₀⟩ := S.split p₀ S.refW
  have key : ∀ x ∈ W, ∀ μ : ℝ, r < μ → μ ≤ l → x ≠ 0 → R x = μ • x → ∀ j,
      pform (α j) (β j) G x = 0 ∧ qform (α j) (β j) G x = 0 := by
    intro x hx μ hμ hμl hx0 hRx j
    have hμ0 : 0 < μ := hev x hx hx0 μ hRx
    have hxe : x ∈ We := heven x hx μ hμ hRx
    obtain ⟨j', hj'⟩ := S.mirror j
    set q : ℝ := μ / l with hq
    have hq0 : 0 < q := div_pos hμ0 hl0
    have hq1 : q ≤ 1 := (div_le_one hl0).mpr hμl
    set An : ℕ → κ → ℝ := fun k => (l ^ k)⁻¹ • (R ^ k) a₀ with hAn
    set bn : ℕ → κ → ℝ := fun k => (μ ^ k)⁻¹ • (R ^ k) b₀ with hbn
    have hbn0 : Tendsto bn atTop (𝓝 0) := hdecay b₀ hb₀ μ hμ hμ0
    have hAnG : Tendsto An atTop (𝓝 G) := by
      have h1 := hGlim.sub (hdecay b₀ hb₀ l hlr hl0)
      rw [sub_zero] at h1
      refine h1.congr fun k => ?_
      simp only [hAn, hp₀, map_add, smul_add]; abel
    have hAnE : ∀ k, An k ∈ We := fun k => We.smul_mem _ (hpowE k _ ha₀)
    have hstep : ∀ k, (l ^ k)⁻¹ • (R ^ k) p₀ = An k + q ^ k • bn k := by
      intro k
      simp only [hAn, hbn, hp₀, map_add, smul_add, smul_smul]
      congr 2
      rw [hq, div_pow]
      have h1 := (pow_pos hμ0 k).ne'
      have h2 := (pow_pos hl0 k).ne'
      field_simp
    have hxk : ∀ k, (l ^ k)⁻¹ • (R ^ k) x = q ^ k • x := by
      intro k
      rw [hpowev k x μ hRx, smul_smul]
      congr 1
      rw [hq, div_pow]; field_simp
    -- bounded coefficients
    have hqk : ∀ k, 0 < q ^ k := fun k => pow_pos hq0 k
    have hqb : ∀ k, |q ^ k| ≤ 1 := fun k => by
      rw [abs_of_pos (hqk k)]; exact pow_le_one₀ hq0.le hq1
    have small : ∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) →
        Tendsto (fun k => q ^ k * f k) atTop (𝓝 0) := by
      intro f hf
      refine squeeze_zero_norm (fun k => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hf)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hqb k)
    have hbb : ∀ i, Tendsto (fun k => pform (α i) (β i) (bn k) (bn k)) atTop (𝓝 0) := fun i => by
      simpa using tendsto_pform (α i) (β i) hbn0 hbn0
    have hAb : ∀ i, Tendsto (fun k => pform (α i) (β i) (An k) (bn k)) atTop (𝓝 0) := fun i => by
      simpa using tendsto_pform (α i) (β i) hAnG hbn0
    have hbx : ∀ i, Tendsto (fun k => qform (α i) (β i) (bn k) x) atTop (𝓝 0) := fun i => by
      simpa using tendsto_qform (α i) (β i) hbn0 tendsto_const_nhds
    have hxb : ∀ i, Tendsto (fun k => pform (α i) (β i) x (bn k)) atTop (𝓝 0) := fun i => by
      simpa using tendsto_pform (α i) (β i) (tendsto_const_nhds (x := x)) hbn0
    constructor
    · -- real perturbation
      obtain ⟨τ, hτ, hL⟩ := S.nearRe x hx
      set e : 𝒥 → ℝ → ℕ → ℝ := fun i s k => 2 * pform (α i) (β i) (An k) (bn k)
        + 2 * (s * q ^ k) * pform (α i) (β i) x (bn k)
        + q ^ k * pform (α i) (β i) (bn k) (bn k) with he
      have hge : ∀ i, ∀ s, |s| ≤ τ → ∀ k,
          0 ≤ dform (α i) (β i) (An k + (s * q ^ k) • x) 0 + q ^ k * e i s k := by
        intro i s hs k
        have h1 := S.nonneg _ _ (hpowL k _ _ (hL s hs)) i
        have h2 := mul_nonneg (sq_nonneg (l ^ k)⁻¹) h1
        have e1 : (l ^ k)⁻¹ • (R ^ k) (p₀ + s • x) = An k + (s * q ^ k) • x + q ^ k • bn k := by
          rw [map_add, map_smul, smul_add, smul_comm _ s, hstep, hxk, smul_smul s (q ^ k) x,
            add_right_comm]
        rw [← dform_smul, e1, map_zero, smul_zero] at h2
        rw [he, ← dform_expand_real]
        exact h2
      have helim : ∀ i s, Tendsto (e i s) atTop (𝓝 0) := by
        intro i s
        have h1 := ((hAb i).const_mul 2).add ((small _ (hxb i)).const_mul (2 * s))
        have h2 := h1.add (small _ (hbb i))
        simp only [mul_zero, add_zero] at h2
        refine h2.congr fun k => ?_
        simp only [he]; ring
      have hmem : ∀ s k, An k + (s * q ^ k) • x ∈ We := fun s k =>
        We.add_mem (hAnE k) (We.smul_mem _ hxe)
      have hτ' : |τ| ≤ τ := by rw [abs_of_pos hτ]
      have hτ'' : |-τ| ≤ τ := by rw [abs_neg, abs_of_pos hτ]
      have up : ∀ k, 4 * τ * pform (α j) (β j) (An k) x ≤ e j' τ k + e j (-τ) k := by
        intro k
        have h1 := hge j' τ hτ' k
        have h2 := hge j (-τ) hτ'' k
        rw [hj' _ (hmem τ k) 0 We.zero_mem] at h1
        have h3 := dform_sub_real (α j) (β j) (An k) x τ (q ^ k)
        have h4 : q ^ k * (4 * τ * pform (α j) (β j) (An k) x) ≤ q ^ k * (e j' τ k + e j (-τ) k) := by
          nlinarith
        exact le_of_mul_le_mul_left h4 (hqk k)
      have low : ∀ k, -(e j τ k + e j' (-τ) k) ≤ 4 * τ * pform (α j) (β j) (An k) x := by
        intro k
        have h1 := hge j τ hτ' k
        have h2 := hge j' (-τ) hτ'' k
        rw [hj' _ (hmem (-τ) k) 0 We.zero_mem] at h2
        have h3 := dform_sub_real (α j) (β j) (An k) x τ (q ^ k)
        have h4 : q ^ k * -(e j τ k + e j' (-τ) k) ≤ q ^ k * (4 * τ * pform (α j) (β j) (An k) x) := by
          nlinarith
        exact le_of_mul_le_mul_left h4 (hqk k)
      have lim : Tendsto (fun k => 4 * τ * pform (α j) (β j) (An k) x) atTop
          (𝓝 (4 * τ * pform (α j) (β j) G x)) :=
        (tendsto_pform (α j) (β j) hAnG tendsto_const_nhds).const_mul _
      have l1 := le_of_tendsto_of_tendsto' lim ((helim j' τ).add (helim j (-τ))) up
      have l2 := le_of_tendsto_of_tendsto' ((helim j τ).add (helim j' (-τ))).neg lim low
      simp only [add_zero, neg_zero] at l1 l2
      have h5 : 4 * τ * pform (α j) (β j) G x = 0 := le_antisymm l1 l2
      exact (mul_eq_zero.mp h5).resolve_left (by positivity)
    · -- imaginary perturbation
      obtain ⟨τ, hτ, hL⟩ := S.nearIm x hx
      set e : 𝒥 → ℝ → ℕ → ℝ := fun i s k => 2 * pform (α i) (β i) (An k) (bn k)
        + q ^ k * pform (α i) (β i) (bn k) (bn k)
        - 2 * s * q ^ k * qform (α i) (β i) (bn k) x with he
      have hge : ∀ i, ∀ s, |s| ≤ τ → ∀ k,
          0 ≤ dform (α i) (β i) (An k) ((s * q ^ k) • x) + q ^ k * e i s k := by
        intro i s hs k
        have h1 := S.nonneg _ _ (hpowL k _ _ (hL s hs)) i
        have h2 := mul_nonneg (sq_nonneg (l ^ k)⁻¹) h1
        have e1 : (l ^ k)⁻¹ • (R ^ k) (s • x) = (s * q ^ k) • x := by
          rw [map_smul, smul_comm _ s, hxk, smul_smul s (q ^ k) x]
        rw [← dform_smul, e1, hstep] at h2
        rw [he, ← dform_expand]
        exact h2
      have helim : ∀ i s, Tendsto (e i s) atTop (𝓝 0) := by
        intro i s
        have h1 := ((hAb i).const_mul 2).add (small _ (hbb i))
        have h2 := h1.sub ((small _ (hbx i)).const_mul (2 * s))
        simp only [mul_zero, add_zero, sub_zero] at h2
        refine h2.congr fun k => ?_
        simp only [he]; ring
      have hmem : ∀ s k, (s * q ^ k) • x ∈ We := fun s k => We.smul_mem _ hxe
      have hτ' : |τ| ≤ τ := by rw [abs_of_pos hτ]
      have hτ'' : |-τ| ≤ τ := by rw [abs_neg, abs_of_pos hτ]
      have up : ∀ k, -4 * τ * qform (α j) (β j) (An k) x ≤ e j' τ k + e j (-τ) k := by
        intro k
        have h1 := hge j' τ hτ' k
        have h2 := hge j (-τ) hτ'' k
        rw [hj' _ (hAnE k) _ (hmem τ k)] at h1
        have h3 := dform_sub (α j) (β j) (An k) x τ (q ^ k)
        have h4 : q ^ k * (-4 * τ * qform (α j) (β j) (An k) x)
            ≤ q ^ k * (e j' τ k + e j (-τ) k) := by nlinarith
        exact le_of_mul_le_mul_left h4 (hqk k)
      have low : ∀ k, -(e j τ k + e j' (-τ) k) ≤ -4 * τ * qform (α j) (β j) (An k) x := by
        intro k
        have h1 := hge j τ hτ' k
        have h2 := hge j' (-τ) hτ'' k
        rw [hj' _ (hAnE k) _ (hmem (-τ) k)] at h2
        have h3 := dform_sub (α j) (β j) (An k) x τ (q ^ k)
        have h4 : q ^ k * -(e j τ k + e j' (-τ) k)
            ≤ q ^ k * (-4 * τ * qform (α j) (β j) (An k) x) := by nlinarith
        exact le_of_mul_le_mul_left h4 (hqk k)
      have lim : Tendsto (fun k => -4 * τ * qform (α j) (β j) (An k) x) atTop
          (𝓝 (-4 * τ * qform (α j) (β j) G x)) :=
        (tendsto_qform (α j) (β j) hAnG tendsto_const_nhds).const_mul _
      have l1 := le_of_tendsto_of_tendsto' lim ((helim j' τ).add (helim j (-τ))) up
      have l2 := le_of_tendsto_of_tendsto' ((helim j τ).add (helim j' (-τ))).neg lim low
      simp only [add_zero, neg_zero] at l1 l2
      have h5 : -4 * τ * qform (α j) (β j) G x = 0 := le_antisymm l1 l2
      have h6 : (-4 * τ : ℝ) ≠ 0 := by
        have := ne_of_gt hτ
        simp [this]
      exact (mul_eq_zero.mp h5).resolve_left h6
  -- every eigenvector above `r` is a multiple of `G`
  have hform : ∀ x ∈ W, ∀ μ : ℝ, r < μ → μ ≤ l → x ≠ 0 → R x = μ • x → ∀ j,
      conj (α j G) * α j x = conj (β j G) * β j x := by
    intro x hx μ hμ hμl hx0 hRx j
    obtain ⟨h1, h2⟩ := key x hx μ hμ hμl hx0 hRx j
    exact sub_eq_zero.mp (Complex.ext h1 h2)
  have huniq : ∀ x ∈ W, ∀ μ : ℝ, r < μ → μ ≤ l → x ≠ 0 → R x = μ • x → ∃ c : ℝ, x = c • G := by
    intro x hx μ hμ hμl hx0 hRx
    exact S.rigid G hGe x (heven x hx μ hμ hRx) hpG (hform G hGW l hlr le_rfl hG0 hGl)
      (hform x hx μ hμ hμl hx0 hRx)
  -- conclusion
  refine ⟨G, hGW, fun w hw hGw => ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  let Z : Submodule ℝ (κ → ℝ) :=
    { carrier := {x | x ∈ W ∧ G ⬝ᵥ x = 0}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨W.add_mem ha hb, by rw [dotProduct_add, ha', hb', add_zero]⟩
      zero_mem' := ⟨W.zero_mem, dotProduct_zero _⟩
      smul_mem' := by
        rintro c x ⟨hx, hx'⟩
        exact ⟨W.smul_mem c hx, by rw [dotProduct_smul, hx', smul_zero]⟩ }
  obtain ⟨x, ⟨hxW, hxG⟩, hx0, μ, hRx, hμtop⟩ := exists_top_on R S.sym Z (by
    rintro y ⟨hy, hy'⟩
    exact ⟨S.mapsW y hy, by rw [S.sym, hGl, smul_dotProduct, hy', smul_zero]⟩) ⟨w, ⟨hw, hGw⟩, hw0⟩
  refine (hμtop w ⟨hw, hGw⟩).trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg w))
  by_contra hμr
  push Not at hμr
  have hμl : μ ≤ l := by
    have h1 := htop x hxW
    rw [hRx, dotProduct_smul, smul_eq_mul] at h1
    exact le_of_mul_le_mul_right h1 (dot_self_pos hx0)
  obtain ⟨c, hc⟩ := huniq x hxW μ hμr hμl hx0 hRx
  rw [hc, dotProduct_smul, smul_eq_mul] at hxG
  apply hx0
  rw [hc, (mul_eq_zero.mp hxG).resolve_right hGG.ne', zero_smul]

/-- **Passage to the generator.** If `T` is approximated by operators `R = 1 + ε T + o(ε)` that
have at most one eigenvalue above the odd states, then `T` has the same property. -/
theorem passage {T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)} (hTs : Sym T) {W Wo : Submodule ℝ (κ → ℝ)}
    (hTW : ∀ x ∈ W, T x ∈ W)
    (happ : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ R : (κ → ℝ) →ₗ[ℝ] (κ → ℝ),
      (∀ x : κ → ℝ, |x ⬝ᵥ R x - x ⬝ᵥ x - ε * (x ⬝ᵥ T x)| ≤ η * ε * (x ⬝ᵥ x)) ∧
      ∀ r : ℝ, (∀ b ∈ Wo, b ⬝ᵥ R b ≤ r * (b ⬝ᵥ b)) →
        ∃ G ∈ W, ∀ w ∈ W, G ⬝ᵥ w = 0 → w ⬝ᵥ R w ≤ r * (w ⬝ᵥ w))
    {t : ℝ} (ht : ∀ b ∈ Wo, b ⬝ᵥ T b ≤ t * (b ⬝ᵥ b)) :
    ∃ G ∈ W, ∀ w ∈ W, G ⬝ᵥ w = 0 → w ⬝ᵥ T w ≤ t * (w ⬝ᵥ w) := by
  classical
  by_cases hW : ∃ x ∈ W, x ≠ 0
  swap
  · push Not at hW
    exact ⟨0, W.zero_mem, fun w hw _ => by rw [hW w hw]; simp⟩
  obtain ⟨G, hGW, hG0, l, hGl, htop⟩ := exists_top_on T hTs W hTW hW
  refine ⟨G, hGW, fun w hw hGw => ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  let Z : Submodule ℝ (κ → ℝ) :=
    { carrier := {x | x ∈ W ∧ G ⬝ᵥ x = 0}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨W.add_mem ha hb, by rw [dotProduct_add, ha', hb', add_zero]⟩
      zero_mem' := ⟨W.zero_mem, dotProduct_zero _⟩
      smul_mem' := by
        rintro c x ⟨hx, hx'⟩
        exact ⟨W.smul_mem c hx, by rw [dotProduct_smul, hx', smul_zero]⟩ }
  obtain ⟨ψ, ⟨hψW, hψG⟩, hψ0, t', hψt, hψtop⟩ := exists_top_on T hTs Z (by
    rintro y ⟨hy, hy'⟩
    exact ⟨hTW y hy, by rw [hTs, hGl, smul_dotProduct, hy', smul_zero]⟩) ⟨w, ⟨hw, hGw⟩, hw0⟩
  refine (hψtop w ⟨hw, hGw⟩).trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg w))
  by_contra htt'
  push Not at htt'
  have hψψ := dot_self_pos hψ0
  have hGG := dot_self_pos hG0
  have ht'l : t' ≤ l := by
    have h1 := htop ψ hψW
    rw [hψt, dotProduct_smul, smul_eq_mul] at h1
    exact le_of_mul_le_mul_right h1 hψψ
  -- choose the step
  obtain ⟨ε, hε, R, hR, hsec⟩ := happ ((t' - t) / 4) (by linarith)
  obtain ⟨Gε, _, hGε⟩ := hsec (1 + ε * t + (t' - t) / 4 * ε) (by
    intro b hb
    have h1 := (abs_le.mp (hR b)).2
    have h2 := mul_le_mul_of_nonneg_left (ht b hb) hε.le
    nlinarith)
  -- a combination of `G` and `ψ` orthogonal to `Gε`
  obtain ⟨a, b, hab, hv⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Gε ⬝ᵥ (a • G + b • ψ) = 0 := by
    by_cases h : Gε ⬝ᵥ ψ = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h]⟩
    · refine ⟨Gε ⬝ᵥ ψ, -(Gε ⬝ᵥ G), Or.inl h, ?_⟩
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  set v := a • G + b • ψ with hvdef
  have hvW : v ∈ W := W.add_mem (W.smul_mem _ hGW) (W.smul_mem _ hψW)
  have hψG' : ψ ⬝ᵥ G = 0 := by rw [dotProduct_comm]; exact hψG
  have hvv : v ⬝ᵥ v = a ^ 2 * (G ⬝ᵥ G) + b ^ 2 * (ψ ⬝ᵥ ψ) := by
    simp only [hvdef, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hψG, hψG']
    ring
  have hvpos : 0 < v ⬝ᵥ v := by
    rw [hvv]
    rcases hab with h | h
    · have : 0 < a ^ 2 := by positivity
      have h2 : 0 ≤ b ^ 2 * (ψ ⬝ᵥ ψ) := mul_nonneg (sq_nonneg _) hψψ.le
      nlinarith [mul_pos this hGG]
    · have : 0 < b ^ 2 := by positivity
      have h2 : 0 ≤ a ^ 2 * (G ⬝ᵥ G) := mul_nonneg (sq_nonneg _) hGG.le
      nlinarith [mul_pos this hψψ]
  have hvT : t' * (v ⬝ᵥ v) ≤ v ⬝ᵥ T v := by
    have h1 : v ⬝ᵥ T v = l * (a ^ 2 * (G ⬝ᵥ G)) + t' * (b ^ 2 * (ψ ⬝ᵥ ψ)) := by
      simp only [hvdef, map_add, map_smul, hGl, hψt, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hψG, hψG']
      ring
    rw [h1, hvv]
    have h2 : t' * (a ^ 2 * (G ⬝ᵥ G)) ≤ l * (a ^ 2 * (G ⬝ᵥ G)) :=
      mul_le_mul_of_nonneg_right ht'l (mul_nonneg (sq_nonneg _) hGG.le)
    linarith
  have h1 := hGε v hvW hv
  have h2 := (abs_le.mp (hR v)).1
  have h3 := mul_le_mul_of_nonneg_left hvT hε.le
  have h4 : ε * (t' - t) * (v ⬝ᵥ v) ≤ (t' - t) / 2 * ε * (v ⬝ᵥ v) := by nlinarith
  have h5 : 0 < ε * (t' - t) * (v ⬝ᵥ v) := mul_pos (mul_pos hε (by linarith)) hvpos
  nlinarith

end FirstTriplet
