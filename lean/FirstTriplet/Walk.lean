import FirstTriplet.Bonds

/-!
# From small steps to the generator

For a list `L` of admissible operators and a small step `ε` let
`walk ε L = ∏ (1 + ε a)`.  The palindromic product `walk ε (L.reverse ++ L)` satisfies all
hypotheses of the core theorem.  Letting `ε → 0` transfers the conclusion to the sum
`T = L.sum`.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Endomorphisms of the space of states. -/
abbrev Op (V : Type*) := (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ)

/-- The product of the steps `1 + ε a` over a list. -/
noncomputable def walk (ε : ℝ) : List (Op V) → Op V
  | [] => LinearMap.id
  | a :: L => (LinearMap.id + ε • a) ∘ₗ walk ε L

lemma walk_nil (ε : ℝ) (x : Finset V → ℝ) : walk ε [] x = x := rfl

lemma walk_cons (ε : ℝ) (a : Op V) (L : List (Op V)) (x : Finset V → ℝ) :
    walk ε (a :: L) x = walk ε L x + ε • a (walk ε L x) := rfl

lemma walk_append (ε : ℝ) (L M : List (Op V)) (x : Finset V → ℝ) :
    walk ε (L ++ M) x = walk ε L (walk ε M x) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.cons_append, walk_cons, walk_cons, ih]

variable {A : Finset V}

lemma walk_sec {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) (ε : ℝ) (k : ℕ) {x : Finset V → ℝ}
    (hx : x ∈ supp (Sector A k)) : walk ε L x ∈ supp (Sector A k) := by
  induction L with
  | nil => exact hx
  | cons a L ih =>
    have h1 := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rw [walk_cons]
    exact (supp _).add_mem h1 ((supp _).smul_mem _ ((hL a List.mem_cons_self).sec k _ h1))

lemma walk_flip {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) (ε : ℝ) (ψ : Finset V → ℝ) :
    walk ε L (flip ψ) = flip (walk ε L ψ) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [walk_cons, walk_cons, ih fun b hb => hL b (List.mem_cons_of_mem _ hb),
      (hL a List.mem_cons_self).flip, flip_add, flip_smul]

lemma walk_ly {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {ε : ℝ} (hε : 0 ≤ ε)
    {ψ₁ ψ₂ : Finset V → ℝ} (h : LY ψ₁ ψ₂) : LY (walk ε L ψ₁) (walk ε L ψ₂) := by
  induction L with
  | nil => exact h
  | cons a L ih =>
    rw [walk_cons, walk_cons]
    exact (hL a List.mem_cons_self).ly ε hε _ _ (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))

lemma walk_pos {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {ε : ℝ} (hε : 0 ≤ ε)
    {x : Finset V → ℝ} (hx : ∀ S, 0 ≤ x S) : ∀ S, x S ≤ walk ε L x S := by
  induction L with
  | nil => intro S; exact le_rfl
  | cons a L ih =>
    intro S
    have h1 := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have h2 := (hL a List.mem_cons_self).pos _ (fun S => (hx S).trans (h1 S)) S
    rw [walk_cons]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h1 S, mul_nonneg hε h2]

/-- Every single step is visible in the product. -/
lemma walk_lower {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {ε : ℝ} (hε : 0 ≤ ε)
    {x : Finset V → ℝ} (hx : ∀ S, 0 ≤ x S) {a : Op V} (ha : a ∈ L) :
    ∀ S, x S + ε * a x S ≤ walk ε L x S := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    intro S
    have hL' : ∀ a ∈ L, Good A a := fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have hb := hL b List.mem_cons_self
    have h1 := walk_pos hL' hε hx
    rw [walk_cons]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have h2 := hb.pos (walk ε L x - x) (fun S => sub_nonneg.mpr (h1 S)) S
      rw [map_sub, Pi.sub_apply] at h2
      nlinarith [h1 S, mul_nonneg hε h2]
    · have h2 := ih hL' ha' S
      have h3 := hb.pos _ (fun S => (hx S).trans (h1 S)) S
      nlinarith [mul_nonneg hε h3]

lemma walk_adj {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) (ε : ℝ) (x y : Finset V → ℝ) :
    x ⬝ᵥ walk ε L y = walk ε L.reverse x ⬝ᵥ y := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    have hL' : ∀ a ∈ L, Good A a := fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rw [walk_cons, List.reverse_cons, walk_append, ← ih hL', walk_cons, walk_nil,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      (hL a List.mem_cons_self).sym]

lemma walk_norm {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Finset V → ℝ) : x ⬝ᵥ x ≤ walk ε L x ⬝ᵥ walk ε L x := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    have h1 := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have h2 := (hL a List.mem_cons_self).psd (walk ε L x)
    have h3 := dot_self_nonneg (a (walk ε L x))
    have h4 : a (walk ε L x) ⬝ᵥ walk ε L x = walk ε L x ⬝ᵥ a (walk ε L x) := dotProduct_comm _ _
    rw [walk_cons]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h4]
    nlinarith [mul_nonneg hε h2, mul_nonneg (mul_nonneg hε hε) h3]

/-- The palindromic step. -/
noncomputable def step (ε : ℝ) (L : List (Op V)) : Op V := walk ε (L.reverse ++ L)

lemma good_double {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) : ∀ a ∈ L.reverse ++ L, Good A a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hL a (List.mem_reverse.mp h)
  · exact hL a h

lemma step_sym {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) (ε : ℝ) : Sym (step ε L) := by
  intro x y
  unfold step
  rw [walk_adj (good_double hL), List.reverse_append, List.reverse_reverse]

lemma step_ge {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Finset V → ℝ) : x ⬝ᵥ x ≤ x ⬝ᵥ step ε L x := by
  have hL' : ∀ a ∈ L.reverse, Good A a := fun a ha => hL a (List.mem_reverse.mp ha)
  unfold step
  rw [walk_append, walk_adj hL', List.reverse_reverse]
  exact walk_norm hL hε x

/-! ### Expansion in the step -/

lemma exists_bound (a : Op V) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖a x‖ ≤ M * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap a‖, norm_nonneg _,
    fun x => (LinearMap.toContinuousLinearMap a).le_opNorm x⟩

lemma walk_expand (L : List (Op V)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    ∀ x : Finset V → ℝ, ‖walk ε L x - x - ε • L.sum x‖ ≤ C * ε ^ 2 * ‖x‖ := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun ε _ _ x => by simp [walk_nil]⟩
  | cons a L ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨M, hM, hM'⟩ := exists_bound a
    obtain ⟨N, hN, hN'⟩ := exists_bound L.sum
    refine ⟨C + M * N + M * C, by positivity, fun ε h0 h1 x => ?_⟩
    set r := walk ε L x - x - ε • L.sum x with hr
    have e : walk ε (a :: L) x - x - ε • (a :: L).sum x = r + ε • a (ε • L.sum x + r) := by
      have : ε • L.sum x + r = walk ε L x - x := by rw [hr]; abel
      rw [this, walk_cons, List.sum_cons, LinearMap.add_apply, smul_add, map_sub, smul_sub, hr]
      abel
    rw [e]
    have k1 : ‖r‖ ≤ C * ε ^ 2 * ‖x‖ := h ε h0 h1 x
    have k2 : ‖ε • L.sum x + r‖ ≤ ε * (N * ‖x‖) + C * ε ^ 2 * ‖x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ k1)
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hN' x) h0
    have k3 : ‖ε • a (ε • L.sum x + r)‖ ≤ ε * (M * (ε * (N * ‖x‖) + C * ε ^ 2 * ‖x‖)) := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left ((hM' _).trans (mul_le_mul_of_nonneg_left k2 hM)) h0
    refine (norm_add_le _ _).trans ((add_le_add k1 k3).trans ?_)
    have k4 : ε * (M * (C * ε ^ 2 * ‖x‖)) ≤ 1 * (M * (C * ε ^ 2 * ‖x‖)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith

/-- Quadratic form version of the expansion. -/
lemma step_expand (L : List (Op V)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    ∀ x : Finset V → ℝ,
      |x ⬝ᵥ step ε L x - x ⬝ᵥ x - 2 * ε * (x ⬝ᵥ L.sum x)| ≤ C * ε ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨C, hC, h⟩ := walk_expand (L.reverse ++ L)
  refine ⟨Fintype.card (Finset V) * C, by positivity, fun ε h0 h1 x => ?_⟩
  set r := step ε L x - x - ε • (L.reverse ++ L).sum x with hr
  have hs : (L.reverse ++ L).sum = L.sum + L.sum := by rw [List.sum_append, List.sum_reverse]
  have e : x ⬝ᵥ step ε L x - x ⬝ᵥ x - 2 * ε * (x ⬝ᵥ L.sum x) = x ⬝ᵥ r := by
    rw [hr, hs, LinearMap.add_apply, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_add, smul_eq_mul]
    ring
  have hxn : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
    have : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro S
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (sq_le_dot_self x S)
    calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := by gcongr
      _ = x ⬝ᵥ x := Real.sq_sqrt (dot_self_nonneg x)
  have hrn : ‖r‖ ≤ C * ε ^ 2 * ‖x‖ := h ε h0 h1 x
  rw [e]
  calc |x ⬝ᵥ r| ≤ ∑ S, |x S * r S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset V, ‖x‖ * ‖r‖ := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm x S) (norm_le_pi_norm r S) (abs_nonneg _) (norm_nonneg _)
    _ = Fintype.card (Finset V) * (‖x‖ * ‖r‖) := by simp
    _ ≤ Fintype.card (Finset V) * (‖x‖ * (C * ε ^ 2 * ‖x‖)) := by gcongr
    _ = Fintype.card (Finset V) * C * ε ^ 2 * ‖x‖ ^ 2 := by ring
    _ ≤ Fintype.card (Finset V) * C * ε ^ 2 * (x ⬝ᵥ x) := by gcongr

end FirstTriplet
