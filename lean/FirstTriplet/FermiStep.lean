import FirstTriplet.Abstract
import FirstTriplet.FermiForms
import FirstTriplet.Walk

/-!
# The second level of a fermionic generator

A generator is a sum of terms `a.1`, each of which is the first Taylor coefficient of a gate
`1 + ε a.1 + ε² a.2` that preserves the class `LYf` (`Fine`).  The palindromic product of the gates
satisfies the hypotheses of the abstract theorem (`fermi_setting`), and the passage to the generator
gives `fermi_second_level`: at most one eigenvalue lies above the states that are odd under the
flip.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex ComplexConjugate

namespace FirstTriplet

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The gate `1 + ε a.1 + ε² a.2`. -/
def gt (ε : ℝ) (a : Op ι × Op ι) : Op ι := LinearMap.id + ε • a.1 + ε ^ 2 • a.2

lemma gt_apply (ε : ℝ) (a : Op ι × Op ι) (x : Finset ι → ℝ) :
    gt ε a x = x + ε • a.1 x + ε ^ 2 • a.2 x := rfl

/-- The product of the gates in a list. -/
def qwalk (ε : ℝ) : List (Op ι × Op ι) → Op ι
  | [] => LinearMap.id
  | a :: L => gt ε a ∘ₗ qwalk ε L

lemma qwalk_nil (ε : ℝ) (x : Finset ι → ℝ) : qwalk ε [] x = x := rfl

lemma qwalk_cons (ε : ℝ) (a : Op ι × Op ι) (L : List (Op ι × Op ι)) (x : Finset ι → ℝ) :
    qwalk ε (a :: L) x = gt ε a (qwalk ε L x) := rfl

lemma qwalk_append (ε : ℝ) (L M : List (Op ι × Op ι)) (x : Finset ι → ℝ) :
    qwalk ε (L ++ M) x = qwalk ε L (qwalk ε M x) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.cons_append, qwalk_cons, qwalk_cons, ih]

/-- At the step `ε` the gate preserves the class `LYf` and is injective. -/
def Keeps (ε : ℝ) (a : Op ι × Op ι) : Prop :=
  (∀ x y, LYf (cst x y) → LYf (cst (gt ε a x) (gt ε a y))) ∧ ∀ x, gt ε a x = 0 → x = 0

/-- Terms that are allowed in a generator. -/
structure Fine (C : Finset ι) (Λ : Finset ι → Prop) (a : Op ι × Op ι) : Prop where
  sym1 : Sym a.1
  sym2 : Sym a.2
  flip1 : ∀ ψ, a.1 (flipF C ψ) = flipF C (a.1 ψ)
  flip2 : ∀ ψ, a.2 (flipF C ψ) = flipF C (a.2 ψ)
  sec1 : ∀ x ∈ supp Λ, a.1 x ∈ supp Λ
  sec2 : ∀ x ∈ supp Λ, a.2 x ∈ supp Λ
  keeps : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → Keeps ε a

variable {C : Finset ι} {Λ : Finset ι → Prop}

lemma gt_sym {a : Op ι × Op ι} (h : Fine C Λ a) (ε : ℝ) : Sym (gt ε a) := by
  intro x y
  rw [gt_apply, gt_apply]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct]
  rw [h.sym1 x y, h.sym2 x y]

lemma qwalk_flip {L : List (Op ι × Op ι)} (hL : ∀ a ∈ L, Fine C Λ a) (ε : ℝ) (ψ : Finset ι → ℝ) :
    qwalk ε L (flipF C ψ) = flipF C (qwalk ε L ψ) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h := hL a List.mem_cons_self
    rw [qwalk_cons, qwalk_cons, ih fun b hb => hL b (List.mem_cons_of_mem _ hb), gt_apply, gt_apply,
      h.flip1, h.flip2, map_add, map_add, map_smul, map_smul]

lemma qwalk_sec {L : List (Op ι × Op ι)} (hL : ∀ a ∈ L, Fine C Λ a) (ε : ℝ) {x : Finset ι → ℝ}
    (hx : x ∈ supp Λ) : qwalk ε L x ∈ supp Λ := by
  induction L with
  | nil => exact hx
  | cons a L ih =>
    have h := hL a List.mem_cons_self
    have h1 := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rw [qwalk_cons, gt_apply]
    exact (supp Λ).add_mem ((supp Λ).add_mem h1 ((supp Λ).smul_mem _ (h.sec1 _ h1)))
      ((supp Λ).smul_mem _ (h.sec2 _ h1))

lemma qwalk_adj {L : List (Op ι × Op ι)} (hL : ∀ a ∈ L, Fine C Λ a) (ε : ℝ)
    (x y : Finset ι → ℝ) : x ⬝ᵥ qwalk ε L y = qwalk ε L.reverse x ⬝ᵥ y := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    rw [qwalk_cons, gt_sym (hL a List.mem_cons_self), ih fun b hb => hL b (List.mem_cons_of_mem _ hb),
      List.reverse_cons, qwalk_append]
    rfl

lemma qwalk_keeps {L : List (Op ι × Op ι)} {ε : ℝ} (hL : ∀ a ∈ L, Keeps ε a) :
    (∀ x y, LYf (cst x y) → LYf (cst (qwalk ε L x) (qwalk ε L y))) ∧
      ∀ x, qwalk ε L x = 0 → x = 0 := by
  induction L with
  | nil => exact ⟨fun _ _ h => h, fun _ h => h⟩
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    obtain ⟨h3, h4⟩ := hL a List.mem_cons_self
    exact ⟨fun x y h => h3 _ _ (h1 _ _ h), fun x h => h2 _ (h4 _ h)⟩

lemma exists_threshold {L : List (Op ι × Op ι)} (hL : ∀ a ∈ L, Fine C Λ a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ a ∈ L, Keeps ε a := by
  induction L with
  | nil => exact ⟨1, one_pos, fun _ _ _ a ha => by simp at ha⟩
  | cons a L ih =>
    obtain ⟨e₁, h1, h2⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    obtain ⟨e₂, h3, h4⟩ := (hL a List.mem_cons_self).keeps
    refine ⟨min e₁ e₂, lt_min h1 h3, fun ε h0 hε b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h4 ε h0 (hε.trans (min_le_right _ _))
    · exact h2 ε h0 (hε.trans (min_le_left _ _)) b hb

/-- The palindromic step. -/
def qstep (ε : ℝ) (L : List (Op ι × Op ι)) : Op ι := qwalk ε (L.reverse ++ L)

lemma fine_double {L : List (Op ι × Op ι)} {P : Op ι × Op ι → Prop} (hL : ∀ a ∈ L, P a) :
    ∀ a ∈ L.reverse ++ L, P a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hL a (List.mem_reverse.mp h)
  · exact hL a h

lemma qstep_sym {L : List (Op ι × Op ι)} (hL : ∀ a ∈ L, Fine C Λ a) (ε : ℝ) :
    Sym (qstep ε L) := by
  intro x y
  unfold qstep
  rw [qwalk_adj (fine_double hL), List.reverse_append, List.reverse_reverse]

lemma qstep_pos {L : List (Op ι × Op ι)} (hL : ∀ a ∈ L, Fine C Λ a) {ε : ℝ}
    (hk : ∀ a ∈ L, Keeps ε a) {x : Finset ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ qstep ε L x := by
  have hL' : ∀ a ∈ L.reverse, Fine C Λ a := fun a ha => hL a (List.mem_reverse.mp ha)
  unfold qstep
  rw [qwalk_append, qwalk_adj hL', List.reverse_reverse]
  exact dot_self_pos fun h => hx ((qwalk_keeps hk).2 x h)

/-! ### Expansion in the step -/

lemma qwalk_expand (L : List (Op ι × Op ι)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    ∀ x : Finset ι → ℝ, ‖qwalk ε L x - x - ε • (L.map Prod.fst).sum x‖ ≤ C * ε ^ 2 * ‖x‖ := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun ε _ _ x => by simp [qwalk_nil]⟩
  | cons a L ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨M, hM, hM'⟩ := exists_bound a.1
    obtain ⟨M₂, hM₂, hM₂'⟩ := exists_bound a.2
    obtain ⟨N, hN, hN'⟩ := exists_bound (L.map Prod.fst).sum
    refine ⟨C + M * N + M * C + M₂ * (1 + N + C), by positivity, fun ε h0 h1 x => ?_⟩
    set y := qwalk ε L x with hy
    set r := y - x - ε • (L.map Prod.fst).sum x with hr
    have hyx : y - x = ε • (L.map Prod.fst).sum x + r := by rw [hr]; abel
    have e : qwalk ε (a :: L) x - x - ε • ((a :: L).map Prod.fst).sum x
        = r + ε • a.1 (y - x) + ε ^ 2 • a.2 y := by
      rw [qwalk_cons, ← hy, gt_apply, List.map_cons, List.sum_cons, LinearMap.add_apply, smul_add,
        map_sub, smul_sub, hr]
      abel
    rw [e]
    have hxn := norm_nonneg x
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    have hε2' : 0 ≤ ε ^ 2 := by positivity
    have k1 : ‖r‖ ≤ C * ε ^ 2 * ‖x‖ := h ε h0 h1 x
    have k2 : ‖y - x‖ ≤ ε * (N * ‖x‖) + C * ε ^ 2 * ‖x‖ := by
      rw [hyx]
      refine (norm_add_le _ _).trans (add_le_add ?_ k1)
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hN' x) h0
    have k3 : ‖ε • a.1 (y - x)‖ ≤ ε * (M * (ε * (N * ‖x‖) + C * ε ^ 2 * ‖x‖)) := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left ((hM' _).trans (mul_le_mul_of_nonneg_left k2 hM)) h0
    have k5 : ‖y‖ ≤ (1 + N + C) * ‖x‖ := by
      have e1 : y = x + (y - x) := by abel
      have e2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        calc ‖y‖ = ‖x + (y - x)‖ := by rw [← e1]
          _ ≤ _ := norm_add_le _ _
      have e3 : ε * (N * ‖x‖) ≤ 1 * (N * ‖x‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have e4 : C * ε ^ 2 * ‖x‖ ≤ C * 1 * ‖x‖ := by gcongr
      nlinarith
    have k6 : ‖ε ^ 2 • a.2 y‖ ≤ ε ^ 2 * (M₂ * ((1 + N + C) * ‖x‖)) := by
      rw [norm_smul, Real.norm_of_nonneg hε2']
      exact mul_le_mul_of_nonneg_left ((hM₂' _).trans (mul_le_mul_of_nonneg_left k5 hM₂)) hε2'
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add k1 k3))
      k6).trans ?_)
    have k4 : ε * (M * (C * ε ^ 2 * ‖x‖)) ≤ 1 * (M * (C * ε ^ 2 * ‖x‖)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith

lemma qstep_expand (L : List (Op ι × Op ι)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    ∀ x : Finset ι → ℝ, |x ⬝ᵥ qstep ε L x - x ⬝ᵥ x - 2 * ε * (x ⬝ᵥ (L.map Prod.fst).sum x)|
      ≤ C * ε ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨C, hC, h⟩ := qwalk_expand (L.reverse ++ L)
  refine ⟨Fintype.card (Finset ι) * C, by positivity, fun ε h0 h1 x => ?_⟩
  set r := qstep ε L x - x - ε • ((L.reverse ++ L).map Prod.fst).sum x with hr
  have hs : ((L.reverse ++ L).map Prod.fst).sum
      = (L.map Prod.fst).sum + (L.map Prod.fst).sum := by
    rw [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
  have e : x ⬝ᵥ qstep ε L x - x ⬝ᵥ x - 2 * ε * (x ⬝ᵥ (L.map Prod.fst).sum x) = x ⬝ᵥ r := by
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
    _ ≤ ∑ _S : Finset ι, ‖x‖ * ‖r‖ := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm x S) (norm_le_pi_norm r S) (abs_nonneg _) (norm_nonneg _)
    _ = Fintype.card (Finset ι) * (‖x‖ * ‖r‖) := by simp
    _ ≤ Fintype.card (Finset ι) * (‖x‖ * (C * ε ^ 2 * ‖x‖)) := by gcongr
    _ = Fintype.card (Finset ι) * C * ε ^ 2 * ‖x‖ ^ 2 := by ring
    _ ≤ Fintype.card (Finset ι) * C * ε ^ 2 * (x ⬝ᵥ x) := by gcongr

/-! ### Even and odd states -/

/-- States in the sector `Λ` that are even under the flip. -/
def evenS (C : Finset ι) (Λ : Finset ι → Prop) : Submodule ℝ (Finset ι → ℝ) where
  carrier := {x | x ∈ supp Λ ∧ flipF C x = x}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨(supp Λ).add_mem ha hb, by rw [map_add, ha', hb']⟩
  zero_mem' := ⟨(supp Λ).zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨(supp Λ).smul_mem c hx, by rw [map_smul, hx']⟩

/-- States in the sector `Λ` that are odd under the flip. -/
def oddS (C : Finset ι) (Λ : Finset ι → Prop) : Submodule ℝ (Finset ι → ℝ) where
  carrier := {x | x ∈ supp Λ ∧ flipF C x = -x}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨(supp Λ).add_mem ha hb, by rw [map_add, ha', hb']; abel⟩
  zero_mem' := ⟨(supp Λ).zero_mem, by rw [map_zero, neg_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨(supp Λ).smul_mem c hx, by rw [map_smul, hx', smul_neg]⟩

lemma flipF_mem (hΛc : ∀ S, Λ Sᶜ ↔ Λ S) {x : Finset ι → ℝ} (hx : x ∈ supp Λ) :
    flipF C x ∈ supp Λ := by
  rw [mem_supp] at hx ⊢
  intro S hS
  rw [flipF_apply, hx Sᶜ fun h => hS ((hΛc S).mp h), mul_zero]

/-- The index set of the quadratic forms. -/
abbrev Test (C : Finset ι) : Type _ :=
  {j : (Finset ι → ℝ) × ι × (ι → ℂ) // Match C j.1 ∧ ∀ k, ‖j.2.2 k‖ = 1}

lemma toC_vac : toC (vac ℝ : Finset ι → ℝ) = vac ℂ := by
  ext S; simp only [toC, vac_apply]; split_ifs <;> simp

/-- The palindromic step satisfies the hypotheses of the abstract theorem. -/
theorem fermi_setting (hC : 2 * C.card = Fintype.card ι) (hΛ0 : Λ ∅) (hΛc : ∀ S, Λ Sᶜ ↔ Λ S)
    (hΛb : ∀ S, Λ S → (S ∩ C).card = (S \ C).card) {L : List (Op ι × Op ι)}
    (hL : ∀ a ∈ L, Fine C Λ a) {ε : ℝ} (hk : ∀ a ∈ L, Keeps ε a) :
    Setting (qstep ε L) (supp Λ) (evenS C Λ) (oddS C Λ) (fun x y => LYf (cst x y)) (vac ℝ)
      (Test C) (fun j => aForm j.1.1 j.1.2.1 j.1.2.2) (fun j => bForm j.1.1 j.1.2.1 j.1.2.2) := by
  have hF : ∀ x, qstep ε L (flipF C x) = flipF C (qstep ε L x) := qwalk_flip (fine_double hL) ε
  have hS : ∀ x ∈ supp Λ, qstep ε L x ∈ supp Λ := fun x hx => qwalk_sec (fine_double hL) ε hx
  have hvac : ∀ x : Finset ι → ℝ, (vac ℝ : Finset ι → ℝ) ⬝ᵥ x = x ∅ := by
    intro x; unfold vac; rw [single_dotProduct, one_mul]
  constructor
  case sym => exact qstep_sym hL ε
  case pos => exact fun x _ hx => qstep_pos hL hk hx
  case mapsW => exact hS
  case mapsE => exact fun x hx => ⟨hS x hx.1, by rw [← hF, hx.2]⟩
  case mapsO => exact fun x hx => ⟨hS x hx.1, by rw [← hF, hx.2, map_neg]⟩
  case leE => exact fun x hx => hx.1
  case leO => exact fun x hx => hx.1
  case split =>
    intro x hx
    have hFx := flipF_mem (C := C) hΛc hx
    refine ⟨(1 / 2 : ℝ) • (x + flipF C x), ⟨(supp Λ).smul_mem _ ((supp Λ).add_mem hx hFx), ?_⟩,
      (1 / 2 : ℝ) • (x - flipF C x), ⟨(supp Λ).smul_mem _ ((supp Λ).sub_mem hx hFx), ?_⟩, ?_⟩
    · rw [map_smul, map_add, flipF_flipF hC, add_comm]
    · rw [map_smul, map_sub, flipF_flipF hC, ← smul_neg, neg_sub]
    · module
  case orth =>
    intro a ha b hb
    have h1 : a ⬝ᵥ flipF C b = flipF C a ⬝ᵥ b := dot_flipF hC a b
    rw [ha.2, hb.2, dotProduct_neg] at h1
    linarith
  case step => exact fun x y h => (qwalk_keeps (fine_double hk)).1 x y h
  case refW =>
    rw [mem_supp]; intro S hS
    rw [vac_apply, ite_eq_right]
    rintro rfl; exact hS hΛ0
  case nearRe =>
    intro q _
    obtain ⟨τ₀, h1, h2⟩ := LYf.near (toC q)
    refine ⟨τ₀, h1, fun τ hτ => ?_⟩
    have h3 := h2 (τ : ℂ) (by rw [norm_real]; exact hτ)
    have e : cst (vac ℝ + τ • q) 0 = vac ℂ + (τ : ℂ) • toC q := by
      rw [← toC_vac]; ext S; simp [cst, toC]
    rw [e]; exact h3
  case nearIm =>
    intro q _
    obtain ⟨τ₀, h1, h2⟩ := LYf.near (toC q)
    refine ⟨τ₀, h1, fun τ hτ => ?_⟩
    have h3 := h2 (I * τ) (by rw [norm_mul, norm_I, one_mul, norm_real]; exact hτ)
    have e : cst (vac ℝ) (τ • q) = vac ℂ + (I * τ : ℂ) • toC q := by
      rw [← toC_vac]; ext S; simp [cst, toC, mul_assoc]
    rw [e]; exact h3
  case nonneg =>
    intro x y h j
    have h1 := norm_bForm_le j.2.1 h j.1.2.1 j.2.2
    unfold dform
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  case mirror =>
    intro j
    obtain ⟨⟨φ, i, z⟩, hφ, hz⟩ := j
    obtain ⟨c, hc, hcφ⟩ := hφ.flip
    have hz' : ∀ k, ‖conj (z k)‖ = 1 := fun k => by rw [RCLike.norm_conj]; exact hz k
    refine ⟨⟨⟨φ, i, fun k => conj (z k)⟩, hφ, hz'⟩, fun x hx y hy => ?_⟩
    have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
    have key : ∀ w : ι → ℂ, (∀ k, ‖w k‖ = 1) →
        normSq (bForm φ i w x + I * bForm φ i w y)
          = normSq (aForm φ i w x - I * aForm φ i w y) := by
      intro w hw
      rw [bForm_eq hc hcφ hx.2 i hw, bForm_eq hc hcφ hy.2 i hw]
      have e1 : (c : ℂ) * ((∏ k ∈ univ.erase i, w k) * conj (aForm φ i w x))
          + I * (c * ((∏ k ∈ univ.erase i, w k) * conj (aForm φ i w y)))
          = c * (∏ k ∈ univ.erase i, w k) * conj (aForm φ i w x - I * aForm φ i w y) := by
        rw [map_sub, map_mul, conj_I]; ring
      have e2 : normSq (∏ k ∈ univ.erase i, w k) = 1 := by
        rw [normSq_eq_norm_sq, norm_prod, prod_eq_one fun k _ => hw k]; norm_num
      rw [e1, normSq_mul, normSq_mul, normSq_conj, e2, normSq_ofReal, hc]; ring
    change dform (aForm φ i _) (bForm φ i _) x y = -dform (aForm φ i z) (bForm φ i z) x y
    unfold dform
    rw [key _ hz', key _ hz, aForm_conj, aForm_conj]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, conj_re,
      conj_im]
    ring
  case bound =>
    refine ⟨1, fun x hx h s => ?_⟩
    rw [hvac, one_mul]
    by_cases hs : Λ s
    · obtain ⟨φ, hφ, h1⟩ := exists_match hC (hΛb s hs)
      have h2 := ly_wt hφ h
      rw [map_zero] at h2
      have h3 := h2.abs_le s
      rwa [wt_apply, wt_apply, abs_mul, abs_mul, h1, hφ.one, abs_one, one_mul, one_mul] at h3
    · rw [mem_supp.mp hx s hs, abs_zero]; exact abs_nonneg _
  case rigid =>
    intro G hG x hx hG0 _ h
    rw [hvac] at hG0
    refine ⟨x ∅ / G ∅, ?_⟩
    ext S
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hS : Λ S
    · obtain ⟨φ, hφ, h1⟩ := exists_match hC (hΛb S hS)
      have h2 := wt_rigid hφ hG.2 hx.2 hG0 (fun i z hz => h ⟨⟨φ, i, z⟩, hφ, hz⟩) S
      have h3 : φ S ≠ 0 := fun h' => by rw [h', abs_zero] at h1; norm_num at h1
      apply mul_left_cancel₀ h3
      rw [h2]; ring
    · rw [mem_supp.mp hx.1 S hS, mem_supp.mp hG.1 S hS, mul_zero]

/-- **Second level theorem for fermions.** If the generator is a sum of allowed terms and all
states that are odd under the flip satisfy `b · T b ≤ t (b · b)`, then the same bound holds on the
orthogonal complement of a single state. -/
theorem fermi_second_level (hC : 2 * C.card = Fintype.card ι) (hΛ0 : Λ ∅) (hΛc : ∀ S, Λ Sᶜ ↔ Λ S)
    (hΛb : ∀ S, Λ S → (S ∩ C).card = (S \ C).card) {L : List (Op ι × Op ι)}
    (hL : ∀ a ∈ L, Fine C Λ a) {t : ℝ}
    (ht : ∀ b ∈ oddS C Λ, b ⬝ᵥ (L.map Prod.fst).sum b ≤ t * (b ⬝ᵥ b)) :
    ∃ G ∈ supp Λ, ∀ w ∈ supp Λ, G ⬝ᵥ w = 0 → w ⬝ᵥ (L.map Prod.fst).sum w ≤ t * (w ⬝ᵥ w) := by
  set T := (L.map Prod.fst).sum with hT
  have hTs : Sym T := by
    intro x y
    rw [hT]
    clear hT T ht
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.add_apply, dotProduct_add,
        add_dotProduct, (hL a List.mem_cons_self).sym1 x y,
        ih fun b hb => hL b (List.mem_cons_of_mem _ hb)]
  have hTW : ∀ x ∈ supp Λ, T x ∈ supp Λ := by
    intro x hx
    rw [hT]
    clear hT T ht hTs
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply]
      exact (supp Λ).add_mem ((hL a List.mem_cons_self).sec1 x hx)
        (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))
  have h2 : ∀ x : Finset ι → ℝ, x ⬝ᵥ ((2 : ℝ) • T) x = 2 * (x ⬝ᵥ T x) := fun x => by
    rw [LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
  obtain ⟨G, hG, hG'⟩ := passage (T := (2 : ℝ) • T) (W := supp Λ) (Wo := oddS C Λ) (t := 2 * t)
    (by
      intro x y
      rw [LinearMap.smul_apply, LinearMap.smul_apply, dotProduct_smul, smul_dotProduct, hTs])
    (fun x hx => (supp Λ).smul_mem _ (hTW x hx))
    (by
      intro η hη
      obtain ⟨e₀, he₀, hke⟩ := exists_threshold hL
      obtain ⟨K, hK, hexp⟩ := qstep_expand L
      set ε := min e₀ (min 1 (η / (K + 1))) with hε
      have hK1 : 0 < K + 1 := by linarith
      have hε0 : 0 < ε := lt_min he₀ (lt_min one_pos (div_pos hη hK1))
      have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hε2 : ε ≤ η / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨ε, hε0, qstep ε L, fun x => ?_, fun r hr => ?_⟩
      · rw [h2]
        have h3 := hexp ε hε0.le hε1 x
        have h4 : K * ε ^ 2 * (x ⬝ᵥ x) ≤ η * ε * (x ⬝ᵥ x) := by
          refine mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg x)
          have h5 : (K + 1) * ε ≤ η := by
            rw [le_div_iff₀ hK1] at hε2; linarith
          nlinarith
        have h6 : x ⬝ᵥ qstep ε L x - x ⬝ᵥ x - ε * (2 * (x ⬝ᵥ T x))
            = x ⬝ᵥ qstep ε L x - x ⬝ᵥ x - 2 * ε * (x ⬝ᵥ T x) := by ring
        rw [h6]; exact h3.trans h4
      · exact second_level (fermi_setting hC hΛ0 hΛc hΛb hL
          (hke ε hε0.le (min_le_left _ _))) hr)
    (fun b hb => by rw [h2]; linarith [ht b hb])
  refine ⟨G, hG, fun w hw hGw => ?_⟩
  have := hG' w hw hGw
  rw [h2] at this
  linarith

end FirstTriplet
