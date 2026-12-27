import FirstTriplet.Walk

/-!
# The core theorem for the generator

`T = L.sum` is a sum of admissible operators.  If `T` is irreducible in the balanced sector and
the Rayleigh quotient of every odd state is at most `t`, then the Rayleigh quotient of every state
orthogonal to the positive top eigenvector is at most `t`.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset V}

/-- Irreducibility of a list of admissible operators in the sector `k`. -/
def Irr (A : Finset V) (k : ℕ) (L : List (Op V)) : Prop :=
  ∀ x ∈ supp (Sector A k), (∀ S, 0 ≤ x S) →
    (∀ S, Sector A k S → x S = 0 → ∀ a ∈ L, a x S = 0) → ∀ S, Sector A k S → x S = 0 → x = 0

lemma sum_sym {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) : Sym L.sum := by
  induction L with
  | nil => intro x y; simp
  | cons a L ih =>
    intro x y
    have h1 := ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)) x y
    rw [List.sum_cons, LinearMap.add_apply, LinearMap.add_apply, dotProduct_add, add_dotProduct,
      h1, (hL a List.mem_cons_self).sym]

lemma sum_sec {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) (k : ℕ) {x : Finset V → ℝ}
    (hx : x ∈ supp (Sector A k)) : L.sum x ∈ supp (Sector A k) := by
  induction L with
  | nil => exact (supp _).zero_mem
  | cons a L ih =>
    rw [List.sum_cons, LinearMap.add_apply]
    exact (supp _).add_mem ((hL a List.mem_cons_self).sec k x hx)
      (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))

lemma sum_flip {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) (ψ : Finset V → ℝ) :
    L.sum (flip ψ) = flip (L.sum ψ) := by
  induction L with
  | nil => ext S; simp [flip]
  | cons a L ih =>
    rw [List.sum_cons, LinearMap.add_apply, LinearMap.add_apply,
      (hL a List.mem_cons_self).flip, ih fun b hb => hL b (List.mem_cons_of_mem _ hb), flip_add]

lemma sum_pos {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {x : Finset V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (S : Finset V) :
    0 ≤ L.sum x S ∧ (L.sum x S = 0 → ∀ a ∈ L, a x S = 0) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have h3 := (hL a List.mem_cons_self).pos x hx S
    rw [List.sum_cons, LinearMap.add_apply, Pi.add_apply]
    refine ⟨add_nonneg h3 h1, fun h b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · linarith
    · exact h2 (by linarith) b hb

/-- Perron–Frobenius for the generator. -/
theorem pf_sum {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {k : ℕ} (hk : ∃ S, Sector A k S)
    (hirr : Irr A k L) :
    ∃ G ∈ supp (Sector A k), (∀ S, Sector A k S → 0 < G S) ∧ ∃ l : ℝ, L.sum G = l • G ∧
      (∀ y ∈ supp (Sector A k), y ⬝ᵥ L.sum y ≤ l * (y ⬝ᵥ y)) ∧
      ∀ y ∈ supp (Sector A k), L.sum y = l • y → ∃ c : ℝ, y = c • G := by
  refine perron_frobenius L.sum (sum_sym hL) (Sector A k) (fun x hx => sum_sec hL k hx) hk
    (fun x hx S => (sum_pos hL hx S).1) ?_
  intro x hx hx0 μ hμ S hS hxS
  refine hirr x hx hx0 (fun S' _ hxS' => ?_) S hS hxS
  refine (sum_pos hL hx0 S').2 ?_
  rw [hμ, Pi.smul_apply, hxS', smul_zero]

/-- Perron–Frobenius for the palindromic step. -/
theorem pf_step {L : List (Op V)} (hL : ∀ a ∈ L, Good A a) {k : ℕ} (hk : ∃ S, Sector A k S)
    (hirr : Irr A k L) {ε : ℝ} (hε : 0 < ε) :
    ∃ G ∈ supp (Sector A k), (∀ S, Sector A k S → 0 < G S) ∧ ∃ l : ℝ, step ε L G = l • G ∧
      (∀ y ∈ supp (Sector A k), y ⬝ᵥ step ε L y ≤ l * (y ⬝ᵥ y)) ∧
      ∀ y ∈ supp (Sector A k), step ε L y = l • y → ∃ c : ℝ, y = c • G := by
  have hL' := good_double hL
  refine perron_frobenius (step ε L) (step_sym hL ε) (Sector A k)
    (fun x hx => walk_sec hL' ε k hx) hk
    (fun x hx S => (hx S).trans (walk_pos hL' hε.le hx S)) ?_
  intro x hx hx0 μ hμ S hS hxS
  refine hirr x hx hx0 (fun S' _ hxS' a ha => ?_) S hS hxS
  have h1 := walk_lower hL' hε.le hx0 (List.mem_append_right _ ha) S'
  have h2 : walk ε (L.reverse ++ L) x S' = 0 := by
    have : step ε L x S' = 0 := by rw [hμ, Pi.smul_apply, hxS', smul_zero]
    exact this
  have h3 := (hL a ha).pos x hx0 S'
  rw [h2, hxS', zero_add] at h1
  nlinarith

/-! ### The balanced sector -/

lemma sector_empty : Sector A A.card ∅ := by
  unfold Sector; rw [← Finset.bot_eq_empty, bot_symmDiff]

lemma sector_compl (hbal : 2 * A.card = Fintype.card V) {S : Finset V}
    (hS : Sector A A.card S) : Sector A A.card Sᶜ := by
  unfold Sector at hS ⊢
  have : Sᶜ ∆ A = (S ∆ A)ᶜ := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto
  rw [this, Finset.card_compl, hS]; omega

lemma sector_paired : Paired (Sector A A.card) := by
  intro S hS hne
  have h1 : (S ∆ A).card = (S \ A).card + (A \ S).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx hx' => by
      simp at hx hx'; exact hx.2 hx'.1
  have h2 : A.card = (A ∩ S).card + (A \ S).card := (Finset.card_inter_add_card_sdiff A S).symm
  have h3 : (S \ A).card = (A ∩ S).card := by unfold Sector at hS; omega
  have h4 : (S \ A).Nonempty ∧ (A ∩ S).Nonempty := by
    rw [← Finset.card_pos, ← Finset.card_pos, ← h3, and_self, Finset.card_pos]
    obtain ⟨x, hx⟩ := hne
    by_cases hxA : x ∈ A
    · rw [← Finset.card_pos, h3]
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hx⟩⟩
    · exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxA⟩⟩
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := h4
  rw [Finset.mem_sdiff] at hj
  rw [Finset.mem_inter] at hi
  refine ⟨i, hi.2, j, hj.1, fun h => hj.2 (h ▸ hi.1), fun T hiT hjT => ?_⟩
  unfold Sector
  rw [← tog_of_notMem hjT hiT, tog_symmDiff, card_tog]
  simp [Finset.mem_symmDiff, hi.1, hj.2, hiT, hjT]

/-- The positive top eigenvector is even. -/
lemma flip_eq_self (hbal : 2 * A.card = Fintype.card V) {G : Finset V → ℝ}
    (hpos : ∀ S, Sector A A.card S → 0 < G S) {c : ℝ} (h : flip G = c • G) : flip G = G := by
  have h0 : Sector A A.card (∅ : Finset V) := sector_empty
  have h1 : Sector A A.card (∅ᶜ : Finset V) := sector_compl hbal h0
  have e1 : G ∅ᶜ = c * G ∅ := congrFun h ∅
  have e2 : G ∅ᶜᶜ = c * G ∅ᶜ := congrFun h ∅ᶜ
  rw [compl_compl] at e2
  have p0 := hpos _ h0
  have p1 := hpos _ h1
  have hc : 0 < c := by
    by_contra hc
    push Not at hc
    nlinarith
  have hc1 : c = 1 := by
    have : c * c = 1 := by
      have : c * c * G ∅ = 1 * G ∅ := by rw [mul_assoc, ← e1, ← e2, one_mul]
      exact mul_right_cancel₀ p0.ne' this
    nlinarith
  rw [h, hc1, one_smul]

/-- **Core theorem for the generator.** -/
theorem generator_core (hbal : 2 * A.card = Fintype.card V) {L : List (Op V)}
    (hL : ∀ a ∈ L, Good A a) (hirr : Irr A A.card L) {G : Finset V → ℝ}
    (hGΛ : G ∈ supp (Sector A A.card)) (hGpos : ∀ S, Sector A A.card S → 0 < G S) {l : ℝ}
    (hGl : L.sum G = l • G) (htop : ∀ y ∈ supp (Sector A A.card), y ⬝ᵥ L.sum y ≤ l * (y ⬝ᵥ y))
    {t : ℝ} (hodd : ∀ φ ∈ supp (Sector A A.card), flip φ = -φ → φ ⬝ᵥ L.sum φ ≤ t * (φ ⬝ᵥ φ))
    {u : Finset V → ℝ} (hu : u ∈ supp (Sector A A.card)) (hGu : G ⬝ᵥ u = 0) :
    u ⬝ᵥ L.sum u ≤ t * (u ⬝ᵥ u) := by
  by_contra hcon
  push Not at hcon
  set Λ := Sector A A.card with hΛ
  set T := L.sum with hT
  have hTs : Sym T := sum_sym hL
  have hu0 : u ≠ 0 := by rintro rfl; simp at hcon
  have hTW : ∀ x ∈ orth Λ G, T x ∈ orth Λ G := by
    rintro x ⟨hx, hx'⟩
    refine ⟨sum_sec hL _ hx, ?_⟩
    rw [hTs, hGl, smul_dotProduct, hx', smul_zero]
  obtain ⟨ψ, hψW, hψ0, t', hψt, hψtop⟩ :=
    exists_top_on T hTs (orth Λ G) hTW ⟨u, ⟨hu, hGu⟩, hu0⟩
  have hψψ := dot_self_pos hψ0
  have htt' : t < t' := by
    have h1 := hψtop u ⟨hu, hGu⟩
    have h2 := dot_self_pos hu0
    by_contra h
    push Not at h
    nlinarith
  have ht'l : t' ≤ l := by
    have h1 := htop ψ hψW.1
    rw [hψt, dotProduct_smul, smul_eq_mul] at h1
    exact le_of_mul_le_mul_right h1 hψψ
  have h0 : Λ ∅ := sector_empty
  have hG0 : 0 < G ∅ := hGpos _ h0
  have hGne : G ≠ 0 := by rintro rfl; simp at hG0
  have hGG := dot_self_pos hGne
  obtain ⟨C, hC, hexp⟩ := step_expand L
  -- choice of the step
  set ε := min 1 ((t' - t) / (2 * (C + 1))) with hε
  have hd : 0 < t' - t := by linarith
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : C * ε < t' - t := by
    have h1 : ε ≤ (t' - t) / (2 * (C + 1)) := min_le_right _ _
    have h2 : C * ε ≤ C * ((t' - t) / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h1 hC
    have h3 : C * ((t' - t) / (2 * (C + 1))) < t' - t := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨Gε, hGεΛ, hGεpos, lε, hGεl, hGεtop, hGεuniq⟩ := pf_step hL ⟨∅, h0⟩ hirr hε0
  have hL' := good_double hL
  have hflip : flip Gε = Gε := by
    have h1 : flip Gε ∈ supp Λ := by
      intro S hS
      refine hGεΛ _ fun h => hS ?_
      have := sector_compl hbal h
      rwa [compl_compl] at this
    obtain ⟨c, hc⟩ := hGεuniq (flip Gε) h1 (by
      unfold step at hGεl ⊢; rw [walk_flip hL', hGεl, flip_smul])
    exact flip_eq_self hbal hGεpos hc
  have hGε0 := hGεpos _ h0
  -- the combination of `G` and `ψ` orthogonal to `Gε`
  have hGεG : 0 < Gε ⬝ᵥ G := by
    have h1 : Gε ∅ * G ∅ ≤ Gε ⬝ᵥ G := by
      refine Finset.single_le_sum (f := fun S => Gε S * G S) (fun S _ => ?_) (mem_univ ∅)
      by_cases hS : Λ S
      · exact mul_nonneg (hGεpos S hS).le (hGpos S hS).le
      · simp [hGΛ S hS]
    exact lt_of_lt_of_le (mul_pos hGε0 hG0) h1
  set α := Gε ⬝ᵥ ψ with hα
  set β := Gε ⬝ᵥ G with hβ
  set v := α • G - β • ψ with hv
  have hvΛ : v ∈ supp Λ := (supp Λ).sub_mem ((supp Λ).smul_mem _ hGΛ) ((supp Λ).smul_mem _ hψW.1)
  have hvort : Gε ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, ← hα, ← hβ, smul_eq_mul,
      smul_eq_mul]
    ring
  have hψG : ψ ⬝ᵥ G = 0 := by rw [dotProduct_comm]; exact hψW.2
  have hvv : v ⬝ᵥ v = α ^ 2 * (G ⬝ᵥ G) + β ^ 2 * (ψ ⬝ᵥ ψ) := by
    simp only [hv, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hψW.2, hψG]
    ring
  have hvvpos : 0 < v ⬝ᵥ v := by
    rw [hvv]
    have h1 : 0 < β ^ 2 * (ψ ⬝ᵥ ψ) := mul_pos (pow_pos hGεG 2) hψψ
    have h2 : 0 ≤ α ^ 2 * (G ⬝ᵥ G) := mul_nonneg (sq_nonneg _) hGG.le
    linarith
  have hvT : v ⬝ᵥ T v = α ^ 2 * (l * (G ⬝ᵥ G)) + β ^ 2 * (t' * (ψ ⬝ᵥ ψ)) := by
    have h1 : T v = (α * l) • G - (β * t') • ψ := by
      rw [hv, map_sub, map_smul, map_smul, hGl, hψt, smul_smul, smul_smul]
    rw [h1]
    simp only [hv, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hψW.2, hψG]
    ring
  have hvT' : t' * (v ⬝ᵥ v) ≤ v ⬝ᵥ T v := by
    rw [hvT, hvv]
    have h1 : t' * (α ^ 2 * (G ⬝ᵥ G)) ≤ l * (α ^ 2 * (G ⬝ᵥ G)) :=
      mul_le_mul_of_nonneg_right ht'l (mul_nonneg (sq_nonneg _) hGG.le)
    nlinarith
  -- apply the core theorem to the step
  have hcore := core (Λ := Λ) h0 (fun S hS => sector_compl hbal hS) sector_paired (step ε L)
    (step_sym hL ε) (step_ge hL hε0.le) (fun x hx => walk_sec hL' ε _ hx)
    (fun ψ => walk_flip hL' ε ψ) (fun ψ₁ ψ₂ h => walk_ly hL' hε0.le h) hGεΛ hflip hGε0.ne' hGεl
    hGεtop hGεuniq (r := 1 + 2 * ε * t + C * ε ^ 2) (by
      intro φ hφ hφo
      have h1 := (abs_le.mp (hexp ε hε0.le hε1 φ)).2
      have h2 := hodd φ hφ hφo
      have h3 : 2 * ε * (φ ⬝ᵥ T φ) ≤ 2 * ε * (t * (φ ⬝ᵥ φ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith) hvΛ hvort
  have h1 := (abs_le.mp (hexp ε hε0.le hε1 v)).1
  have h2 : 2 * ε * (t' * (v ⬝ᵥ v)) ≤ 2 * ε * (v ⬝ᵥ T v) :=
    mul_le_mul_of_nonneg_left hvT' (by positivity)
  have h3 : 2 * ε * (t' - t) * (v ⬝ᵥ v) ≤ 2 * C * ε ^ 2 * (v ⬝ᵥ v) := by nlinarith
  have h4 : 2 * ε * (t' - t) ≤ 2 * C * ε ^ 2 := le_of_mul_le_mul_right h3 hvvpos
  have h5 : 2 * ε * (C * ε) < 2 * ε * (t' - t) := mul_lt_mul_of_pos_left hεC (by positivity)
  nlinarith

end FirstTriplet
