import FirstTriplet.Poly
import FirstTriplet.Variational

/-!
# The core argument

Let `R` be a symmetric operator that preserves the Lee–Yang property, commutes with the
complement `flip`, and has a simple top eigenvector `G` in the sector `Λ`.  Then the second
largest eigenvalue in the sector always belongs to an *odd* state: if the Rayleigh quotient of
every odd state is at most `r`, then so is the one of every state orthogonal to `G`.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex ComplexConjugate Filter Topology

namespace FirstTriplet

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma flip_flip (ψ : Finset V → ℝ) : flip (flip ψ) = ψ := by ext S; simp [flip]

lemma flip_add (ψ φ : Finset V → ℝ) : flip (ψ + φ) = flip ψ + flip φ := rfl

lemma flip_sub (ψ φ : Finset V → ℝ) : flip (ψ - φ) = flip ψ - flip φ := rfl

lemma flip_smul (a : ℝ) (ψ : Finset V → ℝ) : flip (a • ψ) = a • flip ψ := rfl

lemma dot_flip (ψ φ : Finset V → ℝ) : flip ψ ⬝ᵥ φ = ψ ⬝ᵥ flip φ := by
  unfold dotProduct flip
  exact Fintype.sum_equiv (compl_involutive (α := Finset V)).toPerm _ _ fun S => by simp

lemma continuous_loF (i : V) : Continuous (loF i : (Finset V → ℝ) → (Finset V → ℝ)) := by
  refine continuous_pi fun S => ?_
  by_cases h : i ∈ S
  · simpa [loF, h] using continuous_const
  · simpa [loF, h] using continuous_apply S

lemma continuous_hiF (i : V) : Continuous (hiF i : (Finset V → ℝ) → (Finset V → ℝ)) := by
  refine continuous_pi fun S => ?_
  by_cases h : i ∈ S
  · simpa [hiF, h] using continuous_const
  · simpa [hiF, h] using continuous_apply (insert i S)

lemma continuous_poly_left (z : V → ℂ) : Continuous fun ψ : Finset V → ℝ => poly ψ z := by
  unfold poly
  refine continuous_finsetSum _ fun S _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_apply S)).mul continuous_const

lemma LY.smul {ψ₁ ψ₂ : Finset V → ℝ} (h : LY ψ₁ ψ₂) {a : ℝ} (ha : a ≠ 0) :
    LY (a • ψ₁) (a • ψ₂) := by
  intro z hz
  have : cpoly (a • ψ₁) (a • ψ₂) z = a * cpoly ψ₁ ψ₂ z := by
    unfold cpoly; rw [poly_smul, poly_smul]; ring
  rw [this]
  exact mul_ne_zero (by exact_mod_cast ha) (h z hz)

/-- Multiplication of a complex state by the constant `c₁ - I c₂`. -/
lemma LY.mul_conj {p₁ p₂ : Finset V → ℝ} (h : LY p₁ p₂) {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    LY (c₁ • p₁ + c₂ • p₂) (c₁ • p₂ - c₂ • p₁) := by
  intro z hz
  have : cpoly (c₁ • p₁ + c₂ • p₂) (c₁ • p₂ - c₂ • p₁) z = (c₁ - I * c₂) * cpoly p₁ p₂ z := by
    unfold cpoly
    rw [poly_add, poly_sub, poly_smul, poly_smul, poly_smul, poly_smul]
    linear_combination ((c₂ : ℂ) * poly p₂ z) * I_sq
  rw [this]
  refine mul_ne_zero ?_ (h z hz)
  intro h0
  apply hc
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  rw [h1, h2]; ring

/-- Lee–Yang inequality on the torus in the limit of a dominant even state. -/
lemma torus_ineq {G U Y : Finset V → ℝ} (hG : flip G = G) (hU : flip U = U) (hY : flip Y = Y)
    {u w : ℕ → Finset V → ℝ} {m q : ℝ} (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1)
    (hLY : ∀ k, LY ((m * (q ^ k)⁻¹) • G + u k) (w k))
    (hu : Tendsto u atTop (𝓝 U)) (hw : Tendsto w atTop (𝓝 Y)) (i : V) {z : V → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) :
    (conj (poly (loF i G) z) * poly (loF i Y) z).im ≤ 0 := by
  set a := poly (loF i G) z with ha
  set b := poly (hiF i G) z with hb
  set Z := ∏ k ∈ univ.erase i, z k with hZ
  have hZ1 : Z * conj Z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hZ, norm_prod,
      Finset.prod_eq_one fun k _ => hz k]
    norm_num
  have hbZ : b = Z * conj a := poly_hiF_torus hG i hz
  -- convergence of the pieces
  have cl : ∀ {f : ℕ → Finset V → ℝ} {F : Finset V → ℝ}, Tendsto f atTop (𝓝 F) →
      Tendsto (fun k => poly (loF i (f k)) z) atTop (𝓝 (poly (loF i F) z)) := fun h =>
    (((continuous_poly_left z).comp (continuous_loF i)).tendsto _).comp h
  have ch : ∀ {f : ℕ → Finset V → ℝ} {F : Finset V → ℝ}, Tendsto f atTop (𝓝 F) →
      Tendsto (fun k => poly (hiF i (f k)) z) atTop (𝓝 (poly (hiF i F) z)) := fun h =>
    (((continuous_poly_left z).comp (continuous_hiF i)).tendsto _).comp h
  set lk : ℕ → ℂ := fun k => poly (loF i (u k)) z + I * poly (loF i (w k)) z with hlk
  set hk : ℕ → ℂ := fun k => poly (hiF i (u k)) z + I * poly (hiF i (w k)) z with hhk
  set lL : ℂ := poly (loF i U) z + I * poly (loF i Y) z with hli
  set hL : ℂ := poly (hiF i U) z + I * poly (hiF i Y) z with hhi
  have tl : Tendsto lk atTop (𝓝 lL) := (cl hu).add ((cl hw).const_mul I)
  have th : Tendsto hk atTop (𝓝 hL) := (ch hu).add ((ch hw).const_mul I)
  have hstep : ∀ k, (conj b * hk k).re + (2 * m)⁻¹ * q ^ k * ‖hk k‖ ^ 2
      ≤ (conj a * lk k).re + (2 * m)⁻¹ * q ^ k * ‖lk k‖ ^ 2 := by
    intro k
    have h := (hLY k).norm_hi_le_norm_lo i (z := z) (fun i => (hz i).le)
    have hqk : 0 < q ^ k := pow_pos hq0 k
    set M : ℝ := m * (q ^ k)⁻¹ with hM
    have hMpos : 0 < M := by positivity
    have e1 : cpoly (hiF i (M • G + u k)) (hiF i (w k)) z = M * b + hk k := by
      unfold cpoly; rw [hiF_add, hiF_smul, poly_add, poly_smul]; ring
    have e2 : cpoly (loF i (M • G + u k)) (loF i (w k)) z = M * a + lk k := by
      unfold cpoly; rw [loF_add, loF_smul, poly_add, poly_smul]; ring
    rw [e1, e2] at h
    have h2 := mul_self_le_mul_self (norm_nonneg _) h
    have expand : ∀ p r : ℂ, ‖(M : ℂ) * p + r‖ * ‖(M : ℂ) * p + r‖
        = M ^ 2 * ‖p‖ ^ 2 + 2 * M * (conj p * r).re + ‖r‖ ^ 2 := by
      intro p r
      rw [← pow_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        conj_re, conj_im]
      ring
    rw [expand, expand] at h2
    have hab : ‖b‖ = ‖a‖ := by
      have hZn : ‖Z‖ = 1 := by
        rw [hZ, norm_prod]; exact Finset.prod_eq_one fun k _ => hz k
      rw [hbZ, norm_mul, hZn, one_mul, Complex.norm_conj]
    rw [hab] at h2
    have e3 : (2 * m)⁻¹ * q ^ k = (2 * M)⁻¹ := by
      rw [hM]; field_simp
    rw [e3]
    have h2M : 0 < 2 * M := by positivity
    have h3 : 2 * M * (conj b * hk k).re + ‖hk k‖ ^ 2 ≤ 2 * M * (conj a * lk k).re + ‖lk k‖ ^ 2 := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr h2M.le)
    have e5 : ∀ p r : ℝ, (2 * M)⁻¹ * (2 * M * p + r) = p + (2 * M)⁻¹ * r := by
      intro p r; field_simp
    rwa [e5, e5] at h4
  have hq : Tendsto (fun k : ℕ => (2 * m)⁻¹ * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (2 * m)⁻¹
  have lim1 : Tendsto (fun k => (conj b * hk k).re + (2 * m)⁻¹ * q ^ k * ‖hk k‖ ^ 2) atTop
      (𝓝 ((conj b * hL).re + 0 * ‖hL‖ ^ 2)) :=
    ((Complex.continuous_re.tendsto _).comp (th.const_mul _)).add (hq.mul (th.norm.pow 2))
  have lim2 : Tendsto (fun k => (conj a * lk k).re + (2 * m)⁻¹ * q ^ k * ‖lk k‖ ^ 2) atTop
      (𝓝 ((conj a * lL).re + 0 * ‖lL‖ ^ 2)) :=
    ((Complex.continuous_re.tendsto _).comp (tl.const_mul _)).add (hq.mul (tl.norm.pow 2))
  have hfin := le_of_tendsto_of_tendsto' lim1 lim2 hstep
  simp only [zero_mul, add_zero] at hfin
  have h1 : poly (hiF i U) z = Z * conj (poly (loF i U) z) := poly_hiF_torus hU i hz
  have h2 : poly (hiF i Y) z = Z * conj (poly (loF i Y) z) := poly_hiF_torus hY i hz
  have e : conj b * hL = a * conj (poly (loF i U) z) + I * (a * conj (poly (loF i Y) z)) := by
    rw [hbZ, hhi, h1, h2, map_mul, Complex.conj_conj]
    linear_combination (a * conj (poly (loF i U) z) + I * (a * conj (poly (loF i Y) z))) * hZ1
  rw [e, hli] at hfin
  simp only [add_re, mul_re, mul_im, conj_re, conj_im, I_re, I_im, add_im] at hfin
  simp only [mul_im, conj_re, conj_im]
  linarith

/-- On the torus the limit is "parallel" to the top eigenvector. -/
lemma torus_eq {G U Y : Finset V → ℝ} (hG : flip G = G) (hU : flip U = U) (hY : flip Y = Y)
    {u w : ℕ → Finset V → ℝ} {m q : ℝ} (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1)
    (hLY : ∀ k, LY ((m * (q ^ k)⁻¹) • G + u k) (w k))
    (hu : Tendsto u atTop (𝓝 U)) (hw : Tendsto w atTop (𝓝 Y)) (i : V) (z : V → ℂ) :
    poly (loF i G) z * poly (hiF i Y) z = poly (hiF i G) z * poly (loF i Y) z := by
  rw [← sub_eq_zero]
  refine eq_zero_of_torus (g := fun z => poly (loF i G) z * poly (hiF i Y) z
    - poly (hiF i G) z * poly (loF i Y) z) ?_ ?_ z
  · intro z j
    refine ⟨poly (loF j (loF i G)) z * poly (loF j (hiF i Y)) z
        - poly (loF j (hiF i G)) z * poly (loF j (loF i Y)) z,
      poly (loF j (loF i G)) z * poly (hiF j (hiF i Y)) z
        + poly (hiF j (loF i G)) z * poly (loF j (hiF i Y)) z
        - poly (loF j (hiF i G)) z * poly (hiF j (loF i Y)) z
        - poly (hiF j (hiF i G)) z * poly (loF j (loF i Y)) z,
      poly (hiF j (loF i G)) z * poly (hiF j (hiF i Y)) z
        - poly (hiF j (hiF i G)) z * poly (hiF j (loF i Y)) z, fun x => ?_⟩
    simp only [poly_update]
    ring
  · intro z hz
    have h1 := torus_ineq hG hU hY hm hq0 hq1 hLY hu hw i hz
    have hz' : ∀ i, ‖(fun i => conj (z i)) i‖ = 1 := fun i => by
      simp only [Complex.norm_conj]; exact hz i
    have h2 := torus_ineq hG hU hY hm hq0 hq1 hLY hu hw i hz'
    rw [poly_conj, poly_conj] at h2
    set a := poly (loF i G) z
    set g := poly (loF i Y) z
    have h3 : (conj a * g).im = 0 := by
      refine le_antisymm h1 ?_
      simp only [mul_im, conj_re, conj_im] at h2 ⊢
      linarith
    have h4 : a * conj g = conj a * g := by
      apply Complex.ext
      · simp only [mul_re, conj_re, conj_im]; ring
      · simp only [mul_im, conj_re, conj_im] at h3 ⊢; linarith
    simp only [poly_hiF_torus hG i hz, poly_hiF_torus hY i hz]
    linear_combination (∏ k ∈ univ.erase i, z k) * h4

/-! ### Initial states -/

/-- Add the pair `i, j` to every configuration. -/
def pairUp (i j : V) (p : Finset V → ℝ) : Finset V → ℝ :=
  fun T => if i ∈ T ∧ j ∈ T then p ((T.erase i).erase j) else 0

lemma poly_pairUp {i j : V} (hij : i ≠ j) {p : Finset V → ℝ}
    (hp : ∀ T, i ∈ T ∨ j ∈ T → p T = 0) (z : V → ℂ) :
    poly (pairUp i j p) z = z i * z j * poly p z := by
  rw [poly_split _ z i, poly_split (hiF i (pairUp i j p)) z j]
  have e1 : loF i (pairUp i j p) = 0 := by
    ext T; by_cases h : i ∈ T <;> simp [loF, pairUp, h]
  have e2 : loF j (hiF i (pairUp i j p)) = 0 := by
    ext T
    by_cases h : i ∈ T <;> by_cases h' : j ∈ T <;> simp [loF, hiF, pairUp, h, h', hij.symm]
  have e3 : hiF j (hiF i (pairUp i j p)) = p := by
    ext T
    by_cases h : i ∈ T
    · simp [hiF, h, hp T (Or.inl h)]
    · by_cases h' : j ∈ T
      · simp [hiF, h', hp T (Or.inr h')]
      · have : (insert i (insert j T)).erase i = insert j T :=
          Finset.erase_insert (by simp [hij, h])
        simp [hiF, pairUp, h, h', hij, this]
  rw [e1, e2, e3]; simp; ring

/-- The sector `Λ` is built from pairs. -/
def Paired (Λ : Finset V → Prop) : Prop :=
  ∀ S, Λ S → S.Nonempty → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
    ∀ T : Finset V, i ∉ T → j ∉ T → (Λ (insert i (insert j T)) ↔ Λ T)

lemma insert_erase_pair {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    insert i (insert j ((S.erase i).erase j)) = S := by
  rw [Finset.insert_erase (by simp [hj, hij.symm]), Finset.insert_erase hi]

lemma pairUp_mem {Λ : Finset V → Prop} {i j : V} (hij : i ≠ j)
    (h : ∀ T : Finset V, i ∉ T → j ∉ T → (Λ (insert i (insert j T)) ↔ Λ T))
    {p : Finset V → ℝ} (hp : p ∈ supp Λ) : pairUp i j p ∈ supp Λ := by
  intro T hT
  by_cases hT' : i ∈ T ∧ j ∈ T
  · simp only [pairUp, hT', and_self, ite_true]
    refine hp _ fun h1 => hT ?_
    have := (h ((T.erase i).erase j) (by simp) (by simp)).mpr h1
    rwa [insert_erase_pair hT'.1 hT'.2 hij] at this
  · simp [pairUp, hT']

/-- Real Lee–Yang states that are small away from the empty set and reach a given `S`. -/
theorem exists_seed {Λ : Finset V → Prop} (hΛ0 : Λ ∅) (hpair : Paired Λ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : ∀ n : ℕ, ∀ S, Λ S → S.card = n → ∃ p : Finset V → ℝ,
      LY p 0 ∧ p ∈ supp Λ ∧ p ∅ = 1 ∧ (∀ T, T ≠ ∅ → |p T| ≤ δ) ∧ p S ≠ 0 ∧
        ∀ T, p T ≠ 0 → T ⊆ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hn
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨Pi.single ∅ 1, ?_, ?_, by simp, ?_, by simp, ?_⟩
      · intro z _
        have : cpoly (Pi.single ∅ 1) (0 : Finset V → ℝ) z = 1 := by
          unfold cpoly
          rw [poly_zero, mul_zero, add_zero]
          unfold poly
          rw [Finset.sum_eq_single ∅]
          · simp
          · intro T _ hT; simp [Pi.single_eq_of_ne hT]
          · intro h; simp at h
        rw [this]; exact one_ne_zero
      · intro T hT
        exact Pi.single_eq_of_ne (by rintro rfl; exact hT hΛ0) _
      · intro T hT; rw [Pi.single_eq_of_ne hT]; simpa using hδ.le
      · intro T hT
        by_contra h
        exact hT (Pi.single_eq_of_ne (by rintro rfl; exact h (Finset.Subset.refl _)) _)
    · obtain ⟨i, hi, j, hj, hij, hΛp⟩ := hpair S hS hne
      set S₀ := (S.erase i).erase j with hS₀
      have hiS₀ : i ∉ S₀ := by simp [hS₀]
      have hjS₀ : j ∉ S₀ := by simp [hS₀]
      have hins : insert i (insert j S₀) = S := insert_erase_pair hi hj hij
      have hS₀Λ : Λ S₀ := by rw [← hΛp S₀ hiS₀ hjS₀, hins]; exact hS
      have hcard : S₀.card < n := by
        rw [← hn, ← hins, Finset.card_insert_of_notMem (by simp [hij, hiS₀]),
          Finset.card_insert_of_notMem hjS₀]
        omega
      obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := ih _ hcard S₀ hS₀Λ rfl
      have hp0 : ∀ T, i ∈ T ∨ j ∈ T → p T = 0 := by
        intro T hT
        by_contra h
        rcases hT with hT | hT
        · exact hiS₀ (h6 T h hT)
        · exact hjS₀ (h6 T h hT)
      refine ⟨p + δ • pairUp i j p, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        have e : cpoly (p + δ • pairUp i j p) 0 z = (1 + δ * (z i * z j)) * cpoly p 0 z := by
          unfold cpoly; rw [poly_add, poly_smul, poly_pairUp hij hp0, poly_zero]; ring
        rw [e]
        refine mul_ne_zero ?_ (h1 z hz)
        intro h0
        have h7 : ‖(δ : ℂ) * (z i * z j)‖ = 1 := by
          have : (δ : ℂ) * (z i * z j) = -1 := by linear_combination h0
          rw [this]; simp
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h7
        have h8 := hz i
        have h9 := hz j
        have : ‖z i‖ * ‖z j‖ < 1 := by nlinarith [norm_nonneg (z i), norm_nonneg (z j)]
        nlinarith [mul_nonneg (norm_nonneg (z i)) (norm_nonneg (z j))]
      · exact (supp Λ).add_mem h2 ((supp Λ).smul_mem _ (pairUp_mem hij hΛp h2))
      · simp [pairUp, h3]
      · intro T hT
        by_cases hT' : i ∈ T ∧ j ∈ T
        · have e : (p + δ • pairUp i j p) T = δ * p ((T.erase i).erase j) := by
            simp [pairUp, hT', hp0 T (Or.inl hT'.1)]
          rw [e, abs_mul, abs_of_pos hδ]
          have : |p ((T.erase i).erase j)| ≤ 1 := by
            by_cases h0 : (T.erase i).erase j = ∅
            · rw [h0, h3]; simp
            · exact (h4 _ h0).trans hδ1
          nlinarith
        · have e : (p + δ • pairUp i j p) T = p T := by simp [pairUp, hT']
          rw [e]; exact h4 T hT
      · have e : (p + δ • pairUp i j p) S = δ * p S₀ := by
          simp [pairUp, hi, hj, hp0 S (Or.inl hi), hS₀]
        rw [e]; exact mul_ne_zero hδ.ne' h5
      · intro T hT
        by_cases hT' : i ∈ T ∧ j ∈ T
        · have h0 : p ((T.erase i).erase j) ≠ 0 := by
            intro h0; apply hT
            simp [pairUp, hT', hp0 T (Or.inl hT'.1), h0]
          have := h6 _ h0
          rw [← insert_erase_pair hT'.1 hT'.2 hij, ← hins]
          exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ this)
        · have h0 : p T ≠ 0 := by
            intro h0; apply hT; simp [pairUp, hT', h0]
          exact (h6 T h0).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))

/-! ### The core theorem -/

/-- The part of the sector orthogonal to `G`. -/
def orth (Λ : Finset V → Prop) (G : Finset V → ℝ) : Submodule ℝ (Finset V → ℝ) where
  carrier := {x | x ∈ supp Λ ∧ G ⬝ᵥ x = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨(supp Λ).add_mem ha hb, by rw [dotProduct_add, ha', hb', add_zero]⟩
  zero_mem' := ⟨(supp Λ).zero_mem, dotProduct_zero _⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨(supp Λ).smul_mem c hx, by rw [dotProduct_smul, hx', smul_zero]⟩

lemma mem_orth {Λ : Finset V → Prop} {G x : Finset V → ℝ} :
    x ∈ orth Λ G ↔ x ∈ supp Λ ∧ G ⬝ᵥ x = 0 := Iff.rfl

/-- **Core theorem.** If every odd state has Rayleigh quotient at most `r`, then every state
orthogonal to the top eigenvector has Rayleigh quotient at most `r`. -/
theorem core {Λ : Finset V → Prop} (hΛ0 : Λ ∅) (hΛc : ∀ S, Λ S → Λ Sᶜ) (hpair : Paired Λ)
    (R : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ)) (hRs : Sym R) (hR1 : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ R x)
    (hRΛ : ∀ x ∈ supp Λ, R x ∈ supp Λ) (hRf : ∀ ψ, R (flip ψ) = flip (R ψ))
    (hRLY : ∀ ψ₁ ψ₂, LY ψ₁ ψ₂ → LY (R ψ₁) (R ψ₂))
    {G : Finset V → ℝ} (hGΛ : G ∈ supp Λ) (hGf : flip G = G) (hG0 : G ∅ ≠ 0) {l : ℝ}
    (hGl : R G = l • G) (htop : ∀ y ∈ supp Λ, y ⬝ᵥ R y ≤ l * (y ⬝ᵥ y))
    (huniq : ∀ y ∈ supp Λ, R y = l • y → ∃ c : ℝ, y = c • G) {r : ℝ}
    (hodd : ∀ φ ∈ supp Λ, flip φ = -φ → φ ⬝ᵥ R φ ≤ r * (φ ⬝ᵥ φ))
    {u : Finset V → ℝ} (hu : u ∈ supp Λ) (hGu : G ⬝ᵥ u = 0) : u ⬝ᵥ R u ≤ r * (u ⬝ᵥ u) := by
  classical
  by_contra hcon
  push Not at hcon
  have hGne : G ≠ 0 := by rintro rfl; exact hG0 rfl
  have hGG : 0 < G ⬝ᵥ G := dot_self_pos hGne
  have hRW : ∀ x ∈ orth Λ G, R x ∈ orth Λ G := by
    rintro x ⟨hx, hx'⟩
    refine ⟨hRΛ x hx, ?_⟩
    rw [hRs, hGl, smul_dotProduct, hx', smul_zero]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hcon
  obtain ⟨x₀, hx₀W, hx₀0, μ, hxμ, hμtop⟩ := exists_top_on R hRs (orth Λ G) hRW ⟨u, ⟨hu, hGu⟩, hu0⟩
  have hxx := dot_self_pos hx₀0
  have hrμ : r < μ := by
    have h1 := hμtop u ⟨hu, hGu⟩
    have h2 := dot_self_pos hu0
    by_contra h
    push Not at h
    nlinarith
  have hμ1 : 1 ≤ μ := by
    have h1 := hR1 x₀
    rw [hxμ, dotProduct_smul, smul_eq_mul] at h1
    by_contra h
    push Not at h
    nlinarith
  have hμ0 : 0 < μ := by linarith
  -- a state orthogonal to `G` that is a multiple of `G` vanishes
  have hmul : ∀ (y : Finset V → ℝ) (c : ℝ), y = c • G → G ⬝ᵥ y = 0 → y = 0 := by
    intro y c hy hy0
    rw [hy, dotProduct_smul, smul_eq_mul] at hy0
    rw [hy, (mul_eq_zero.mp hy0).resolve_right hGG.ne', zero_smul]
  have hμl : μ < l := by
    have h1 := htop x₀ hx₀W.1
    rw [hxμ, dotProduct_smul, smul_eq_mul] at h1
    have h2 : μ ≤ l := le_of_mul_le_mul_right h1 hxx
    refine lt_of_le_of_ne h2 ?_
    rintro rfl
    obtain ⟨c, hc⟩ := huniq x₀ hx₀W.1 hxμ
    exact hx₀0 (hmul _ c hc hx₀W.2)
  have hl0 : 0 < l := hμ0.trans hμl
  -- all eigenvectors at `μ` are even
  have hflipΛ : ∀ x ∈ supp Λ, flip x ∈ supp Λ := by
    intro x hx S hS
    refine hx _ fun h => hS ?_
    have := hΛc _ h
    rwa [compl_compl] at this
  have heven : ∀ v ∈ orth Λ G, R v = μ • v → flip v = v := by
    intro v hv hvμ
    have h1 := hodd (v - flip v) ((supp Λ).sub_mem hv.1 (hflipΛ v hv.1)) (by
      rw [flip_sub, flip_flip]; abel)
    have h2 : R (v - flip v) = μ • (v - flip v) := by
      rw [map_sub, hRf, hvμ, flip_smul, smul_sub]
    rw [h2, dotProduct_smul, smul_eq_mul] at h1
    by_contra hne
    have h3 := dot_self_pos (sub_ne_zero.mpr (Ne.symm hne))
    nlinarith
  -- positivity on the orthogonal part
  have hpos : ∀ y ∈ orth Λ G, 0 ≤ y ⬝ᵥ R y := fun y _ => (dot_self_nonneg y).trans (hR1 y)
  -- iterates
  have hGpow : ∀ k : ℕ, (R ^ k) G = l ^ k • G := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hGl, smul_smul, pow_succ]
  have hLYpow : ∀ k : ℕ, ∀ ψ₁ ψ₂, LY ψ₁ ψ₂ → LY ((R ^ k) ψ₁) ((R ^ k) ψ₂) := by
    intro k
    induction k with
    | zero => intro ψ₁ ψ₂ h; simpa using h
    | succ k ih =>
      intro ψ₁ ψ₂ h
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact hRLY _ _ (ih _ _ h)
  -- the key identity for Lee–Yang initial states
  have key : ∀ p₁ ∈ supp Λ, ∀ p₂ ∈ supp Λ, LY p₁ p₂ → ∀ v ∈ orth Λ G, R v = μ • v →
      (G ⬝ᵥ p₁) * (v ⬝ᵥ p₂) = (G ⬝ᵥ p₂) * (v ⬝ᵥ p₁) := by
    intro p₁ hp₁ p₂ hp₂ hLY v hv hvμ
    set c₁ := G ⬝ᵥ p₁ with hc₁
    set c₂ := G ⬝ᵥ p₂ with hc₂
    by_cases hc : c₁ ^ 2 + c₂ ^ 2 = 0
    · have h1 : c₁ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
      have h2 : c₂ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
      rw [h1, h2]; ring
    have hLY' := hLY.mul_conj hc
    set u' := c₁ • p₁ + c₂ • p₂ with hu'
    set w := c₁ • p₂ - c₂ • p₁ with hw
    set m := (c₁ ^ 2 + c₂ ^ 2) / (G ⬝ᵥ G) with hm
    have hmpos : 0 < m := div_pos (lt_of_le_of_ne (by positivity) (Ne.symm hc)) hGG
    set u₀ := u' - m • G with hu₀
    have hu₀W : u₀ ∈ orth Λ G := by
      refine ⟨(supp Λ).sub_mem ((supp Λ).add_mem ((supp Λ).smul_mem _ hp₁)
        ((supp Λ).smul_mem _ hp₂)) ((supp Λ).smul_mem _ hGΛ), ?_⟩
      rw [hu₀, hu', dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, ← hc₁, ← hc₂, smul_eq_mul, smul_eq_mul, smul_eq_mul, hm,
        div_mul_cancel₀ _ hGG.ne']
      ring
    have hwW : w ∈ orth Λ G := by
      refine ⟨(supp Λ).sub_mem ((supp Λ).smul_mem _ hp₂) ((supp Λ).smul_mem _ hp₁), ?_⟩
      rw [hw, dotProduct_sub, dotProduct_smul, dotProduct_smul, ← hc₁, ← hc₂, smul_eq_mul,
        smul_eq_mul]
      ring
    obtain ⟨U, hUW, hUμ, hUlim, -⟩ := power_limit R hRs (orth Λ G) hRW hμ0 hpos hμtop hu₀W
    obtain ⟨Y, hYW, hYμ, hYlim, hYdot⟩ := power_limit R hRs (orth Λ G) hRW hμ0 hpos hμtop hwW
    have hseq : ∀ k : ℕ, LY ((m * ((μ / l) ^ k)⁻¹) • G + (μ ^ k)⁻¹ • (R ^ k) u₀)
        ((μ ^ k)⁻¹ • (R ^ k) w) := by
      intro k
      have h1 := (hLYpow k _ _ hLY').smul (inv_ne_zero (pow_ne_zero k hμ0.ne'))
      have e : (μ ^ k)⁻¹ • (R ^ k) u' = (m * ((μ / l) ^ k)⁻¹) • G + (μ ^ k)⁻¹ • (R ^ k) u₀ := by
        have : u' = m • G + u₀ := by rw [hu₀]; abel
        rw [this, map_add, map_smul, hGpow, smul_add, smul_smul, smul_smul]
        congr 2
        rw [div_pow]
        field_simp
      rwa [e] at h1
    have hYG : Y = (Y ∅ / G ∅) • G := rigidity hG0 fun i z =>
      torus_eq hGf (heven U hUW hUμ) (heven Y hYW hYμ) hmpos (div_pos hμ0 hl0)
        ((div_lt_one hl0).mpr hμl) hseq hUlim hYlim i z
    have hY0 : Y = 0 := hmul _ _ hYG hYW.2
    have h1 := hYdot v hv hvμ
    rw [hY0, dotProduct_zero, hw, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at h1
    linarith
  -- now `x₀` is a multiple of `G`
  set c := x₀ ∅ / G ∅ with hc
  set D := x₀ - c • G with hD
  have hDΛ : D ∈ supp Λ := (supp Λ).sub_mem hx₀W.1 ((supp Λ).smul_mem _ hGΛ)
  have hD0 : D ∅ = 0 := by simp [hD, hc, hG0]
  set M := ∑ T, |G T| with hMdef
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun T _ => abs_nonneg _
  have hG0' : 0 < |G ∅| := abs_pos.mpr hG0
  set δ := min 1 (|G ∅| / (2 * (M + 1))) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M < |G ∅| := by
    have h1 : δ ≤ |G ∅| / (2 * (M + 1)) := min_le_right _ _
    have h2 : δ * M ≤ |G ∅| / (2 * (M + 1)) * M := mul_le_mul_of_nonneg_right h1 hMnn
    have h3 : |G ∅| / (2 * (M + 1)) * M < |G ∅| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hDz : ∀ n : ℕ, ∀ S, Λ S → S.card = n → D S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hn
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact hD0
      obtain ⟨i, hi, j, hj, hij, hΛp⟩ := hpair S hS hne
      set S₀ := (S.erase i).erase j with hS₀
      have hiS₀ : i ∉ S₀ := by simp [hS₀]
      have hjS₀ : j ∉ S₀ := by simp [hS₀]
      have hins : insert i (insert j S₀) = S := insert_erase_pair hi hj hij
      have hS₀Λ : Λ S₀ := by rw [← hΛp S₀ hiS₀ hjS₀, hins]; exact hS
      have hcard : S₀.card < n := by
        rw [← hn, ← hins, Finset.card_insert_of_notMem (by simp [hij, hiS₀]),
          Finset.card_insert_of_notMem hjS₀]
        omega
      obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := exists_seed hΛ0 hpair hδ hδ1 _ S₀ hS₀Λ rfl
      have hp0 : ∀ T, i ∈ T ∨ j ∈ T → p T = 0 := by
        intro T hT
        by_contra h
        rcases hT with hT | hT
        · exact hiS₀ (h6 T h hT)
        · exact hjS₀ (h6 T h hT)
      have h2' := pairUp_mem hij hΛp h2
      have hLY2 : LY p (pairUp i j p) := by
        intro z hz
        have e : cpoly p (pairUp i j p) z = (1 + I * (z i * z j)) * cpoly p 0 z := by
          unfold cpoly; rw [poly_pairUp hij hp0, poly_zero]; ring
        rw [e]
        refine mul_ne_zero ?_ (h1 z hz)
        intro h0
        have h7 : ‖I * (z i * z j)‖ = 1 := by
          have : I * (z i * z j) = -1 := by linear_combination h0
          rw [this]; simp
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul] at h7
        have h8 := hz i
        have h9 := hz j
        nlinarith [norm_nonneg (z i), norm_nonneg (z j)]
      have k1 := key p h2 _ h2' hLY2 x₀ hx₀W hxμ
      have k2 : (G ⬝ᵥ p) * (D ⬝ᵥ pairUp i j p) = (G ⬝ᵥ pairUp i j p) * (D ⬝ᵥ p) := by
        simp only [hD, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        linear_combination k1
      have k3 : D ⬝ᵥ p = 0 := by
        refine Finset.sum_eq_zero fun T _ => ?_
        by_cases hT : p T = 0
        · rw [hT, mul_zero]
        · by_cases hTΛ : Λ T
          · rw [ih T.card (lt_of_le_of_lt (Finset.card_le_card (h6 T hT)) hcard) T hTΛ rfl,
              zero_mul]
          · exact absurd (h2 T hTΛ) hT
      have k4 : D ⬝ᵥ pairUp i j p = D S * p S₀ := by
        unfold dotProduct
        rw [Finset.sum_eq_single S]
        · simp [pairUp, hi, hj, hS₀]
        · intro T _ hTS
          by_cases hT : pairUp i j p T = 0
          · rw [hT, mul_zero]
          · have hT' : i ∈ T ∧ j ∈ T := by
              by_contra h; exact hT (by simp [pairUp, h])
            have hTp : p ((T.erase i).erase j) ≠ 0 := by
              intro h; exact hT (by simp [pairUp, h])
            have hsub : T ⊆ S := by
              rw [← insert_erase_pair hT'.1 hT'.2 hij, ← hins]
              exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (h6 _ hTp))
            have hlt : T.card < n := by
              rw [← hn]; exact Finset.card_lt_card (hsub.ssubset_of_ne hTS)
            by_cases hTΛ : Λ T
            · rw [ih T.card hlt T hTΛ rfl, zero_mul]
            · exact absurd (h2' T hTΛ) hT
        · intro h; simp at h
      have k5 : G ⬝ᵥ p ≠ 0 := by
        intro h0
        have e : G ⬝ᵥ p = G ∅ + ∑ T ∈ univ.erase ∅, G T * p T := by
          unfold dotProduct
          rw [← Finset.add_sum_erase _ _ (mem_univ ∅), h3, mul_one]
        have b : |∑ T ∈ univ.erase ∅, G T * p T| ≤ δ * M := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [hMdef, Finset.mul_sum]
          refine (Finset.sum_le_sum (g := fun T => δ * |G T|) fun T hT => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun T _ _ =>
              mul_nonneg hδ.le (abs_nonneg _))
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (h4 T (Finset.ne_of_mem_erase hT)) (abs_nonneg _)
        rw [h0] at e
        have : |G ∅| = |∑ T ∈ univ.erase ∅, G T * p T| := by
          rw [← abs_neg]; congr 1; linarith
        linarith
      rw [k3, mul_zero, k4] at k2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp k2).resolve_left k5)).resolve_right h5
  have hDzero : D = 0 := by
    ext S
    by_cases hS : Λ S
    · exact hDz _ S hS rfl
    · exact hDΛ S hS
  exact hx₀0 (hmul _ c (sub_eq_zero.mp hDzero) hx₀W.2)

end FirstTriplet
