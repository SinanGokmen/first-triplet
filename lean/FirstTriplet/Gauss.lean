import FirstTriplet.Pair

/-!
# Gaussian states and the Lee–Yang class of fermionic states

A nonzero state `φ` is called Gaussian (`Gauss`) if it is annihilated by the field operators
`∑ i, (p i • c_i + (q p) i • c†_i)`, where `q` is a linear map that does not increase the Euclidean
norm.  The amplitude of the vacuum in such a state is never zero, and it controls all the other
amplitudes (`Gauss.amp`).  The class is preserved by the pair gates and by `dia z` with `|z i| ≤ 1`.

A state `ψ` is in the class `LYf` if its overlap with every Gaussian state is different from zero.
This is the replacement of the Lee–Yang property.  It is preserved by the pair gates and by the
gates `1 + κ E`, `κ ≥ 0`, and it holds for all states sufficiently close to the vacuum.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex ComplexConjugate

namespace FirstTriplet

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The field operator `∑ i, (p i • c_i + q i • c†_i)`. -/
noncomputable def fld (p q : ι → ℂ) (φ : Finset ι → ℂ) : Finset ι → ℂ :=
  ∑ i, (p i • ann i φ + q i • cre i φ)

/-- Gaussian states with a contractive pairing. -/
def Gauss (φ : Finset ι → ℂ) : Prop :=
  φ ≠ 0 ∧ ∃ q : (ι → ℂ) →ₗ[ℂ] (ι → ℂ), ∀ p : ι → ℂ, fld p (q p) φ = 0 ∧
    ∑ i, normSq (q p i) ≤ ∑ i, normSq (p i)

lemma norm_jw (i : ι) (S : Finset ι) : ‖jw ℂ i S‖ = 1 := by
  unfold jw; rw [norm_pow, norm_neg, norm_one, one_pow]

/-! ### The vacuum amplitude -/

lemma Gauss.step {φ : Finset ι → ℂ} (h : Gauss φ) {i : ι} {T : Finset ι} (hi : i ∉ T) :
    ‖φ (insert i T)‖ ≤ ∑ j ∈ T, ‖φ (T.erase j)‖ := by
  obtain ⟨-, q, hq⟩ := h
  obtain ⟨h1, h2⟩ := hq (Pi.single i 1)
  set v := q (Pi.single i 1) with hv
  have hv1 : ∀ k, ‖v k‖ ≤ 1 := by
    intro k
    have h3 : ∑ j, normSq ((Pi.single i 1 : ι → ℂ) j) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have h4 : normSq (v k) ≤ 1 := by
      rw [← h3]
      exact (single_le_sum (f := fun j => normSq (v j)) (fun j _ => normSq_nonneg _)
        (mem_univ k)).trans h2
    rw [normSq_eq_norm_sq] at h4
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h4
  have h5 := congrFun h1 T
  unfold fld at h5
  rw [sum_add_distrib, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply] at h5
  have h6 : ∑ k, ((Pi.single i 1 : ι → ℂ) k • ann k φ) T = jw ℂ i T * φ (insert i T) := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.smul_apply, Pi.single_eq_same, one_smul, ann_apply, ite_eq_right hi]
    · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne hb, zero_smul]
    · simp
  rw [h6] at h5
  have h7 : ‖φ (insert i T)‖ = ‖∑ k, (v k • cre k φ) T‖ := by
    rw [← norm_neg (∑ k, (v k • cre k φ) T), ← eq_neg_of_add_eq_zero_left h5, norm_mul, norm_jw,
      one_mul]
  rw [h7]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_subset (subset_univ T) (f := fun k => ‖(v k • cre k φ) T‖)]
  · refine sum_le_sum fun k hk => ?_
    rw [Pi.smul_apply, cre_apply, ite_eq_left hk, smul_eq_mul, norm_mul, norm_mul, norm_jw, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hv1 k)
  · intro k _ hk
    rw [Pi.smul_apply, cre_apply, ite_eq_right hk, smul_zero, norm_zero]

theorem Gauss.amp {φ : Finset ι → ℂ} (h : Gauss φ) (S : Finset ι) :
    ‖φ S‖ ≤ ((Fintype.card ι : ℝ) + 1) ^ S.card * ‖φ ∅‖ := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp only [card_empty] at hn; subst hn; simp
    · set M : ℝ := (Fintype.card ι : ℝ) + 1 with hM
      have hM1 : 1 ≤ M := by rw [hM]; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _)]
      have hcard : (S.erase i).card = n - 1 := by rw [card_erase_of_mem hi, hn]
      have hn1 : 1 ≤ n := by rw [← hn]; exact card_pos.mpr ⟨i, hi⟩
      have h1 := h.step (notMem_erase i S)
      rw [insert_erase hi] at h1
      refine h1.trans ?_
      have h2 : ∀ j ∈ S.erase i, ‖φ ((S.erase i).erase j)‖ ≤ M ^ (n - 1) * ‖φ ∅‖ := by
        intro j hj
        have h3 : ((S.erase i).erase j).card = n - 1 - 1 := by rw [card_erase_of_mem hj, hcard]
        refine (ih _ (by omega) _ h3).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by omega)) (norm_nonneg _)
      refine (sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [hcard, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h4 : ((n - 1 : ℕ) : ℝ) ≤ M := by
        have h5 : n - 1 ≤ Fintype.card ι := by
          have := card_le_univ S
          omega
        have h6 : ((n - 1 : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h5
        linarith
      calc ((n - 1 : ℕ) : ℝ) * M ^ (n - 1) ≤ M * M ^ (n - 1) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = M ^ n := by rw [← pow_succ']; congr 1; omega

theorem Gauss.empty_ne {φ : Finset ι → ℂ} (h : Gauss φ) : φ ∅ ≠ 0 := by
  intro h0
  apply h.1
  ext S
  have h1 := h.amp S
  rw [h0, norm_zero, mul_zero] at h1
  exact norm_le_zero_iff.mp h1

/-! ### Gates on Gaussian states -/

lemma Gauss.of_param {φ : Finset ι → ℂ} (hφ : φ ≠ 0) (a b : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (ha : ∀ p, a p = 0 → p = 0)
    (h : ∀ p, fld (a p) (b p) φ = 0 ∧ ∑ i, normSq (b p i) ≤ ∑ i, normSq (a p i)) : Gauss φ := by
  let e := LinearEquiv.ofInjectiveEndo a ((injective_iff_map_eq_zero a).mpr ha)
  refine ⟨hφ, b ∘ₗ e.symm.toLinearMap, fun p => ?_⟩
  have h1 := h (e.symm p)
  have h2 : a (e.symm p) = p := by
    have := e.apply_symm_apply p
    rwa [LinearEquiv.coe_ofInjectiveEndo] at this
  rw [h2] at h1
  exact h1

lemma Gauss.dia {φ : Finset ι → ℂ} (h : Gauss φ) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    Gauss (dia z φ) := by
  have h0 := h.empty_ne
  obtain ⟨-, q, hq⟩ := h
  refine ⟨fun h1 => h0 ?_, LinearMap.mulLeft ℂ z ∘ₗ q ∘ₗ LinearMap.mulLeft ℂ z, fun p => ?_⟩
  · have := congrFun h1 ∅
    simpa [dia_apply] using this
  have hz2 : ∀ i, normSq (z i) ≤ 1 := fun i => by
    rw [normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) (hz i)
  obtain ⟨h1, h2⟩ := hq (z * p)
  constructor
  · have h3 : fld p (z * q (z * p)) (FirstTriplet.dia z φ)
        = FirstTriplet.dia z (fld (z * p) (q (z * p)) φ) := by
      unfold fld
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_add, map_smul, map_smul, ann_dia, ← cre_dia, smul_smul, smul_smul, Pi.mul_apply,
        Pi.mul_apply, mul_comm (p i), mul_comm (z i) (q (z * p) i)]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [h3, h1, map_zero]
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    calc ∑ i, normSq ((z * q (z * p)) i) ≤ ∑ i, normSq (q (z * p) i) := by
          refine sum_le_sum fun i _ => ?_
          rw [Pi.mul_apply, normSq_mul]
          exact mul_le_of_le_one_left (normSq_nonneg _) (hz2 i)
      _ ≤ ∑ i, normSq ((z * p) i) := h2
      _ ≤ ∑ i, normSq (p i) := by
          refine sum_le_sum fun i _ => ?_
          rw [Pi.mul_apply, normSq_mul]
          exact mul_le_of_le_one_left (normSq_nonneg _) (hz2 i)

/-- The configuration without particles. -/
def vac (𝕜 : Type*) [CommRing 𝕜] : Finset ι → 𝕜 := Pi.single ∅ 1

lemma vac_apply {𝕜 : Type*} [CommRing 𝕜] (S : Finset ι) :
    (vac 𝕜 : Finset ι → 𝕜) S = if S = ∅ then 1 else 0 := by
  unfold vac; rw [Pi.single_apply]

lemma ann_vac {𝕜 : Type*} [CommRing 𝕜] (i : ι) : ann i (vac 𝕜 : Finset ι → 𝕜) = 0 := by
  ext S
  rw [ann_apply, vac_apply, ite_eq_right (insert_ne_empty i S)]; simp

lemma gauss_vac : Gauss (vac ℂ : Finset ι → ℂ) := by
  refine ⟨fun h => ?_, 0, fun p => ⟨?_, ?_⟩⟩
  · have := congrFun h ∅; simp [vac_apply] at this
  · unfold fld; simp [ann_vac]
  · simpa using sum_nonneg fun i _ => normSq_nonneg (p i)

/-- Coefficient transformation of the pair gate. -/
private noncomputable def rot (u v : ι) (δ : ℝ) (s : ℝ) (q r : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun p i := (1 - δ ^ 2 : ℂ) * q p i
    + (if i = u then 2 * δ ^ 2 * q p u - 2 * s * δ * r p v else 0)
    + (if i = v then 2 * δ ^ 2 * q p v + 2 * s * δ * r p u else 0)
  map_add' p p' := by
    ext i; simp only [map_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c p := by
    ext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma normSq_rot (x y : ℂ) (δ : ℝ) :
    normSq ((1 + δ ^ 2 : ℂ) * x - 2 * δ * y) - normSq ((1 + δ ^ 2 : ℂ) * y - 2 * δ * x)
      = (1 - δ ^ 2) ^ 2 * (normSq x - normSq y) := by
  have e : (1 + δ ^ 2 : ℂ) = ((1 + δ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e' : (2 * δ : ℂ) = ((2 * δ : ℝ) : ℂ) := by push_cast; ring
  rw [e, e']
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

lemma Gauss.gate {φ : Finset ι → ℂ} (h : Gauss φ) {u v : ι} (huv : u ≠ v) {δ : ℝ}
    (hδ : δ ^ 2 < 1) : Gauss (gate u v (δ : ℂ) φ) := by
  have hd : (1 - δ ^ 2 : ℂ) ≠ 0 := by
    have : ((1 - δ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, ofReal_eq_zero]; linarith
    push_cast at this; exact this
  obtain ⟨hφ, q, hq⟩ := h
  set a := rot u v δ 1 LinearMap.id q with ha
  set b := rot u v δ (-1) q LinearMap.id with hb
  have ha' : ∀ p i, a p i = (1 - δ ^ 2 : ℂ) * p i
      + (if i = u then 2 * δ ^ 2 * p u - 2 * δ * q p v else 0)
      + (if i = v then 2 * δ ^ 2 * p v + 2 * δ * q p u else 0) := by
    intro p i
    simp only [ha, rot, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, ofReal_one, mul_one]
  have hb' : ∀ p i, b p i = (1 - δ ^ 2 : ℂ) * q p i
      + (if i = u then 2 * δ ^ 2 * q p u + 2 * δ * p v else 0)
      + (if i = v then 2 * δ ^ 2 * q p v - 2 * δ * p u else 0) := by
    intro p i
    simp only [hb, rot, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, ofReal_neg,
      ofReal_one]
    split_ifs <;> ring
  have au : ∀ p, a p u = (1 + δ ^ 2 : ℂ) * p u - 2 * δ * q p v := fun p => by
    rw [ha', ite_eq_left rfl, ite_eq_right huv]; ring
  have av : ∀ p, a p v = (1 + δ ^ 2 : ℂ) * p v + 2 * δ * q p u := fun p => by
    rw [ha', ite_eq_right huv.symm, ite_eq_left rfl]; ring
  have bu : ∀ p, b p u = (1 + δ ^ 2 : ℂ) * q p u + 2 * δ * p v := fun p => by
    rw [hb', ite_eq_left rfl, ite_eq_right huv]; ring
  have bv : ∀ p, b p v = (1 + δ ^ 2 : ℂ) * q p v - 2 * δ * p u := fun p => by
    rw [hb', ite_eq_right huv.symm, ite_eq_left rfl]; ring
  have ai : ∀ p i, i ≠ u → i ≠ v → a p i = (1 - δ ^ 2 : ℂ) * p i := fun p i h1 h2 => by
    rw [ha', ite_eq_right h1, ite_eq_right h2]; ring
  have bi : ∀ p i, i ≠ u → i ≠ v → b p i = (1 - δ ^ 2 : ℂ) * q p i := fun p i h1 h2 => by
    rw [hb', ite_eq_right h1, ite_eq_right h2]; ring
  -- the quadratic form
  have hform : ∀ p, ∑ i, normSq (a p i) - ∑ i, normSq (b p i)
      = (1 - δ ^ 2) ^ 2 * (∑ i, normSq (p i) - ∑ i, normSq (q p i)) := by
    intro p
    have h1 : ∑ i, (normSq (a p i) - normSq (b p i)
        - (1 - δ ^ 2) ^ 2 * (normSq (p i) - normSq (q p i))) = 0 := by
      rw [Finset.sum_eq_add u v huv]
      · have e1 := normSq_rot (p u) (q p v) δ
        have e2 := normSq_rot (p v) (-q p u) δ
        rw [au, av, bu, bv]
        have e3 : (1 + δ ^ 2 : ℂ) * p v + 2 * δ * q p u
            = (1 + δ ^ 2 : ℂ) * p v - 2 * δ * -q p u := by ring
        have e4 : normSq ((1 + δ ^ 2 : ℂ) * q p u + 2 * δ * p v)
            = normSq ((1 + δ ^ 2 : ℂ) * -q p u - 2 * δ * p v) := by
          rw [← normSq_neg]; congr 1; ring
        rw [normSq_neg] at e2
        rw [e3, e4]
        linarith
      · rintro i - ⟨h1, h2⟩
        rw [ai p i h1 h2, bi p i h1 h2, normSq_mul, normSq_mul]
        have : normSq (1 - δ ^ 2 : ℂ) = (1 - δ ^ 2) ^ 2 := by
          have e : (1 - δ ^ 2 : ℂ) = ((1 - δ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [e, normSq_ofReal]; ring
        rw [this]; ring
      · simp
      · simp
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib] at h1
    linarith
  have hle : ∀ p, ∑ i, normSq (b p i) ≤ ∑ i, normSq (a p i) := by
    intro p
    have h1 := hform p
    have h2 := mul_nonneg (sq_nonneg (1 - δ ^ 2)) (sub_nonneg.mpr (hq p).2)
    linarith
  refine Gauss.of_param ?_ a b ?_ fun p => ⟨?_, hle p⟩
  · intro h1
    have h2 := gate_gate_neg huv (δ : ℂ) φ
    rw [h1, map_zero] at h2
    exact hφ ((smul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero 2 hd))
  · intro p hp
    have h1 : ∀ i, b p i = 0 := by
      have h2 := hle p
      rw [hp] at h2
      simp only [Pi.zero_apply, normSq_zero, sum_const_zero] at h2
      intro i
      have h3 := single_le_sum (f := fun j => normSq (b p j)) (fun j _ => normSq_nonneg _)
        (mem_univ i)
      exact normSq_eq_zero.mp (le_antisymm (h3.trans h2) (normSq_nonneg _))
    have h2 : ∀ i, a p i = 0 := fun i => by rw [hp]; rfl
    ext i
    rw [Pi.zero_apply]
    have hdd := pow_ne_zero 2 hd
    by_cases hu : i = u
    · subst hu
      have e1 := h2 i; have e2 := h1 v
      rw [au] at e1; rw [bv] at e2
      refine (mul_eq_zero.mp (?_ : (1 - δ ^ 2 : ℂ) ^ 2 * p i = 0)).resolve_left hdd
      linear_combination (1 + δ ^ 2 : ℂ) * e1 + 2 * δ * e2
    · by_cases hv : i = v
      · subst hv
        have e1 := h2 i; have e2 := h1 u
        rw [av] at e1; rw [bu] at e2
        refine (mul_eq_zero.mp (?_ : (1 - δ ^ 2 : ℂ) ^ 2 * p i = 0)).resolve_left hdd
        linear_combination (1 + δ ^ 2 : ℂ) * e1 - 2 * δ * e2
      · have e1 := h2 i
        rw [ai p i hu hv] at e1
        exact (mul_eq_zero.mp e1).resolve_left hd
  · set g := FirstTriplet.gate u v (δ : ℂ) with hg
    have hann : ∀ i, (1 - δ ^ 2 : ℂ) • g (ann i φ) = (1 - δ ^ 2 : ℂ) • ann i (g φ)
        + (if i = u then (2 * δ ^ 2 : ℂ) • ann u (g φ) - (2 * δ : ℂ) • cre v (g φ) else 0)
        + (if i = v then (2 * δ ^ 2 : ℂ) • ann v (g φ) + (2 * δ : ℂ) • cre u (g φ) else 0) := by
      intro i
      by_cases hu : i = u
      · subst hu
        rw [ite_eq_left rfl, ite_eq_right huv, gate_ann_left huv]; module
      · by_cases hv : i = v
        · subst hv
          rw [ite_eq_right hu, ite_eq_left rfl, gate_ann_right huv]; module
        · rw [ite_eq_right hu, ite_eq_right hv, gate_ann_of_ne _ _ huv hu hv]; simp [hg]
    have hcre : ∀ i, (1 - δ ^ 2 : ℂ) • g (cre i φ) = (1 - δ ^ 2 : ℂ) • cre i (g φ)
        + (if i = u then (2 * δ ^ 2 : ℂ) • cre u (g φ) + (2 * δ : ℂ) • ann v (g φ) else 0)
        + (if i = v then (2 * δ ^ 2 : ℂ) • cre v (g φ) - (2 * δ : ℂ) • ann u (g φ) else 0) := by
      intro i
      by_cases hu : i = u
      · subst hu
        rw [ite_eq_left rfl, ite_eq_right huv, gate_cre_left huv]; module
      · by_cases hv : i = v
        · subst hv
          rw [ite_eq_right hu, ite_eq_left rfl, gate_cre_right huv]; module
        · rw [ite_eq_right hu, ite_eq_right hv, gate_cre_of_ne _ _ huv hu hv]; simp [hg]
    have h1 : (1 - δ ^ 2 : ℂ) • g (fld p (q p) φ) = 0 := by rw [(hq p).1, map_zero, smul_zero]
    rw [← h1]
    unfold fld
    rw [map_sum, smul_sum]
    have h2 : ∀ i, (1 - δ ^ 2 : ℂ) • g (p i • ann i φ + q p i • cre i φ)
        = p i • ((1 - δ ^ 2 : ℂ) • g (ann i φ)) + q p i • ((1 - δ ^ 2 : ℂ) • g (cre i φ)) := by
      intro i; rw [map_add, map_smul, map_smul]; module
    simp only [h2, hann, hcre, ha', hb', add_smul, smul_add, sum_add_distrib, ite_smul, zero_smul,
      smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
    have e1 : ∑ i, ((1 - δ ^ 2 : ℂ) * p i) • ann i (g φ)
        = ∑ i, p i • ((1 - δ ^ 2 : ℂ) • ann i (g φ)) :=
      sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    have e2 : ∑ i, ((1 - δ ^ 2 : ℂ) * q p i) • cre i (g φ)
        = ∑ i, q p i • ((1 - δ ^ 2 : ℂ) • cre i (g φ)) :=
      sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    rw [e1, e2]
    module

end FirstTriplet
