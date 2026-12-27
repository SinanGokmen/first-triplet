import FirstTriplet.FermiStep

/-!
# Allowed terms: pair creation and attraction

`pairTerm u v τ` is the term `τ (c†_u c†_v + c_v c_u)` with any real `τ`, for `u ∈ C`, `v ∉ C`.
`eqTerm u v κ` is the term `κ E`, `κ ≥ 0`, which favours equal occupation of `u` and `v`.
Both are allowed in the second level theorem.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex ComplexConjugate

namespace FirstTriplet

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma cst_eq (x y : Finset ι → ℝ) : cst x y = toC x + I • toC y := by
  ext S; simp [cst, toC]

/-- The term `τ (c†_u c†_v + c_v c_u)` with the second Taylor coefficient of its gate. -/
noncomputable def pairTerm (u v : ι) (τ : ℝ) : Op ι × Op ι :=
  (τ • pairOp u v, (τ ^ 2 / 4) • ((2 : ℝ) • eqOp u v - LinearMap.id))

/-- The term `κ E`. -/
noncomputable def eqTerm (u v : ι) (κ : ℝ) : Op ι × Op ι := (κ • eqOp u v, 0)

variable {C : Finset ι} {Λ : Finset ι → Prop}

lemma gt_pairTerm (u v : ι) (τ ε : ℝ) (x : Finset ι → ℝ) :
    gt ε (pairTerm u v τ) x = gate u v (ε * τ / 2) x := by
  rw [gt_apply, gate_apply]
  simp only [pairTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  module

lemma gt_eqTerm (u v : ι) (κ ε : ℝ) (x : Finset ι → ℝ) :
    gt ε (eqTerm u v κ) x = x + (ε * κ) • eqOp u v x := by
  rw [gt_apply]
  simp only [eqTerm, LinearMap.smul_apply, LinearMap.zero_apply]
  module

lemma eqOp_sec (u v : ι) {x : Finset ι → ℝ} (hx : x ∈ supp Λ) : eqOp u v x ∈ supp Λ := by
  rw [mem_supp] at hx ⊢
  intro S hS
  rw [eqOp_apply, hx S hS]; simp

lemma eqOp_sym (u v : ι) : Sym (eqOp u v : Op ι) := fun x y => dot_eqOp u v x y

lemma pairOp_sym (u v : ι) : Sym (pairOp u v : Op ι) := fun x y => dot_pairOp u v x y

lemma pairOp_sec {u v : ι} (huv : u ≠ v)
    (h : ∀ S : Finset ι, u ∉ S → v ∉ S → (Λ (insert u (insert v S)) ↔ Λ S))
    {x : Finset ι → ℝ} (hx : x ∈ supp Λ) : pairOp u v x ∈ supp Λ := by
  rw [mem_supp] at hx ⊢
  intro S hS
  rw [pairOp_apply, Pi.add_apply, cre_apply, cre_apply, ann_apply, ann_apply]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have h1 : v ∈ S.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    have h2 : insert u (insert v ((S.erase u).erase v)) = S := by
      rw [insert_erase h1, insert_erase hu]
    have h3 := h ((S.erase u).erase v) (by simp) (by simp)
    rw [h2] at h3
    have h4 := hx _ fun h' => hS (h3.mpr h')
    simp [hu, hv, h1, h4]
  · simp [hu, hv]
  · simp [hu, hv]
  · have h3 := h S hu hv
    have h4 := hx _ fun h' => hS (h3.mp h')
    simp [hu, hv, h4]

lemma fine_zero : Fine C Λ ((0 : Op ι), (0 : Op ι)) where
  sym1 := fun x y => by simp
  sym2 := fun x y => by simp
  flip1 := fun ψ => by simp
  flip2 := fun ψ => by simp
  sec1 := fun x _ => by simp
  sec2 := fun x _ => by simp
  keeps := ⟨1, one_pos, fun ε _ _ => by
    have h : ∀ x : Finset ι → ℝ, gt ε ((0 : Op ι), (0 : Op ι)) x = x := fun x => by
      rw [gt_apply]; simp
    exact ⟨fun x y hxy => by rw [h, h]; exact hxy, fun x hx => by rwa [h] at hx⟩⟩

/-- Pair creation between the two classes is an allowed term. -/
theorem fine_pairTerm {u v : ι} {τ : ℝ} (h : τ ≠ 0 → u ∈ C ∧ v ∉ C ∧
    ∀ S : Finset ι, u ∉ S → v ∉ S → (Λ (insert u (insert v S)) ↔ Λ S)) :
    Fine C Λ (pairTerm u v τ) := by
  by_cases hτ : τ = 0
  · have : pairTerm u v τ = ((0 : Op ι), (0 : Op ι)) := by
      simp [pairTerm, hτ]
    rw [this]; exact fine_zero
  obtain ⟨hu, hv, hΛ⟩ := h hτ
  have huv : u ≠ v := fun h' => hv (h' ▸ hu)
  constructor
  case sym1 =>
    intro x y
    simp only [pairTerm, LinearMap.smul_apply, dotProduct_smul, smul_dotProduct, dot_pairOp]
  case sym2 =>
    intro x y
    simp only [pairTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct, dot_eqOp]
  case flip1 =>
    intro ψ
    simp only [pairTerm, LinearMap.smul_apply, flipF_pairOp hu hv, map_smul]
  case flip2 =>
    intro ψ
    simp only [pairTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      flipF_eqOp, map_smul, map_sub]
  case sec1 => exact fun x hx => (supp Λ).smul_mem _ (pairOp_sec huv hΛ hx)
  case sec2 =>
    exact fun x hx => (supp Λ).smul_mem _ ((supp Λ).sub_mem ((supp Λ).smul_mem _ (eqOp_sec u v hx))
      hx)
  case keeps =>
    refine ⟨1 / |τ|, by positivity, fun ε h0 hε => ?_⟩
    have hδ : (ε * τ / 2) ^ 2 < 1 := by
      have h1 : ε * |τ| ≤ 1 := by
        rw [le_div_iff₀ (abs_pos.mpr hτ)] at hε; exact hε
      have h2 : |ε * τ / 2| < 1 := by
        rw [abs_div, abs_mul, abs_of_nonneg h0, abs_two]; linarith
      exact (sq_lt_one_iff_abs_lt_one _).mpr h2
    constructor
    · intro x y hxy
      rw [gt_pairTerm, gt_pairTerm]
      have h1 := hxy.gate huv hδ
      rw [cst_eq, map_add, map_smul, gate_toC, gate_toC, ← cst_eq] at h1
      exact h1
    · intro x hx
      rw [gt_pairTerm] at hx
      have h1 := gate_gate_neg huv (ε * τ / 2) x
      rw [hx, map_zero] at h1
      have h2 : (1 - (ε * τ / 2) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      exact (smul_eq_zero.mp h1.symm).resolve_left h2

/-- Attraction between two modes is an allowed term. -/
theorem fine_eqTerm (u v : ι) {κ : ℝ} (hκ : 0 ≤ κ) : Fine C Λ (eqTerm u v κ) := by
  constructor
  case sym1 =>
    intro x y
    simp only [eqTerm, LinearMap.smul_apply, dotProduct_smul, smul_dotProduct, dot_eqOp]
  case sym2 => intro x y; simp [eqTerm]
  case flip1 =>
    intro ψ
    simp only [eqTerm, LinearMap.smul_apply, flipF_eqOp, map_smul]
  case flip2 => intro ψ; simp [eqTerm]
  case sec1 => exact fun x hx => (supp Λ).smul_mem _ (eqOp_sec u v hx)
  case sec2 => intro x _; simp [eqTerm]
  case keeps =>
    refine ⟨1, one_pos, fun ε h0 _ => ⟨fun x y hxy => ?_, fun x hx => ?_⟩⟩
    · rw [gt_eqTerm, gt_eqTerm]
      have h1 := hxy.eq_gate u v (mul_nonneg h0 hκ)
      have h2 : cst x y + ((ε * κ : ℝ) : ℂ) • eqOp u v (cst x y)
          = cst (x + (ε * κ) • eqOp u v x) (y + (ε * κ) • eqOp u v y) := by
        rw [cst_eq, map_add, map_smul, eqOp_toC, eqOp_toC, cst_eq]
        ext S; simp [toC]; ring
      rw [h2] at h1; exact h1
    · rw [gt_eqTerm] at hx
      ext S
      have h1 := congrFun hx S
      rw [Pi.add_apply, Pi.smul_apply, eqOp_apply, smul_eq_mul, Pi.zero_apply] at h1
      have h2 := mul_nonneg h0 hκ
      split_ifs at h1
      · have h3 : (1 + ε * κ) * x S = 0 := by linarith
        exact (mul_eq_zero.mp h3).resolve_left (by linarith)
      · simpa using h1

end FirstTriplet
