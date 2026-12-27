import FirstTriplet.Matching
import FirstTriplet.Poly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quadratic forms on fermionic states

For a matching state `φ` the weighted state `wt φ x = φ · x` is an ordinary state of `ι` two-level
systems.  If `x + I y` is in the class `LYf`, then the polynomial of `wt φ x + I wt φ y` has the
Lee–Yang property.  This gives nonnegative quadratic forms, a bound on all amplitudes by the
amplitude of the vacuum, and rigidity.
-/

set_option linter.unusedSectionVars false

open Finset Function Complex ComplexConjugate

namespace FirstTriplet

/-! ### A bound on the coefficients of a polynomial without zeros in the unit disc -/

lemma norm_coeff_le {Q : Polynomial ℂ} {n : ℕ} (hn : Q.natDegree ≤ n)
    (h : ∀ t : ℂ, ‖t‖ < 1 → Q.eval t ≠ 0) : ‖Q.coeff n‖ ≤ ‖Q.coeff 0‖ := by
  by_cases h0 : Q.coeff n = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have hdeg : Q.natDegree = n := le_antisymm hn (Polynomial.le_natDegree_of_ne_zero h0)
  have hQ : Q ≠ 0 := fun h1 => h0 (by rw [h1, Polynomial.coeff_zero])
  have hs := IsAlgClosed.splits Q
  rw [hs.coeff_zero_eq_leadingCoeff_mul_prod_roots, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, Polynomial.leadingCoeff, hdeg, Multiset.norm_prod]
  refine le_mul_of_one_le_right (norm_nonneg _) ?_
  have h1 : ∀ x ∈ Q.roots.map norm, (1 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    by_contra hlt
    push Not at hlt
    exact h r hlt ((Polynomial.mem_roots hQ).mp hr)
  generalize Q.roots.map norm = s at h1
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have h2 := h1 a (Multiset.mem_cons_self a s)
    have h3 := ih fun x hx => h1 x (Multiset.mem_cons_of_mem hx)
    nlinarith

section Bound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a real state with the Lee–Yang property every amplitude is bounded by the amplitude of the
empty configuration. -/
theorem LY.abs_le {p : Finset V → ℝ} (h : LY p 0) (S : Finset V) : |p S| ≤ |p ∅| := by
  set Q : Polynomial ℂ := ∑ T ∈ S.powerset, Polynomial.C (p T : ℂ) * Polynomial.X ^ T.card with hQ
  have h1 : Q.natDegree ≤ S.card := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T hT => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (card_le_card (mem_powerset.mp hT))
  have h2 : ∀ t : ℂ, ‖t‖ < 1 → Q.eval t ≠ 0 := by
    intro t ht
    have h3 := h (fun i => if i ∈ S then t else 0) fun i => by
      split_ifs
      · exact ht
      · simp
    unfold cpoly at h3
    rw [poly_zero, mul_zero, add_zero, poly_indicator] at h3
    rw [hQ, Polynomial.eval_finsetSum]
    simpa using h3
  have hc : ∀ n, Q.coeff n = ∑ T ∈ S.powerset, if n = T.card then (p T : ℂ) else 0 := by
    intro n
    rw [hQ, Polynomial.finsetSum_coeff]
    exact sum_congr rfl fun T _ => Polynomial.coeff_C_mul_X_pow _ _ _
  have h3 : Q.coeff S.card = p S := by
    rw [hc, sum_eq_single S]
    · simp
    · intro T hT hne
      rw [ite_eq_right]
      intro h4
      exact hne (eq_of_subset_of_card_le (mem_powerset.mp hT) h4.le)
    · intro h4; exact absurd (mem_powerset.mpr (Subset.refl S)) h4
  have h4 : Q.coeff 0 = p ∅ := by
    rw [hc, sum_eq_single ∅]
    · simp
    · intro T _ hne
      rw [ite_eq_right]
      intro h5
      exact hne (card_eq_zero.mp h5.symm)
    · intro h5; exact absurd (mem_powerset.mpr (empty_subset S)) h5
  have h5 := norm_coeff_le h1 h2
  rw [h3, h4, norm_real, norm_real] at h5
  exact h5

/-- Torus identity for states that are even or odd under the complement. -/
lemma poly_hiF_torus' {ψ : Finset V → ℝ} {c : ℝ} (hc : c * c = 1) (hψ : flip ψ = c • ψ) (i : V)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    poly (hiF i ψ) z = c * ((∏ k ∈ univ.erase i, z k) * conj (poly (loF i ψ) z)) := by
  have hc0 : c ≠ 0 := fun h => by rw [h] at hc; norm_num at hc
  unfold poly
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun S _ _ => univ.erase i \ S) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro S _ hS T _ hT hST
    have hS' : i ∉ S := by by_contra h; simp [hiF, h] at hS
    have hT' : i ∉ T := by by_contra h; simp [hiF, h] at hT
    have aux : ∀ U : Finset V, i ∉ U → univ.erase i \ (univ.erase i \ U) = U := by
      intro U hU
      exact Finset.sdiff_sdiff_eq_self (fun x hx => by
        simp; rintro rfl; exact hU hx)
    rw [← aux S hS', ← aux T hT', hST]
  · intro T _ hT
    have hT' : i ∉ T := by by_contra h; simp [loF, h] at hT
    have hsub : T ⊆ univ.erase i := fun x hx => by simp; rintro rfl; exact hT' hx
    refine ⟨univ.erase i \ T, mem_univ _, ?_, Finset.sdiff_sdiff_eq_self hsub⟩
    have hi : i ∉ univ.erase i \ T := by simp
    have e : insert i (univ.erase i \ T) = Tᶜ := by
      ext x; by_cases hx : x = i
      · subst hx; simp [hT']
      · simp [hx]
    have hv : ψ T ≠ 0 := by
      intro h0; apply hT; simp [loF, hT', h0]
    have hv' : ψ Tᶜ = c * ψ T := congrFun hψ T
    have hz0 : ∀ k, z k ≠ 0 := fun k => by
      rw [← norm_pos_iff, hz k]; exact one_pos
    simp only [hiF, hi, ite_false, e, hv']
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero hc0 hv)
      (Finset.prod_ne_zero_iff.mpr fun k _ => hz0 k)
  · intro S _ hS
    have hS' : i ∉ S := by by_contra h; simp [hiF, h] at hS
    have hsub : S ⊆ univ.erase i := fun x hx => by simp; rintro rfl; exact hS' hx
    have hi : i ∉ univ.erase i \ S := by simp
    have e : (univ.erase i \ S)ᶜ = insert i S := by
      ext x; by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    have hv' : ψ (insert i S) = c * ψ (univ.erase i \ S) := by
      rw [← e]; exact congrFun hψ _
    simp only [hiF, loF, hi, hS', ite_false, hv', map_mul, Complex.conj_ofReal, map_prod,
      ofReal_mul]
    rw [← Finset.prod_sdiff hsub]
    have hc' : ∀ k, z k * conj (z k) = 1 := fun k => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz k]; norm_num
    have : (∏ k ∈ univ.erase i \ S, z k) * ∏ k ∈ univ.erase i \ S, conj (z k) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => hc' k
    linear_combination (-(c : ℂ) * (ψ (univ.erase i \ S) : ℂ) * ∏ k ∈ S, z k) * this

end Bound

/-! ### Weighted states -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The complex state `x + I y`. -/
noncomputable def cst (x y : Finset ι → ℝ) : Finset ι → ℂ := fun S => (x S : ℂ) + I * (y S : ℂ)

/-- Pointwise product with a real test state. -/
def wt (φ : Finset ι → ℝ) : (Finset ι → ℝ) →ₗ[ℝ] (Finset ι → ℝ) where
  toFun x S := φ S * x S
  map_add' x y := by ext S; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma wt_apply (φ x : Finset ι → ℝ) (S : Finset ι) : wt φ x S = φ S * x S := rfl

lemma cpoly_wt (φ x y : Finset ι → ℝ) (z : ι → ℂ) :
    cpoly (wt φ x) (wt φ y) z = dia z (toC φ) ⬝ᵥ cst x y := by
  unfold cpoly poly dotProduct
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [wt_apply, wt_apply, dia_apply]
  unfold toC cst
  push_cast; ring

lemma ly_wt {C : Finset ι} {φ : Finset ι → ℝ} (hφ : Match C φ) {x y : Finset ι → ℝ}
    (h : LYf (cst x y)) : LY (wt φ x) (wt φ y) := by
  intro z hz
  rw [cpoly_wt]
  exact h _ (hφ.gauss.dia fun i => (hz i).le)

lemma flip_wt {C : Finset ι} {φ x : Finset ι → ℝ} {c : ℝ} (hφ : flipF C φ = c • φ)
    (hx : flipF C x = x) : flip (wt φ x) = c • wt φ x := by
  ext S
  have h1 := congrFun hφ S
  have h2 := congrFun hx S
  rw [flipF_apply] at h1 h2
  rw [Pi.smul_apply, smul_eq_mul] at h1
  change φ Sᶜ * x Sᶜ = c * (φ S * x S)
  have h3 := sig_sq C S
  set σ := ∏ i ∈ S, (cls C i * jw ℝ i univ)
  calc φ Sᶜ * x Sᶜ = (σ * σ) * (φ Sᶜ * x Sᶜ) := by rw [h3, one_mul]
    _ = (σ * φ Sᶜ) * (σ * x Sᶜ) := by ring
    _ = c * (φ S * x S) := by rw [h1, h2]; ring

/-- The linear functional `x ↦ lo` of the weighted polynomial. -/
noncomputable def aForm (φ : Finset ι → ℝ) (i : ι) (z : ι → ℂ) : (Finset ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := poly (loF i (wt φ x)) z
  map_add' x y := by rw [map_add, loF_add, poly_add]
  map_smul' c x := by rw [map_smul, loF_smul, poly_smul, RingHom.id_apply, real_smul]

/-- The linear functional `x ↦ hi` of the weighted polynomial. -/
noncomputable def bForm (φ : Finset ι → ℝ) (i : ι) (z : ι → ℂ) : (Finset ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := poly (hiF i (wt φ x)) z
  map_add' x y := by rw [map_add, hiF_add, poly_add]
  map_smul' c x := by rw [map_smul, hiF_smul, poly_smul, RingHom.id_apply, real_smul]

lemma aForm_apply (φ x : Finset ι → ℝ) (i : ι) (z : ι → ℂ) :
    aForm φ i z x = poly (loF i (wt φ x)) z := rfl

lemma bForm_apply (φ x : Finset ι → ℝ) (i : ι) (z : ι → ℂ) :
    bForm φ i z x = poly (hiF i (wt φ x)) z := rfl

lemma norm_bForm_le {C : Finset ι} {φ : Finset ι → ℝ} (hφ : Match C φ) {x y : Finset ι → ℝ}
    (h : LYf (cst x y)) (i : ι) {z : ι → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    ‖bForm φ i z x + I * bForm φ i z y‖ ≤ ‖aForm φ i z x + I * aForm φ i z y‖ :=
  (ly_wt hφ h).norm_hi_le_norm_lo i fun k => (hz k).le

/-- On even states and on the torus the two functionals are related by complex conjugation. -/
lemma bForm_eq {C : Finset ι} {φ x : Finset ι → ℝ} {c : ℝ} (hc : c * c = 1)
    (hφ : flipF C φ = c • φ) (hx : flipF C x = x) (i : ι) {z : ι → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    bForm φ i z x = c * ((∏ k ∈ univ.erase i, z k) * conj (aForm φ i z x)) :=
  poly_hiF_torus' hc (flip_wt hφ hx) i hz

lemma aForm_conj (φ x : Finset ι → ℝ) (i : ι) (z : ι → ℂ) :
    aForm φ i (fun k => conj (z k)) x = conj (aForm φ i z x) := poly_conj _ _

/-- Rigidity for the weighted polynomials. -/
theorem wt_rigid {C : Finset ι} {φ G x : Finset ι → ℝ} (hφ : Match C φ) (hG : flipF C G = G)
    (hx : flipF C x = x) (hG0 : G ∅ ≠ 0)
    (h : ∀ i z, (∀ k, ‖z k‖ = 1) →
      conj (aForm φ i z G) * aForm φ i z x = conj (bForm φ i z G) * bForm φ i z x) (S : Finset ι) :
    φ S * x S = (x ∅ / G ∅) * (φ S * G S) := by
  obtain ⟨c, hc, hcφ⟩ := hφ.flip
  have h1 : ∀ i z, poly (loF i (wt φ G)) z * poly (hiF i (wt φ x)) z
      = poly (hiF i (wt φ G)) z * poly (loF i (wt φ x)) z := by
    intro i z
    refine sub_eq_zero.mp (eq_zero_of_torus (g := fun z => poly (loF i (wt φ G)) z
      * poly (hiF i (wt φ x)) z - poly (hiF i (wt φ G)) z * poly (loF i (wt φ x)) z) ?_ ?_ z)
    · intro z k
      refine ⟨poly (loF k (loF i (wt φ G))) z * poly (loF k (hiF i (wt φ x))) z
          - poly (loF k (hiF i (wt φ G))) z * poly (loF k (loF i (wt φ x))) z,
        poly (loF k (loF i (wt φ G))) z * poly (hiF k (hiF i (wt φ x))) z
          + poly (hiF k (loF i (wt φ G))) z * poly (loF k (hiF i (wt φ x))) z
          - poly (loF k (hiF i (wt φ G))) z * poly (hiF k (loF i (wt φ x))) z
          - poly (hiF k (hiF i (wt φ G))) z * poly (loF k (loF i (wt φ x))) z,
        poly (hiF k (loF i (wt φ G))) z * poly (hiF k (hiF i (wt φ x))) z
          - poly (hiF k (hiF i (wt φ G))) z * poly (hiF k (loF i (wt φ x))) z, fun t => ?_⟩
      simp only [poly_update]; ring
    · intro z hz
      have e1 := bForm_eq hc hcφ hG i hz
      have e2 := bForm_eq hc hcφ hx i hz
      have e3 := h i z hz
      have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
      have hZ : (∏ k ∈ univ.erase i, z k) * conj (∏ k ∈ univ.erase i, z k) = 1 := by
        rw [map_prod, ← prod_mul_distrib]
        exact prod_eq_one fun k _ => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz k]; norm_num
      set Z := ∏ k ∈ univ.erase i, z k
      change aForm φ i z G * bForm φ i z x - bForm φ i z G * aForm φ i z x = 0
      rw [e1, e2] at e3 ⊢
      simp only [map_mul, conj_ofReal, conj_conj] at e3
      have e4 : conj (aForm φ i z G) * aForm φ i z x = aForm φ i z G * conj (aForm φ i z x) := by
        rw [e3]
        linear_combination (aForm φ i z G * conj (aForm φ i z x)) * (Z * conj Z) * hc'
          + (aForm φ i z G * conj (aForm φ i z x)) * hZ
      linear_combination -(c : ℂ) * Z * e4
  have h2 : wt φ G ∅ ≠ 0 := by rw [wt_apply, hφ.one, one_mul]; exact hG0
  have h3 := congrFun (rigidity h2 h1) S
  rw [Pi.smul_apply, smul_eq_mul, wt_apply, wt_apply, wt_apply, wt_apply, hφ.one, one_mul,
    one_mul] at h3
  exact h3

end FirstTriplet
