import FirstTriplet.Fock

/-!
# Creation and annihilation of pairs

For two different modes `u`, `v` let `K = c†_u c†_v + c_v c_u` (`pairOp`) and let `E = K²` be the
projection onto the configurations in which `u` and `v` are both occupied or both empty (`eqOp`).
The gate `(1 - δ²) + 2 δ K + 2 δ² K²` is, up to a positive factor, `exp (τ K)` with
`δ = tanh (τ / 2)`.  It acts on the field operators by a hyperbolic rotation.
-/

set_option linter.unusedSectionVars false

open Finset Function

open scoped symmDiff

namespace FirstTriplet

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {𝕜 : Type*} [CommRing 𝕜]

/-- `c†_u c†_v + c_v c_u`. -/
def pairOp (u v : ι) : (Finset ι → 𝕜) →ₗ[𝕜] (Finset ι → 𝕜) :=
  cre u ∘ₗ cre v + ann v ∘ₗ ann u

/-- Projection onto the configurations in which `u` and `v` are both occupied or both empty. -/
def eqOp (u v : ι) : (Finset ι → 𝕜) →ₗ[𝕜] (Finset ι → 𝕜) where
  toFun ψ S := if (u ∈ S ↔ v ∈ S) then ψ S else 0
  map_add' ψ φ := by ext S; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma pairOp_apply (u v : ι) (ψ : Finset ι → 𝕜) :
    pairOp u v ψ = cre u (cre v ψ) + ann v (ann u ψ) := rfl

lemma eqOp_apply (u v : ι) (ψ : Finset ι → 𝕜) (S : Finset ι) :
    eqOp u v ψ S = if (u ∈ S ↔ v ∈ S) then ψ S else 0 := rfl

lemma pairOp_swap (u v : ι) (ψ : Finset ι → 𝕜) : pairOp v u ψ = -pairOp u v ψ := by
  rw [pairOp_apply, pairOp_apply, cre_cre v u, ann_ann u v]; abel

lemma eqOp_swap (u v : ι) : (eqOp v u : (Finset ι → 𝕜) →ₗ[𝕜] _) = eqOp u v := by
  refine LinearMap.ext fun ψ => funext fun S => ?_
  rw [eqOp_apply, eqOp_apply]
  exact ite_congr (propext ⟨Iff.symm, Iff.symm⟩) (fun _ => rfl) (fun _ => rfl)

lemma eqOp_pairOp {u v : ι} (_huv : u ≠ v) (ψ : Finset ι → 𝕜) :
    eqOp u v (pairOp u v ψ) = pairOp u v ψ := by
  ext S
  rw [eqOp_apply]
  split_ifs with h
  · rfl
  · rw [pairOp_apply, Pi.add_apply, cre_apply, cre_apply, ann_apply, ann_apply]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [hu, hv] at h
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv] at h

/-- `K² = E`. -/
lemma pairOp_pairOp {u v : ι} (huv : u ≠ v) (ψ : Finset ι → 𝕜) :
    pairOp u v (pairOp u v ψ) = eqOp u v ψ := by
  ext S
  rw [eqOp_apply]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have e1 : u ∉ (S.erase u).erase v := by simp
    have e2 : v ∉ (S.erase u).erase v := by simp
    have e3 : v ∈ S.erase u := by simp [hv, huv.symm]
    have e4 : u ∉ insert v ((S.erase u).erase v) := by simp [huv]
    have e5 : insert v ((S.erase u).erase v) = S.erase u := insert_erase e3
    simp only [pairOp_apply, Pi.add_apply, cre_apply, ann_apply, hu, hv, e1, e2, e3, ite_true,
      ite_false, iff_self, add_zero, zero_add, e5, notMem_erase, insert_erase hu]
    rw [jw_erase_self, jw_erase_self]
    calc _ = (jw 𝕜 u S * jw 𝕜 u S) * (jw 𝕜 v (S.erase u) * jw 𝕜 v (S.erase u)) * ψ S := by ring
      _ = ψ S := by rw [jw_sq, jw_sq]; ring
  · simp [pairOp_apply, cre_apply, ann_apply, hu, hv]
  · simp [pairOp_apply, cre_apply, ann_apply, hu, hv]
  · have e1 : u ∉ insert v S := by simp [hu, huv]
    have e2 : v ∈ insert u (insert v S) := by simp
    have e3 : (insert u (insert v S)).erase u = insert v S := erase_insert e1
    have e4 : (insert v S).erase v = S := erase_insert hv
    simp only [pairOp_apply, Pi.add_apply, cre_apply, ann_apply, hu, hv, e1, e2, e3, e4, ite_true,
      ite_false, iff_self, add_zero, zero_add, mem_insert_self, jw_insert_self]
    calc _ = (jw 𝕜 v S * jw 𝕜 v S) * (jw 𝕜 u (insert v S) * jw 𝕜 u (insert v S)) * ψ S := by ring
      _ = ψ S := by rw [jw_sq, jw_sq]; ring

lemma pairOp_eqOp {u v : ι} (huv : u ≠ v) (ψ : Finset ι → 𝕜) :
    pairOp u v (eqOp u v ψ) = pairOp u v ψ := by
  rw [← pairOp_pairOp huv, pairOp_pairOp huv, eqOp_pairOp huv]

lemma eqOp_eqOp (u v : ι) (ψ : Finset ι → 𝕜) : eqOp u v (eqOp u v ψ) = eqOp u v ψ := by
  ext S; simp only [eqOp_apply]; split_ifs <;> rfl

/-! ### Commutation with the field operators -/

section Comm

variable {u v : ι} (huv : u ≠ v) (φ : Finset ι → 𝕜)

include huv

lemma pairOp_ann_left : pairOp u v (ann u φ) = ann u (pairOp u v φ) - cre v φ := by
  simp only [pairOp_apply, map_add]
  rw [ann_self, map_zero, ann_cre_self, ann_cre_of_ne huv, ann_ann u v, ann_self, map_zero]
  simp

lemma pairOp_ann_right : pairOp u v (ann v φ) = ann v (pairOp u v φ) + cre u φ := by
  have h := pairOp_ann_left huv.symm φ
  rw [pairOp_swap, pairOp_swap u v φ, map_neg] at h
  rw [← neg_inj, h]; abel

lemma pairOp_cre_left : pairOp u v (cre u φ) = cre u (pairOp u v φ) + ann v φ := by
  simp only [pairOp_apply, map_add]
  rw [cre_self, ann_cre_self, cre_cre v u, map_neg, cre_self, map_sub, ann_cre_of_ne huv.symm]
  simp [add_comm]

lemma pairOp_cre_right : pairOp u v (cre v φ) = cre v (pairOp u v φ) - ann u φ := by
  have h := pairOp_cre_left huv.symm φ
  rw [pairOp_swap, pairOp_swap u v φ, map_neg] at h
  rw [← neg_inj, h]; abel

lemma cre_ann_pairOp : cre v (ann u (pairOp u v φ)) = 0 := by
  rw [pairOp_apply, map_add, ann_cre_self, ann_cre_of_ne huv, ann_ann u v, ann_self, map_zero,
    neg_zero, add_zero, map_sub, cre_self, map_neg, map_neg, cre_cre v u, cre_self]
  simp

lemma ann_pairOp_left : ann u (pairOp u v φ) = cre v (eqOp u v φ) := by
  have h1 := pairOp_cre_right huv (pairOp u v φ)
  have h2 : pairOp u v (cre v (pairOp u v φ)) = 0 := by
    rw [pairOp_apply, cre_self, map_zero, ann_cre_of_ne huv, map_neg, cre_ann_pairOp huv]
    simp only [zero_add, neg_eq_zero]
    exact map_zero _
  rw [h2, pairOp_pairOp huv] at h1
  exact (sub_eq_zero.mp h1.symm).symm

lemma ann_eqOp_left : ann u (eqOp u v φ) = cre v (pairOp u v φ) := by
  have h := ann_pairOp_left huv (pairOp u v φ)
  rwa [pairOp_pairOp huv, eqOp_pairOp huv] at h

lemma ann_pairOp_right : ann v (pairOp u v φ) = -cre u (eqOp u v φ) := by
  have h := ann_pairOp_left huv.symm φ
  rw [pairOp_swap, eqOp_swap u v, map_neg] at h
  rw [← h, neg_neg]

lemma ann_eqOp_right : ann v (eqOp u v φ) = -cre u (pairOp u v φ) := by
  have h := ann_pairOp_right huv (pairOp u v φ)
  rwa [pairOp_pairOp huv, eqOp_pairOp huv] at h

end Comm

lemma pairOp_ann_of_ne {u v i : ι} (hu : i ≠ u) (hv : i ≠ v) (φ : Finset ι → 𝕜) :
    pairOp u v (ann i φ) = ann i (pairOp u v φ) := by
  simp only [pairOp_apply, map_add]
  rw [ann_cre_of_ne hu, ann_cre_of_ne hv, map_neg, neg_neg, ann_ann i v, ann_ann i u, map_neg,
    neg_neg]

lemma pairOp_cre_of_ne {u v i : ι} (hu : i ≠ u) (hv : i ≠ v) (φ : Finset ι → 𝕜) :
    pairOp u v (cre i φ) = cre i (pairOp u v φ) := by
  simp only [pairOp_apply, map_add]
  rw [ann_cre_of_ne hu.symm, map_neg, ann_cre_of_ne hv.symm, neg_neg, cre_cre v i, map_neg,
    cre_cre u i, neg_neg]

lemma eqOp_ann_of_ne {u v i : ι} (huv : u ≠ v) (hu : i ≠ u) (hv : i ≠ v) (φ : Finset ι → 𝕜) :
    eqOp u v (ann i φ) = ann i (eqOp u v φ) := by
  rw [← pairOp_pairOp huv, ← pairOp_pairOp huv, pairOp_ann_of_ne hu hv, pairOp_ann_of_ne hu hv]

lemma eqOp_cre_of_ne {u v i : ι} (huv : u ≠ v) (hu : i ≠ u) (hv : i ≠ v) (φ : Finset ι → 𝕜) :
    eqOp u v (cre i φ) = cre i (eqOp u v φ) := by
  rw [← pairOp_pairOp huv, ← pairOp_pairOp huv, pairOp_cre_of_ne hu hv, pairOp_cre_of_ne hu hv]

/-! ### Symmetry -/

lemma dot_pairOp (u v : ι) (φ ψ : Finset ι → 𝕜) :
    φ ⬝ᵥ pairOp u v ψ = pairOp u v φ ⬝ᵥ ψ := by
  rw [pairOp_apply, pairOp_apply, dotProduct_add, add_dotProduct, dot_cre, dot_cre, dot_ann,
    dot_ann, add_comm]

lemma dot_eqOp (u v : ι) (φ ψ : Finset ι → 𝕜) : φ ⬝ᵥ eqOp u v ψ = eqOp u v φ ⬝ᵥ ψ := by
  unfold dotProduct
  refine sum_congr rfl fun S _ => ?_
  rw [eqOp_apply, eqOp_apply]; split_ifs <;> simp

/-! ### The gate -/

/-- The pair gate `(1 - δ²) + 2 δ K + 2 δ² K²`. -/
def gate (u v : ι) (δ : 𝕜) : (Finset ι → 𝕜) →ₗ[𝕜] (Finset ι → 𝕜) :=
  (1 - δ ^ 2) • LinearMap.id + (2 * δ) • pairOp u v + (2 * δ ^ 2) • eqOp u v

lemma gate_apply (u v : ι) (δ : 𝕜) (φ : Finset ι → 𝕜) :
    gate u v δ φ = (1 - δ ^ 2) • φ + (2 * δ) • pairOp u v φ + (2 * δ ^ 2) • eqOp u v φ := rfl

lemma dot_gate (u v : ι) (δ : 𝕜) (φ ψ : Finset ι → 𝕜) :
    φ ⬝ᵥ gate u v δ ψ = gate u v δ φ ⬝ᵥ ψ := by
  rw [gate_apply, gate_apply]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, dot_pairOp, dot_eqOp]

lemma gate_gate_neg {u v : ι} (huv : u ≠ v) (δ : 𝕜) (φ : Finset ι → 𝕜) :
    gate u v (-δ) (gate u v δ φ) = ((1 - δ ^ 2) ^ 2) • φ := by
  simp only [gate_apply, map_add, map_smul, pairOp_pairOp huv, pairOp_eqOp huv, eqOp_pairOp huv,
    eqOp_eqOp]
  module

section GateComm

variable {u v : ι} (huv : u ≠ v) (δ : 𝕜) (φ : Finset ι → 𝕜)

include huv

lemma gate_ann_left : (1 - δ ^ 2) • gate u v δ (ann u φ)
    = (1 + δ ^ 2) • ann u (gate u v δ φ) - (2 * δ) • cre v (gate u v δ φ) := by
  have h : eqOp u v (ann u φ) = ann u φ - cre v (pairOp u v φ) := by
    rw [← pairOp_pairOp huv, pairOp_ann_left huv, map_sub, pairOp_ann_left huv,
      pairOp_cre_right huv, pairOp_pairOp huv, ann_eqOp_left huv]
    abel
  simp only [gate_apply, map_add, map_smul, h, pairOp_ann_left huv, ann_pairOp_left huv,
    ann_eqOp_left huv]
  module

lemma gate_ann_right : (1 - δ ^ 2) • gate u v δ (ann v φ)
    = (1 + δ ^ 2) • ann v (gate u v δ φ) + (2 * δ) • cre u (gate u v δ φ) := by
  have h : eqOp u v (ann v φ) = ann v φ + cre u (pairOp u v φ) := by
    rw [← pairOp_pairOp huv, pairOp_ann_right huv, map_add, pairOp_ann_right huv,
      pairOp_cre_left huv, pairOp_pairOp huv, ann_eqOp_right huv]
    abel
  simp only [gate_apply, map_add, map_smul, h, pairOp_ann_right huv, ann_pairOp_right huv,
    ann_eqOp_right huv]
  module

lemma gate_cre_left : (1 - δ ^ 2) • gate u v δ (cre u φ)
    = (1 + δ ^ 2) • cre u (gate u v δ φ) + (2 * δ) • ann v (gate u v δ φ) := by
  have h : eqOp u v (cre u φ) = cre u (eqOp u v φ) + (2 : 𝕜) • ann v (pairOp u v φ) + cre u φ := by
    rw [← pairOp_pairOp huv, pairOp_cre_left huv, map_add, pairOp_cre_left huv,
      pairOp_ann_right huv, pairOp_pairOp huv]
    module
  simp only [gate_apply, map_add, map_smul, h, pairOp_cre_left huv, ann_pairOp_right huv,
    ann_eqOp_right huv]
  module

lemma gate_cre_right : (1 - δ ^ 2) • gate u v δ (cre v φ)
    = (1 + δ ^ 2) • cre v (gate u v δ φ) - (2 * δ) • ann u (gate u v δ φ) := by
  have h : eqOp u v (cre v φ) = cre v (eqOp u v φ) - (2 : 𝕜) • ann u (pairOp u v φ) + cre v φ := by
    rw [← pairOp_pairOp huv, pairOp_cre_right huv, map_sub, pairOp_cre_right huv,
      pairOp_ann_left huv, pairOp_pairOp huv]
    module
  simp only [gate_apply, map_add, map_smul, h, pairOp_cre_right huv, ann_pairOp_left huv,
    ann_eqOp_left huv]
  module

omit huv in
lemma gate_ann_of_ne (huv : u ≠ v) {i : ι} (hu : i ≠ u) (hv : i ≠ v) :
    gate u v δ (ann i φ) = ann i (gate u v δ φ) := by
  simp only [gate_apply, map_add, map_smul, pairOp_ann_of_ne hu hv, eqOp_ann_of_ne huv hu hv]

omit huv in
lemma gate_cre_of_ne (huv : u ≠ v) {i : ι} (hu : i ≠ u) (hv : i ≠ v) :
    gate u v δ (cre i φ) = cre i (gate u v δ φ) := by
  simp only [gate_apply, map_add, map_smul, pairOp_cre_of_ne hu hv, eqOp_cre_of_ne huv hu hv]

end GateComm

/-! ### Real and complex states -/

lemma pairOp_toC (u v : ι) (ψ : Finset ι → ℝ) : pairOp u v (toC ψ) = toC (pairOp u v ψ) := by
  rw [pairOp_apply, pairOp_apply, cre_toC, cre_toC, ann_toC, ann_toC]
  ext S; simp [toC]

lemma eqOp_toC (u v : ι) (ψ : Finset ι → ℝ) : eqOp u v (toC ψ) = toC (eqOp u v ψ) := by
  ext S; simp only [toC, eqOp_apply]; split_ifs <;> simp

lemma gate_toC (u v : ι) (δ : ℝ) (ψ : Finset ι → ℝ) :
    gate u v (δ : ℂ) (toC ψ) = toC (gate u v δ ψ) := by
  rw [gate_apply, gate_apply, pairOp_toC, eqOp_toC]
  ext S; simp [toC]

end FirstTriplet
