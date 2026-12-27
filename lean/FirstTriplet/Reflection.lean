import FirstTriplet.Variational
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Reflection positivity (Lieb's inequality) for real matrices

A real matrix `X` is written as `X = ∑ k, a k ⊗ b k` with two families of vectors that have the
same Gram matrix (`exists_balanced`).  The matrices `P = ∑ k, a k ⊗ a k` and `Q = ∑ k, b k ⊗ b k`
have the same norm as `X`, and for an energy of the form

`energy X = ⟨X, (K ⊗ 1 + 1 ⊗ K) X⟩ - ∑ x, U x ∑ α γ, D x α * D x γ * X α γ ^ 2`,  `U x ≥ 0`,

one has `energy P + energy Q ≤ 2 * energy X` (`energy_le`).
-/

set_option linter.unusedSectionVars false

open Finset

namespace FirstTriplet

variable {κ : Type*} [Fintype κ]

/-! ### Balanced factorisation -/

/-- The matrix `∑ k, a k ⊗ b k`. -/
def outer (a b : κ → κ → ℝ) : κ → κ → ℝ := fun α γ => ∑ k, a k α * b k γ

/-- **Spectral theorem** for a real symmetric matrix, with plain functions. -/
theorem exists_eigenbasis [DecidableEq κ] {M : Matrix κ κ ℝ} (hM : M.transpose = M) :
    ∃ (lam : κ → ℝ) (v : κ → κ → ℝ), (∀ k l, v k ⬝ᵥ v l = if k = l then 1 else 0) ∧
      (∀ k, M.mulVec (v k) = lam k • v k) ∧
      ∀ γ δ, ∑ k, v k γ * v k δ = if γ = δ then 1 else 0 := by
  have hH : M.IsHermitian := by
    change M.conjTranspose = M
    rw [← hM]; ext i j; simp [Matrix.conjTranspose_apply, ← congrFun (congrFun hM i) j]
  refine ⟨hH.eigenvalues, fun k => ⇑(hH.eigenvectorBasis k), ?_, ?_, ?_⟩
  · intro k l
    have h1 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal l k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [star_trivial] at h1
    rw [h1]; simp only [eq_comm]
  · exact fun k => hH.mulVec_eigenvectorBasis k
  · intro γ δ
    have h1 := hH.eigenvectorBasis.sum_inner_mul_inner (EuclideanSpace.single γ (1 : ℝ))
      (EuclideanSpace.single δ 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h1
    simpa [PiLp.single_apply, eq_comm] using h1

/-- Every real matrix is a sum of products of two families with equal Gram matrices. -/
theorem exists_balanced [DecidableEq κ] (X : κ → κ → ℝ) :
    ∃ a b : κ → κ → ℝ, X = outer a b ∧ (∀ k l, a k ⬝ᵥ a l = b k ⬝ᵥ b l) ∧
      (∀ α, (∀ γ, X α γ = 0) → ∀ k, a k α = 0) ∧ (∀ γ, (∀ α, X α γ = 0) → ∀ k, b k γ = 0) := by
  set M : Matrix κ κ ℝ := Matrix.of X with hM
  obtain ⟨lam, v, horth, heig, hcomplete⟩ := exists_eigenbasis (M := M.transpose * M)
    (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
  set w : κ → κ → ℝ := fun k => M.mulVec (v k) with hw
  have hww : ∀ k l, w k ⬝ᵥ w l = if k = l then lam l else 0 := by
    intro k l
    have h1 : w k ⬝ᵥ w l = v k ⬝ᵥ (M.transpose * M).mulVec (v l) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (v k), Matrix.vecMul_transpose]
    rw [h1, heig, dotProduct_smul, horth, smul_eq_mul]
    split_ifs <;> simp
  have hlam0 : ∀ k, 0 ≤ lam k := by
    intro k
    have h1 := hww k k
    rw [ite_eq_left rfl] at h1
    rw [← h1]; exact dot_self_nonneg _
  set r : κ → ℝ := fun k => Real.sqrt (Real.sqrt (lam k)) with hr
  have hr4 : ∀ k, r k * r k * (r k * r k) = lam k := by
    intro k
    have h1 : r k * r k = Real.sqrt (lam k) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    rw [h1, Real.mul_self_sqrt (hlam0 k)]
  refine ⟨fun k => (r k)⁻¹ • w k, fun k => r k • v k, ?_, ?_, ?_, ?_⟩
  · ext α γ
    have h1 : ∀ k, ((r k)⁻¹ • w k) α * (r k • v k) γ = w k α * v k γ := by
      intro k
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases h0 : r k = 0
      · have h2 : lam k = 0 := by rw [← hr4 k, h0]; ring
        have h3 : w k = 0 := by
          have := hww k k
          rw [ite_eq_left rfl, h2] at this
          exact dotProduct_self_eq_zero.mp this
        rw [h3]; simp
      · field_simp
    unfold outer
    rw [sum_congr rfl fun k _ => h1 k]
    have h2 : ∀ k, w k α * v k γ = ∑ δ, X α δ * (v k δ * v k γ) := by
      intro k
      change (∑ δ, X α δ * v k δ) * v k γ = _
      rw [sum_mul]; exact sum_congr rfl fun δ _ => by ring
    rw [sum_congr rfl fun k _ => h2 k, sum_comm]
    simp only [← mul_sum, hcomplete]
    simp
  · intro k l
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hww, horth]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases h0 : r k = 0
      · simp [h0]
      · rw [← hr4 k]; field_simp
    · simp [hkl]
  · intro α h k
    have h1 : w k α = 0 := by
      change ∑ δ, X α δ * v k δ = 0
      exact sum_eq_zero fun δ _ => by rw [h δ, zero_mul]
    simp only [Pi.smul_apply, smul_eq_mul, h1, mul_zero]
  · intro γ h k
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := congrFun (heig k) γ
    rw [← Matrix.mulVec_mulVec] at h1
    have h2 : (M.transpose.mulVec (M.mulVec (v k))) γ = 0 := by
      change ∑ α, X α γ * _ = 0
      exact sum_eq_zero fun α _ => by rw [h α, zero_mul]
    rw [h2, Pi.smul_apply, smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · have h4 : r k = 0 := by simp only [hr, h3, Real.sqrt_zero]
      rw [h4, zero_mul]
    · rw [h3, mul_zero]

/-! ### The inequality -/

/-- Energy of a real matrix: hopping on both sides and an attraction. -/
def energy {σ : Type*} [Fintype σ] (K : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (U : σ → ℝ) (D : σ → κ → ℝ)
    (X : κ → κ → ℝ) : ℝ :=
  ∑ γ, (fun α => X α γ) ⬝ᵥ K (fun α => X α γ) + ∑ α, X α ⬝ᵥ K (X α)
    - ∑ x, U x * ∑ α, ∑ γ, D x α * D x γ * (X α γ * X α γ)

lemma left_outer (K : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (a b : κ → κ → ℝ) :
    ∑ γ, (fun α => outer a b α γ) ⬝ᵥ K (fun α => outer a b α γ)
      = ∑ k, ∑ l, (a k ⬝ᵥ K (a l)) * (b k ⬝ᵥ b l) := by
  have h1 : ∀ γ, (fun α => outer a b α γ) = ∑ k, b k γ • a k := by
    intro γ; ext α; rw [Finset.sum_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have h2 : ∀ γ, (fun α => outer a b α γ) ⬝ᵥ K (fun α => outer a b α γ)
      = ∑ k, ∑ l, (a k ⬝ᵥ K (a l)) * (b k γ * b l γ) := by
    intro γ
    rw [h1, map_sum, sum_dotProduct]
    refine sum_congr rfl fun k _ => ?_
    rw [dotProduct_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [sum_congr rfl fun γ _ => h2 γ, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => (mul_sum _ _ _).symm

lemma right_outer (K : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (a b : κ → κ → ℝ) :
    ∑ α, outer a b α ⬝ᵥ K (outer a b α) = ∑ k, ∑ l, (b k ⬝ᵥ K (b l)) * (a k ⬝ᵥ a l) := by
  rw [← left_outer K b a]
  refine sum_congr rfl fun α _ => ?_
  have h : outer a b α = fun γ => outer b a γ α := by
    ext γ; exact sum_congr rfl fun k _ => mul_comm _ _
  rw [h]

lemma diag_outer (D : κ → ℝ) (a b : κ → κ → ℝ) :
    ∑ α, ∑ γ, D α * D γ * (outer a b α γ * outer a b α γ)
      = ∑ k, ∑ l, (∑ α, D α * (a k α * a l α)) * ∑ γ, D γ * (b k γ * b l γ) := by
  have h1 : ∀ α γ, D α * D γ * (outer a b α γ * outer a b α γ)
      = ∑ k, ∑ l, (D α * (a k α * a l α)) * (D γ * (b k γ * b l γ)) := by
    intro α γ
    unfold outer
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp only [h1, sum_mul_sum]
  calc ∑ α, ∑ γ, ∑ k, ∑ l, (D α * (a k α * a l α)) * (D γ * (b k γ * b l γ))
      = ∑ α, ∑ k, ∑ γ, ∑ l, (D α * (a k α * a l α)) * (D γ * (b k γ * b l γ)) :=
        sum_congr rfl fun α _ => sum_comm
    _ = ∑ k, ∑ α, ∑ γ, ∑ l, (D α * (a k α * a l α)) * (D γ * (b k γ * b l γ)) := sum_comm
    _ = ∑ k, ∑ α, ∑ l, ∑ γ, (D α * (a k α * a l α)) * (D γ * (b k γ * b l γ)) :=
        sum_congr rfl fun k _ => sum_congr rfl fun α _ => sum_comm
    _ = ∑ k, ∑ l, ∑ α, ∑ γ, (D α * (a k α * a l α)) * (D γ * (b k γ * b l γ)) :=
        sum_congr rfl fun k _ => sum_comm

lemma norm_outer (a b : κ → κ → ℝ) :
    ∑ α, ∑ γ, outer a b α γ * outer a b α γ = ∑ k, ∑ l, (a k ⬝ᵥ a l) * (b k ⬝ᵥ b l) := by
  have := diag_outer (fun _ => (1 : ℝ)) a b
  simpa [dotProduct] using this

/-- **Lieb's inequality.** -/
theorem energy_le {σ : Type*} [Fintype σ] (K : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) {U : σ → ℝ}
    (hU : ∀ x, 0 ≤ U x) (D : σ → κ → ℝ) {a b : κ → κ → ℝ} (h : ∀ k l, a k ⬝ᵥ a l = b k ⬝ᵥ b l) :
    energy K U D (outer a a) + energy K U D (outer b b) ≤ 2 * energy K U D (outer a b) := by
  unfold energy
  simp only [left_outer, right_outer, diag_outer, ← h]
  have h1 : ∀ x, U x * (∑ k, ∑ l, (∑ α, D x α * (a k α * a l α)) * ∑ γ, D x γ * (b k γ * b l γ)) * 2
      ≤ U x * (∑ k, ∑ l, (∑ α, D x α * (a k α * a l α)) * ∑ γ, D x γ * (a k γ * a l γ))
        + U x * (∑ k, ∑ l, (∑ α, D x α * (b k α * b l α)) * ∑ γ, D x γ * (b k γ * b l γ)) := by
    intro x
    rw [← mul_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hU x)
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    nlinarith [sq_nonneg ((∑ α, D x α * (a k α * a l α)) - ∑ γ, D x γ * (b k γ * b l γ))]
  have h2 := sum_le_sum fun x (_ : x ∈ univ) => h1 x
  rw [← sum_mul, sum_add_distrib] at h2
  linarith

/-- For every matrix there are two matrices with nonnegative diagonal, of the same norm, supported
on its rows and on its columns, whose mean energy is not higher. -/
theorem exists_reflected {σ : Type*} [Fintype σ] (K : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) {U : σ → ℝ}
    (hU : ∀ x, 0 ≤ U x) (D : σ → κ → ℝ) (X : κ → κ → ℝ) :
    ∃ P Q : κ → κ → ℝ,
      (∑ α, ∑ γ, P α γ * P α γ = ∑ α, ∑ γ, X α γ * X α γ) ∧
      (∑ α, ∑ γ, Q α γ * Q α γ = ∑ α, ∑ γ, X α γ * X α γ) ∧
      energy K U D P + energy K U D Q ≤ 2 * energy K U D X ∧
      (∀ α, (∀ γ, X α γ = 0) → ∀ β, P α β = 0 ∧ P β α = 0) ∧
      (∀ γ, (∀ α, X α γ = 0) → ∀ β, Q γ β = 0 ∧ Q β γ = 0) ∧
      (∀ α, 0 ≤ P α α) ∧ ((∃ α γ, X α γ ≠ 0) → ∃ α, 0 < P α α) := by
  classical
  obtain ⟨a, b, rfl, hG, ha, hb⟩ := exists_balanced X
  refine ⟨outer a a, outer b b, ?_, ?_, energy_le K hU D hG, ?_, ?_, ?_, ?_⟩
  · rw [norm_outer, norm_outer]; simp only [hG]
  · rw [norm_outer, norm_outer]; simp only [hG]
  · intro α h β
    have h1 := ha α h
    exact ⟨sum_eq_zero fun k _ => by rw [h1 k, zero_mul],
      sum_eq_zero fun k _ => by rw [h1 k, mul_zero]⟩
  · intro γ h β
    have h1 := hb γ h
    exact ⟨sum_eq_zero fun k _ => by rw [h1 k, zero_mul],
      sum_eq_zero fun k _ => by rw [h1 k, mul_zero]⟩
  · exact fun α => sum_nonneg fun k _ => mul_self_nonneg _
  · rintro ⟨α, γ, h⟩
    refine ⟨α, lt_of_le_of_ne (sum_nonneg fun k _ => mul_self_nonneg _) fun h0 => h ?_⟩
    have h1 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (a k α)).mp h0.symm
    exact sum_eq_zero fun k _ => by rw [mul_self_eq_zero.mp (h1 k (mem_univ k)), zero_mul]

end FirstTriplet
