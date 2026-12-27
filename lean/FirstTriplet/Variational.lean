import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Symmetric operators on functions on a finite set

Everything is stated for plain functions `κ → ℝ` and the dot product.

* `eig_of_max`      : a vector that attains the maximum of the Rayleigh quotient is an eigenvector;
* `exists_top_on`   : a symmetric operator has a top eigenvector in every invariant subspace;
* `power_limit`     : normalised powers converge to the top eigenspace;
* `perron_frobenius`: positivity and uniqueness of the top eigenvector.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology

namespace FirstTriplet

variable {κ : Type*} [Fintype κ]

/-- Symmetry with respect to the dot product. -/
def Sym (T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) : Prop := ∀ x y, x ⬝ᵥ T y = T x ⬝ᵥ y

lemma dot_self_nonneg (x : κ → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dot_self_pos {x : κ → ℝ} (h : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rcases (dot_self_nonneg x).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (dotProduct_self_eq_zero.mp h1.symm) h

lemma sq_le_dot_self (x : κ → ℝ) (i : κ) : x i ^ 2 ≤ x ⬝ᵥ x := by
  have h1 : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun i => x i * x i) (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  rwa [pow_two]

lemma continuous_dot (x : κ → ℝ) : Continuous fun y : κ → ℝ => x ⬝ᵥ y := by
  unfold dotProduct; fun_prop

/-- A vector of an invariant subspace that attains the maximum of the Rayleigh quotient is an
eigenvector. -/
theorem eig_of_max (T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (hT : Sym T) (W : Submodule ℝ (κ → ℝ))
    (hW : ∀ x ∈ W, T x ∈ W) {μ : ℝ} (htop : ∀ y ∈ W, y ⬝ᵥ T y ≤ μ * (y ⬝ᵥ y))
    {x : κ → ℝ} (hx : x ∈ W) (hmax : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ T x) : T x = μ • x := by
  have hd : ∀ v ∈ W, v ⬝ᵥ (μ • x - T x) = 0 := by
    intro v hv
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * (v ⬝ᵥ (μ • x - T x)) + t ^ 2 * (μ * (v ⬝ᵥ v) - v ⬝ᵥ T v) := by
      intro t
      have h1 := htop (x + t • v) (W.add_mem hx (W.smul_mem _ hv))
      have h2 : x ⬝ᵥ T v = v ⬝ᵥ T x := by rw [hT x v, dotProduct_comm]
      have h3 : x ⬝ᵥ v = v ⬝ᵥ x := dotProduct_comm _ _
      simp only [map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h2, h3] at h1
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      nlinarith
    set a := v ⬝ᵥ (μ • x - T x) with ha
    set b := μ * (v ⬝ᵥ v) - v ⬝ᵥ T v with hb
    have hb0 : 0 ≤ b := by have := htop v hv; linarith
    by_contra hne0
    have := hq (-a / (b + 1))
    have hb1 : 0 < b + 1 := by linarith
    have ha2 : 0 < a ^ 2 := by positivity
    have e : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b
        = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by field_simp; ring
    rw [e] at this
    have h4 : 0 < a ^ 2 * (b + 2) / (b + 1) ^ 2 := by positivity
    rw [neg_div] at this
    linarith
  have hmem : μ • x - T x ∈ W := W.sub_mem (W.smul_mem _ hx) (hW x hx)
  have := dotProduct_self_eq_zero.mp (hd _ hmem)
  exact (sub_eq_zero.mp this).symm

/-- A symmetric operator has a top eigenvector in every nonzero invariant subspace. -/
theorem exists_top_on (T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (hT : Sym T) (W : Submodule ℝ (κ → ℝ))
    (hW : ∀ x ∈ W, T x ∈ W) (hne : ∃ x ∈ W, x ≠ 0) :
    ∃ x ∈ W, x ≠ 0 ∧ ∃ μ : ℝ, T x = μ • x ∧ ∀ y ∈ W, y ⬝ᵥ T y ≤ μ * (y ⬝ᵥ y) := by
  classical
  -- the unit sphere of `W` is compact
  set K : Set (κ → ℝ) := {x | x ∈ W ∧ x ⬝ᵥ x = 1} with hK
  have hcl : IsClosed K := by
    refine IsClosed.inter (Submodule.closed_of_finiteDimensional W) ?_
    exact isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  have hbd : K ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 := sq_le_dot_self x i
    rw [hx.2] at h1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hcomp : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset hcl hbd
  have hnorm : ∀ y ∈ W, y ≠ 0 → (Real.sqrt (y ⬝ᵥ y))⁻¹ • y ∈ K := by
    intro y hy hy0
    have hp := dot_self_pos hy0
    refine ⟨W.smul_mem _ hy, ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hnon : K.Nonempty := by
    obtain ⟨x, hx, hx0⟩ := hne
    exact ⟨_, hnorm x hx hx0⟩
  have hcont : ContinuousOn (fun x : κ → ℝ => x ⬝ᵥ T x) K := by
    have : Continuous T := T.continuous_of_finiteDimensional
    have h2 : Continuous fun x : κ → ℝ => x ⬝ᵥ T x := by unfold dotProduct; fun_prop
    exact h2.continuousOn
  obtain ⟨x, hxK, hmax⟩ := hcomp.exists_isMaxOn hnon hcont
  have hx0 : x ≠ 0 := by rintro rfl; simpa using hxK.2
  have htop : ∀ y ∈ W, y ⬝ᵥ T y ≤ (x ⬝ᵥ T x) * (y ⬝ᵥ y) := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    have hp := dot_self_pos hy0
    have h1 : ((Real.sqrt (y ⬝ᵥ y))⁻¹ • y) ⬝ᵥ T ((Real.sqrt (y ⬝ᵥ y))⁻¹ • y) ≤ x ⬝ᵥ T x :=
      hmax (hnorm y hy hy0)
    simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_le_iff₀ hp] at h1
    linarith
  exact ⟨x, hxK.1, hx0, x ⬝ᵥ T x, eig_of_max T hT W hW htop hxK.1 (by rw [hxK.2, mul_one]), htop⟩

/-- Normalised powers of a positive symmetric operator converge to the top eigenspace. -/
theorem power_limit (T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (hT : Sym T) (W : Submodule ℝ (κ → ℝ))
    (hW : ∀ x ∈ W, T x ∈ W) {μ : ℝ} (hμ : 0 < μ) (h0 : ∀ y ∈ W, 0 ≤ y ⬝ᵥ T y)
    (h1 : ∀ y ∈ W, y ⬝ᵥ T y ≤ μ * (y ⬝ᵥ y)) {x : κ → ℝ} (hx : x ∈ W) :
    ∃ y ∈ W, T y = μ • y ∧ Tendsto (fun k : ℕ => (μ ^ k)⁻¹ • (T ^ k) x) atTop (𝓝 y) ∧
      ∀ v ∈ W, T v = μ • v → v ⬝ᵥ y = v ⬝ᵥ x := by
  classical
  set S : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) := μ⁻¹ • T with hS
  have hSsym : Sym S := by
    intro x y
    simp only [hS, LinearMap.smul_apply, dotProduct_smul, smul_dotProduct, hT x y]
  have hSW : ∀ x ∈ W, S x ∈ W := fun x hx => W.smul_mem _ (hW x hx)
  have hS0 : ∀ y ∈ W, 0 ≤ y ⬝ᵥ S y := by
    intro y hy
    simp only [hS, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hμ.le) (h0 y hy)
  have hS1 : ∀ y ∈ W, y ⬝ᵥ S y ≤ y ⬝ᵥ y := by
    intro y hy
    simp only [hS, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
    rw [inv_mul_le_iff₀ hμ]; exact h1 y hy
  have hS2 : ∀ y ∈ W, S y ⬝ᵥ S y ≤ y ⬝ᵥ S y := by
    intro y hy
    have e1 := hS0 (y - S y) (W.sub_mem hy (hSW y hy))
    have e2 := hS1 (S y) (hSW y hy)
    have e3 : y ⬝ᵥ S (S y) = S y ⬝ᵥ S y := hSsym y (S y)
    simp only [map_sub, sub_dotProduct, dotProduct_sub, e3] at e1
    linarith
  set s : ℕ → (κ → ℝ) := fun k => (S ^ k) x with hs
  have hsucc : ∀ k, s (k + 1) = S (s k) := fun k => by
    simp only [hs, pow_succ', Module.End.mul_apply]
  have hsW : ∀ k, s k ∈ W := by
    intro k
    induction k with
    | zero => simpa [hs] using hx
    | succ k ih => rw [hsucc]; exact hSW _ ih
  set a : ℕ → ℝ := fun m => x ⬝ᵥ s m with ha
  have hab : ∀ k l, s k ⬝ᵥ s l = a (k + l) := by
    intro k
    induction k with
    | zero => intro l; simp [ha, hs]
    | succ k ih =>
      intro l
      rw [hsucc, ← hSsym, ← hsucc, ih]
      congr 1; ring
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun m => ?_
    obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
    · have := hS1 (s j) (hsW j)
      rw [← hsucc, hab, hab] at this
      convert this using 2 <;> ring
    · have := hS2 (s j) (hsW j)
      rw [← hsucc, hab, hab] at this
      convert this using 2 <;> ring
  have hnn : ∀ m, 0 ≤ a m := by
    intro m
    obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
    · have := dot_self_nonneg (s j)
      rw [hab] at this
      convert this using 2; ring
    · have := hS0 (s j) (hsW j)
      rw [← hsucc, hab] at this
      convert this using 2; ring
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨m, rfl⟩; exact hnn m⟩
  set L := ⨅ m, a m with hL
  have hlim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hLle : ∀ m, L ≤ a m := fun m => ciInf_le hbdd m
  have hcau : CauchySeq s := by
    refine cauchySeq_of_le_tendsto_0 (fun N => Real.sqrt (2 * (a (2 * N) - L))) ?_ ?_
    · intro n m N hn hm
      rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
      intro i
      rw [Real.dist_eq]
      refine Real.abs_le_sqrt ?_
      have e1 := sq_le_dot_self (s n - s m) i
      have e2 : (s n - s m) ⬝ᵥ (s n - s m) = a (2 * n) - 2 * a (n + m) + a (2 * m) := by
        simp only [sub_dotProduct, dotProduct_sub, hab]
        rw [show n + n = 2 * n by ring, show m + m = 2 * m by ring, show m + n = n + m by ring]
        ring
      have e3 : a (2 * n) ≤ a (2 * N) := hanti (by omega)
      have e4 : a (2 * m) ≤ a (2 * N) := hanti (by omega)
      have e5 := hLle (n + m)
      rw [e2] at e1
      simp only [Pi.sub_apply] at e1
      linarith
    · have h2 : Tendsto (fun N : ℕ => a (2 * N)) atTop (𝓝 L) :=
        hlim.comp (tendsto_id.const_mul_atTop' (by norm_num))
      have h3 : Tendsto (fun N : ℕ => Real.sqrt (2 * (a (2 * N) - L))) atTop
          (𝓝 (Real.sqrt (2 * (L - L)))) :=
        (Real.continuous_sqrt.tendsto _).comp ((h2.sub_const L).const_mul 2)
      simpa using h3
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have hWcl : IsClosed (W : Set (κ → ℝ)) := Submodule.closed_of_finiteDimensional W
  have hyW : y ∈ W := hWcl.mem_of_tendsto hy (Eventually.of_forall hsW)
  have hScont : Continuous S := S.continuous_of_finiteDimensional
  have hSy : S y = y := by
    have e1 : Tendsto (fun k => s (k + 1)) atTop (𝓝 y) := hy.comp (tendsto_add_atTop_nat 1)
    have e2 : Tendsto (fun k => s (k + 1)) atTop (𝓝 (S y)) := by
      simp only [hsucc]; exact (hScont.tendsto y).comp hy
    exact tendsto_nhds_unique e2 e1
  refine ⟨y, hyW, ?_, ?_, ?_⟩
  · have : μ • S y = T y := by simp [hS, smul_smul, hμ.ne']
    rw [← this, hSy]
  · convert hy using 2 with k
    simp only [hs, hS, smul_pow, LinearMap.smul_apply, inv_pow]
  · intro v _ hTv
    have hSv : S v = v := by simp [hS, hTv, smul_smul, hμ.ne']
    have hconst : ∀ k, v ⬝ᵥ s k = v ⬝ᵥ x := by
      intro k
      induction k with
      | zero => simp [hs]
      | succ k ih => rw [hsucc, hSsym, hSv, ih]
    have e1 : Tendsto (fun k => v ⬝ᵥ s k) atTop (𝓝 (v ⬝ᵥ y)) := ((continuous_dot v).tendsto y).comp hy
    simp only [hconst] at e1
    exact tendsto_nhds_unique e1 tendsto_const_nhds |>.symm ▸ rfl

/-- Functions that vanish outside `Λ`. -/
def supp (Λ : κ → Prop) : Submodule ℝ (κ → ℝ) where
  carrier := {x | ∀ s, ¬ Λ s → x s = 0}
  add_mem' := by intro a b ha hb s hs; simp [ha s hs, hb s hs]
  zero_mem' := by intro s _; rfl
  smul_mem' := by intro c x hx s hs; simp [hx s hs]

lemma mem_supp {Λ : κ → Prop} {x : κ → ℝ} : x ∈ supp Λ ↔ ∀ s, ¬ Λ s → x s = 0 := Iff.rfl

/-- **Perron–Frobenius** for a symmetric positivity preserving operator that is irreducible on
the functions supported in `Λ`. -/
theorem perron_frobenius (T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (hT : Sym T) (Λ : κ → Prop)
    (hΛ : ∀ x ∈ supp Λ, T x ∈ supp Λ) (hne : ∃ s, Λ s)
    (hpos : ∀ x : κ → ℝ, (∀ s, 0 ≤ x s) → ∀ s, 0 ≤ T x s)
    (hirr : ∀ x ∈ supp Λ, (∀ s, 0 ≤ x s) → ∀ μ : ℝ, T x = μ • x → ∀ s, Λ s → x s = 0 → x = 0) :
    ∃ G ∈ supp Λ, (∀ s, Λ s → 0 < G s) ∧ ∃ l : ℝ, T G = l • G ∧
      (∀ y ∈ supp Λ, y ⬝ᵥ T y ≤ l * (y ⬝ᵥ y)) ∧
      ∀ y ∈ supp Λ, T y = l • y → ∃ c : ℝ, y = c • G := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨x, hxW, hx0, l, hxl, htop⟩ := exists_top_on T hT (supp Λ) hΛ ⟨Pi.single s₀ 1, by
    intro s hs; rw [Pi.single_eq_of_ne]; rintro rfl; exact hs hs₀, by simp⟩
  -- the absolute value of a top eigenvector is a top eigenvector
  have habs : ∀ y ∈ supp Λ, T y = l • y → (fun s => |y s|) ∈ supp Λ ∧
      T (fun s => |y s|) = l • fun s => |y s| := by
    intro y hy hyl
    have hy' : (fun s => |y s|) ∈ supp Λ := by intro s hs; simp [hy s hs]
    refine ⟨hy', eig_of_max T hT (supp Λ) hΛ htop hy' ?_⟩
    have e1 : ∀ s, |T y s| ≤ T (fun s => |y s|) s := by
      intro s
      have p1 := hpos ((fun s => |y s|) - y) (fun s => by simp [le_abs_self]) s
      have p2 := hpos ((fun s => |y s|) + y) (fun s => by
        have := neg_abs_le (y s); simp only [Pi.add_apply]; linarith) s
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply] at p1 p2
      rw [abs_le]; constructor <;> linarith
    have e2 : l * ((fun s => |y s|) ⬝ᵥ fun s => |y s|) = y ⬝ᵥ T y := by
      rw [hyl, dotProduct_smul, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun s _ => abs_mul_abs_self _
    rw [e2]
    refine Finset.sum_le_sum fun s _ => ?_
    calc y s * T y s ≤ |y s * T y s| := le_abs_self _
      _ = |y s| * |T y s| := abs_mul _ _
      _ ≤ |y s| * T (fun s => |y s|) s := mul_le_mul_of_nonneg_left (e1 s) (abs_nonneg _)
  obtain ⟨hGW, hGl⟩ := habs x hxW hxl
  have hGpos : ∀ s, Λ s → 0 < |x s| := by
    intro s hs
    rcases (abs_nonneg (x s)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := hirr _ hGW (fun s => abs_nonneg _) l hGl s hs h.symm
      apply hx0; ext t
      exact abs_eq_zero.mp (congrFun this t)
  refine ⟨fun s => |x s|, hGW, hGpos, l, hGl, htop, ?_⟩
  intro y hy hyl
  refine ⟨y s₀ / |x s₀|, ?_⟩
  set c := y s₀ / |x s₀| with hc
  set d := y - c • (fun s => |x s|) with hd
  have hdW : d ∈ supp Λ := (supp Λ).sub_mem hy ((supp Λ).smul_mem _ hGW)
  have hdl : T d = l • d := by
    rw [hd, map_sub, map_smul, hyl, hGl, smul_sub, smul_comm]
  have hd0 : d s₀ = 0 := by
    simp only [hd, hc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (hGpos s₀ hs₀).ne', sub_self]
  obtain ⟨k1, k2⟩ := habs d hdW hdl
  have := hirr _ k1 (fun s => abs_nonneg _) l k2 s₀ hs₀ (by simp [hd0])
  have hdz : d = 0 := by
    ext t; exact abs_eq_zero.mp (congrFun this t)
  exact sub_eq_zero.mp hdz

end FirstTriplet
