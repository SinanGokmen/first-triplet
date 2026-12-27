import FirstTriplet.Attract
import FirstTriplet.Connected

/-!
# Uniqueness of the lowest state of a connected molecule

Lieb's argument.  Consider a lowest state of the attractive model whose matrix is symmetric and
positive semidefinite.  If every atom has a strict attraction, the kernel of the matrix is
invariant under the hopping and under multiplication by the occupation numbers (`ker_mulH`,
`ker_hop`).  If the molecule is connected, the matrix is therefore zero or has no kernel
(`eq_zero_of_ker`).

It follows that no symmetric lowest state is orthogonal to the reference state
(`no_orthogonal_lowest`).
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The matrix of a state as an operator. -/
def act (P : Finset (Mode V) → ℝ) : Op V where
  toFun v α := row P α ⬝ᵥ v
  map_add' v w := by ext α; exact dotProduct_add _ _ _
  map_smul' c v := by ext α; exact dotProduct_smul _ _ _

lemma act_apply (P : Finset (Mode V) → ℝ) (v : Finset V → ℝ) (α : Finset V) :
    act P v α = ∑ γ, P (conf α γ) * v γ := rfl

/-- Multiplication by `± 1/2`, according to the occupation of the atom `x`. -/
noncomputable def mulH (x : V) : Op V where
  toFun v γ := hlf x γ * v γ
  map_add' _ _ := by ext; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma mulH_apply (x : V) (v : Finset V → ℝ) (γ : Finset V) : mulH x v γ = hlf x γ * v γ := rfl

lemma hopV_sym {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x) : Sym (hopV t) := by
  intro φ ψ
  rw [hopV_apply, hopV_apply, dotProduct_sum, sum_dotProduct]
  have h1 : ∀ x, φ ⬝ᵥ ∑ y, t x y • mv x y ψ = ∑ y, t x y * (φ ⬝ᵥ mv x y ψ) := by
    intro x; rw [dotProduct_sum]
    exact sum_congr rfl fun y _ => by rw [dotProduct_smul, smul_eq_mul]
  have h2 : ∀ x, (∑ y, t x y • mv x y φ) ⬝ᵥ ψ = ∑ y, t x y * (mv x y φ ⬝ᵥ ψ) := by
    intro x; rw [sum_dotProduct]
    exact sum_congr rfl fun y _ => by rw [smul_dotProduct, smul_eq_mul]
  simp only [h1, h2]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [ht x y, dot_mv]

lemma act_sym {P : Finset (Mode V) → ℝ} (hs : P ∈ (symMat : Submodule ℝ _)) : Sym (act P) := by
  intro v w
  unfold dotProduct
  simp only [act_apply, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun α _ => by rw [hs γ α]; ring

/-- The eigenvalue equation applied to a vector. -/
lemma act_eq {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x) {U : V → ℝ}
    {P : Finset (Mode V) → ℝ} {E : ℝ} (hP : hubbard t (fun x => -U x) P = E • P)
    (v : Finset V → ℝ) (α : Finset V) :
    hopV t (act P v) α + act P (hopV t v) α + ∑ x, U x * (hlf x α * act P (mulH x v) α)
      = -E * act P v α := by
  have h1 : hopV t (act P v) α = ∑ γ, hopV t (col P γ) α * v γ := by
    have : act P v = ∑ γ, v γ • col P γ := by
      ext α'; rw [act_apply, Finset.sum_apply]
      exact sum_congr rfl fun γ _ => mul_comm _ _
    rw [this, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun γ _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h2 : act P (hopV t v) α = ∑ γ, hopV t (row P α) γ * v γ := hopV_sym ht (row P α) v
  have h3 : ∑ x, U x * (hlf x α * act P (mulH x v) α)
      = ∑ γ, (∑ x, U x * (hlf x α * hlf x γ * P (conf α γ))) * v γ := by
    simp only [act_apply, mulH_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun γ _ => sum_congr rfl fun x _ => by ring
  rw [h1, h2, h3, act_apply, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  have h4 := congrFun hP (conf α γ)
  rw [hubbard_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, hop_conf, Pi.smul_apply,
    smul_eq_mul] at h4
  have h5 : ∑ x, (-U x • onsite x P) (conf α γ)
      = -∑ x, U x * (hlf x α * hlf x γ * P (conf α γ)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, onsite_apply, smul_eq_mul]; ring
  rw [h5] at h4
  linear_combination (-v γ) * h4

section Kernel

variable {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x) {U : V → ℝ} (hU : ∀ x, 0 < U x)
  {P : Finset (Mode V) → ℝ} {E : ℝ} (hP : hubbard t (fun x => -U x) P = E • P)
  (hs : P ∈ (symMat : Submodule ℝ _)) (hpos : ∀ v, 0 ≤ v ⬝ᵥ act P v)

include hs hpos in
lemma act_eq_zero {w : Finset V → ℝ} (h : w ⬝ᵥ act P w = 0) : act P w = 0 := by
  have h1 := eig_of_max (-act P) (by
    intro a b
    rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, act_sym hs])
    ⊤ (fun _ _ => Submodule.mem_top) (μ := 0) (fun y _ => by
      rw [LinearMap.neg_apply, dotProduct_neg, zero_mul]
      exact neg_nonpos.mpr (hpos y)) (x := w) Submodule.mem_top (by
      rw [LinearMap.neg_apply, dotProduct_neg, h, zero_mul, neg_zero])
  rw [zero_smul, LinearMap.neg_apply, neg_eq_zero] at h1
  exact h1

include ht hU hP hs hpos in
/-- The kernel is invariant under multiplication by the occupation numbers. -/
lemma ker_mulH {v : Finset V → ℝ} (hv : act P v = 0) (x : V) : act P (mulH x v) = 0 := by
  have h1 : ∑ x, U x * (mulH x v ⬝ᵥ act P (mulH x v)) = 0 := by
    have h2 : ∀ α, act P (hopV t v) α + ∑ x, U x * (hlf x α * act P (mulH x v) α) = 0 := by
      intro α
      have h3 := act_eq ht hP v α
      rw [hv, map_zero, Pi.zero_apply, mul_zero, zero_add] at h3
      exact h3
    have h4 : v ⬝ᵥ act P (hopV t v) = 0 := by rw [act_sym hs, hv, zero_dotProduct]
    have h5 : ∑ α, v α * (act P (hopV t v) α + ∑ x, U x * (hlf x α * act P (mulH x v) α)) = 0 :=
      sum_eq_zero fun α _ => by rw [h2 α, mul_zero]
    simp only [mul_add, sum_add_distrib] at h5
    rw [show ∑ α, v α * act P (hopV t v) α = 0 from h4, zero_add] at h5
    rw [← h5]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    unfold dotProduct
    rw [mul_sum]
    exact sum_congr rfl fun α _ => by rw [mulH_apply]; ring
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hU x).le (hpos _)).mp h1 x
    (mem_univ x)
  exact act_eq_zero hs hpos ((mul_eq_zero.mp h2).resolve_left (hU x).ne')

include ht hU hP hs hpos in
/-- The kernel is invariant under the hopping. -/
lemma ker_hop {v : Finset V → ℝ} (hv : act P v = 0) : act P (hopV t v) = 0 := by
  ext α
  have h3 := act_eq ht hP v α
  rw [hv, map_zero, Pi.zero_apply, mul_zero, zero_add,
    sum_eq_zero fun x _ => by
      rw [ker_mulH ht hU hP hs hpos hv x, Pi.zero_apply, mul_zero, mul_zero], add_zero] at h3
  exact h3

include ht hU hP hs hpos in
/-- With a vector the kernel contains all configurations that occur in it. -/
lemma ker_single {v : Finset V → ℝ} (hv : act P v = 0) {α₀ : Finset V} (h0 : v α₀ ≠ 0) :
    act P (Pi.single α₀ 1) = 0 := by
  classical
  have key : ∀ s : Finset V,
      act P (fun γ => if ∀ x ∈ s, (x ∈ γ ↔ x ∈ α₀) then v γ else 0) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hv
    | insert x s _ ih =>
      set w : Finset V → ℝ := fun γ => if ∀ x ∈ s, (x ∈ γ ↔ x ∈ α₀) then v γ else 0 with hw
      have h1 : (fun γ => if ∀ y ∈ insert x s, (y ∈ γ ↔ y ∈ α₀) then v γ else 0)
          = (1 / 2 : ℝ) • w + (2 * hlf x α₀) • mulH x w := by
        ext γ
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, mulH_apply, smul_eq_mul, smul_eq_mul]
        have e : (if ∀ y ∈ insert x s, (y ∈ γ ↔ y ∈ α₀) then v γ else 0)
            = if (x ∈ γ ↔ x ∈ α₀) then w γ else 0 := by
          by_cases h1 : (x ∈ γ ↔ x ∈ α₀)
          · rw [ite_eq_left h1]
            simp only [hw, forall_mem_insert, h1, true_and]
          · rw [ite_eq_right h1, ite_eq_right fun h => h1 (h x (mem_insert_self _ _))]
        rw [e]
        generalize w γ = c
        unfold hlf
        by_cases h1 : x ∈ γ <;> by_cases h2 : x ∈ α₀ <;> simp [h1, h2] <;> ring
      rw [h1, map_add, map_smul, map_smul, ih, ker_mulH ht hU hP hs hpos ih x, smul_zero,
        smul_zero, add_zero]
  have h1 : (fun γ => if ∀ x ∈ (univ : Finset V), (x ∈ γ ↔ x ∈ α₀) then v γ else 0)
      = v α₀ • (Pi.single α₀ 1 : Finset V → ℝ) := by
    ext γ
    rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : γ = α₀
    · subst h; simp
    · have : ¬ ∀ x ∈ (univ : Finset V), (x ∈ γ ↔ x ∈ α₀) := fun h' =>
        h (Finset.ext fun x => h' x (mem_univ x))
      rw [ite_eq_right this, ite_eq_right h, mul_zero]
  have h2 := key univ
  rw [h1, map_smul] at h2
  exact (smul_eq_zero.mp h2).resolve_left h0

include ht hU hP hs hpos in
/-- An electron can be moved along a bond. -/
lemma ker_move {α : Finset V} (h : act P (Pi.single α 1) = 0) {x y : V} (hx : x ∉ α) (hy : y ∈ α)
    (hxy : t x y ≠ 0) : act P (Pi.single (insert x (α.erase y)) 1) = 0 := by
  refine ker_single ht hU hP hs hpos (ker_hop ht hU hP hs hpos h) ?_
  have hne : x ≠ y := fun e => hx (e ▸ hy)
  set β := insert x (α.erase y) with hβ
  have hxβ : x ∈ β := mem_insert_self _ _
  have e1 : β.erase x = α.erase y := erase_insert (by simp [hx])
  have key : ∀ a b, mv a b (Pi.single α 1 : Finset V → ℝ) β ≠ 0 → a = x ∧ b = y := by
    intro a b hab
    rw [mv_apply, cre_apply] at hab
    by_cases ha : a ∈ β
    swap
    · rw [ite_eq_right ha] at hab; exact absurd rfl hab
    rw [ite_eq_left ha, ann_apply] at hab
    by_cases hb : b ∈ β.erase a
    · rw [ite_eq_left hb, mul_zero] at hab; exact absurd rfl hab
    rw [ite_eq_right hb, Pi.single_apply] at hab
    have h1 : insert b (β.erase a) = α := by
      by_contra hcon
      rw [ite_eq_right hcon, mul_zero, mul_zero] at hab; exact hab rfl
    have hax : a = x := by
      by_contra hcon
      apply hx
      rw [← h1]
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hcon e.symm, hxβ⟩)
    subst hax
    rw [e1] at h1
    refine ⟨rfl, ?_⟩
    have h2 : y ∈ insert b (α.erase y) := by rw [h1]; exact hy
    rcases mem_insert.mp h2 with h3 | h3
    · exact h3.symm
    · exact absurd h3 (notMem_erase y α)
  have hval : mv x y (Pi.single α 1 : Finset V → ℝ) β ≠ 0 := by
    rw [mv_apply, cre_apply, ite_eq_left hxβ, ann_apply, e1, ite_eq_right (notMem_erase y α),
      insert_erase hy, Pi.single_eq_same, mul_one]
    have h1 := jw_sq (𝕜 := ℝ) x β
    have h2 := jw_sq (𝕜 := ℝ) y (α.erase y)
    intro h0
    rcases mul_eq_zero.mp h0 with h3 | h3
    · rw [h3, mul_zero] at h1; exact zero_ne_one h1
    · rw [h3, mul_zero] at h2; exact zero_ne_one h2
  rw [hopV_apply, Finset.sum_apply, sum_eq_single x, Finset.sum_apply, sum_eq_single y,
    Pi.smul_apply, smul_eq_mul]
  · exact mul_ne_zero hxy hval
  · intro b _ hb
    have : mv x b (Pi.single α 1 : Finset V → ℝ) β = 0 := by
      by_contra hcon; exact hb (key x b hcon).2
    rw [Pi.smul_apply, this, smul_zero]
  · intro h'; exact absurd (mem_univ y) h'
  · intro a _ ha
    rw [Finset.sum_apply]
    refine sum_eq_zero fun b _ => ?_
    have : mv a b (Pi.single α 1 : Finset V → ℝ) β = 0 := by
      by_contra hcon; exact ha (key a b hcon).1
    rw [Pi.smul_apply, this, smul_zero]
  · intro h'; exact absurd (mem_univ x) h'

lemma map_swap_move {α : Finset V} {x y : V} (hx : x ∉ α) (hy : y ∈ α) :
    α.map (Equiv.swap x y).toEmbedding = insert x (α.erase y) := by
  have hne : x ≠ y := fun e => hx (e ▸ hy)
  ext z
  rw [mem_map_swap, mem_insert, mem_erase]
  by_cases h1 : z = x
  · subst h1; simp [hy]
  · by_cases h2 : z = y
    · subst h2; simp [hx, hne.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

lemma map_swap_same {α : Finset V} {x y : V} (h : x ∈ α ↔ y ∈ α) :
    α.map (Equiv.swap x y).toEmbedding = α := by
  ext z
  rw [mem_map_swap]
  by_cases h1 : z = x
  · subst h1; rw [Equiv.swap_apply_left]; exact h.symm
  · by_cases h2 : z = y
    · subst h2; rw [Equiv.swap_apply_right]; exact h
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

include ht hU hP hs hpos in
/-- **A positive semidefinite lowest state of a connected molecule is zero or has no kernel.** -/
theorem eq_zero_of_ker (hconn : (SimpleGraph.fromRel fun x y => t x y ≠ 0).Connected) {n : ℕ}
    (hPn : P ∈ (Sec n n : Submodule ℝ _)) {v : Finset V → ℝ} (hv : act P v = 0) {α₀ : Finset V}
    (hα₀ : α₀.card = n) (h0 : v α₀ ≠ 0) : P = 0 := by
  have h1 := ker_single ht hU hP hs hpos hv h0
  have h2 : ∀ γ : Finset V, γ.card = n → act P (Pi.single γ 1) = 0 := by
    intro γ hγ
    refine all_of_swaps hconn (P := fun γ => act P (Pi.single γ 1) = 0) ?_ h1
      (by rw [hα₀, hγ])
    intro i j hij hr γ hγ
    by_cases h : i ∈ γ ↔ j ∈ γ
    · rw [map_swap_same h]; exact hγ
    · by_cases hi : i ∈ γ
      · have hj : j ∉ γ := fun hj => h ⟨fun _ => hj, fun _ => hi⟩
        rw [Equiv.swap_comm, map_swap_move hj hi]
        exact ker_move ht hU hP hs hpos hγ hj hi (by rw [ht]; exact hr)
      · have hj : j ∈ γ := by by_contra hj; exact h ⟨fun h' => absurd h' hi, fun h' => absurd h' hj⟩
        rw [map_swap_move hi hj]
        exact ker_move ht hU hP hs hpos hγ hi hj hr
  refine state_ext fun α γ => ?_
  by_cases hγ : γ.card = n
  · have h3 := congrFun (h2 γ hγ) α
    rw [act_apply, sum_eq_single γ, Pi.single_eq_same, mul_one] at h3
    · exact h3
    · intro δ _ hδ; rw [Pi.single_eq_of_ne hδ, mul_zero]
    · intro h'; exact absurd (mem_univ γ) h'
  · exact mem_sec.mp hPn α γ fun h' => hγ h'.2

end Kernel

/-! ### No symmetric lowest state is orthogonal to the reference state -/

theorem no_orthogonal_lowest {A : Finset V} {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x)
    (hconn : (SimpleGraph.fromRel fun x y => t x y ≠ 0).Connected) {U : V → ℝ}
    (hU : ∀ x, 0 < U x) {n : ℕ} {E : ℝ}
    (hmin : ∀ ψ ∈ (Sec n n : Submodule ℝ (Finset (Mode V) → ℝ)),
      E * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ hubbard t (fun x => -U x) ψ)
    {X : Finset (Mode V) → ℝ} (hX : X ∈ (Sec n n : Submodule ℝ _))
    (hXE : hubbard t (fun x => -U x) X = E • X) (hXs : X ∈ (symMat : Submodule ℝ _))
    (href : refW A n ⬝ᵥ X = 0) : X = 0 := by
  classical
  by_contra hX0
  set H := hubbard t fun x => -U x with hH
  have hHs : Sym H := hubbard_sym ht _
  obtain ⟨lam, v, horth, heig, hcomplete⟩ := exists_eigenbasis
    (M := Matrix.of fun α γ => X (conf α γ)) (by ext α γ; exact hXs α γ)
  have hdec : ∀ α γ, X (conf α γ) = ∑ k, lam k * (v k α * v k γ) := by
    intro α γ
    have h1 : ∀ k, lam k * (v k α * v k γ) = ∑ δ, X (conf α δ) * (v k δ * v k γ) := by
      intro k
      have h2 := congrFun (heig k) α
      rw [Pi.smul_apply, smul_eq_mul] at h2
      rw [← mul_assoc, ← h2]
      change (∑ δ, X (conf α δ) * v k δ) * v k γ = _
      rw [sum_mul]; exact sum_congr rfl fun δ _ => by ring
    rw [sum_congr rfl fun k _ => h1 k, sum_comm]
    simp only [← mul_sum, hcomplete]
    simp
  have hsupp : ∀ k α, α.card ≠ n → lam k * v k α = 0 := by
    intro k α hα
    have h2 := congrFun (heig k) α
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    change ∑ δ, X (conf α δ) * v k δ = 0
    exact sum_eq_zero fun δ _ => by rw [mem_sec.mp hX α δ fun h' => hα h'.1, zero_mul]
  -- the absolute value of the matrix
  set s : (Finset V) → ℝ := fun k => if lam k < 0 then -1 else 1 with hs
  have hss : ∀ k, s k * s k = 1 := by intro k; simp only [hs]; split_ifs <;> norm_num
  have hsl : ∀ k, |lam k| * s k = lam k := by
    intro k; simp only [hs]
    split_ifs with h1
    · rw [abs_of_neg h1]; ring
    · rw [abs_of_nonneg (not_lt.mp h1), mul_one]
  set a : Finset V → Finset V → ℝ := fun k => Real.sqrt |lam k| • v k with ha
  set b : Finset V → Finset V → ℝ := fun k => s k • a k with hb
  have hsq : ∀ k, Real.sqrt |lam k| * Real.sqrt |lam k| = |lam k| :=
    fun k => Real.mul_self_sqrt (abs_nonneg _)
  have hG : ∀ k l, a k ⬝ᵥ a l = b k ⬝ᵥ b l := by
    intro k l
    simp only [ha, hb, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, mul_one]
      calc _ = (s k * s k) * (Real.sqrt |lam k| * Real.sqrt |lam k|) := by rw [hss, one_mul]
        _ = _ := by ring
    · rw [ite_eq_right hkl]; ring
  have hab : (fun α γ => X (conf α γ)) = outer a b := by
    ext α γ
    rw [hdec]
    refine sum_congr rfl fun k _ => ?_
    simp only [ha, hb, Pi.smul_apply, smul_eq_mul]
    calc lam k * (v k α * v k γ) = |lam k| * s k * (v k α * v k γ) := by rw [hsl]
      _ = (Real.sqrt |lam k| * Real.sqrt |lam k|) * s k * (v k α * v k γ) := by rw [hsq]
      _ = _ := by ring
  have hbb : outer b b = outer a a := by
    ext α γ
    refine sum_congr rfl fun k _ => ?_
    simp only [hb, Pi.smul_apply, smul_eq_mul]
    calc s k * a k α * (s k * a k γ) = (s k * s k) * (a k α * a k γ) := by ring
      _ = _ := by rw [hss, one_mul]
  set Q : Finset (Mode V) → ℝ := ofMat (outer a a) with hQ
  have hQdec : ∀ α γ, Q (conf α γ) = ∑ k, |lam k| * (v k α * v k γ) := by
    intro α γ
    rw [hQ, ofMat_conf]
    refine sum_congr rfl fun k _ => ?_
    simp only [ha, Pi.smul_apply, smul_eq_mul]
    calc _ = (Real.sqrt |lam k| * Real.sqrt |lam k|) * (v k α * v k γ) := by ring
      _ = _ := by rw [hsq]
  have hQn : Q ∈ (Sec n n : Submodule ℝ (Finset (Mode V) → ℝ)) := by
    rw [mem_sec]
    intro α γ hαγ
    rw [hQdec]
    refine sum_eq_zero fun k _ => ?_
    rw [← abs_eq_zero, abs_mul, abs_abs, abs_mul]
    by_cases hα : α.card = n
    · have h1 := hsupp k γ fun h' => hαγ ⟨hα, h'⟩
      have h2 : |lam k| * |v k γ| = 0 := by rw [← abs_mul, h1, abs_zero]
      calc _ = |lam k| * |v k γ| * |v k α| := by ring
        _ = 0 := by rw [h2, zero_mul]
    · have h2 : |lam k| * |v k α| = 0 := by rw [← abs_mul, hsupp k α hα, abs_zero]
      calc _ = |lam k| * |v k α| * |v k γ| := by ring
        _ = 0 := by rw [h2, zero_mul]
  have hQE : H Q = E • Q := by
    have h1 := energy_le (-hopV t) (fun x => (hU x).le) hlf hG
    rw [hbb, ← hab, ← energy_eq] at h1
    have h2 : Q ⬝ᵥ H Q = energy (-hopV t) U hlf (outer a a) := by
      rw [hH, energy_eq]; simp only [hQ, ofMat_conf]
    have h3 : Q ⬝ᵥ Q = X ⬝ᵥ X := by
      rw [dot_conf, dot_conf]
      have h4 := norm_outer a a
      have h5 := norm_outer a b
      rw [← hab] at h5
      simp only [hQ, ofMat_conf]
      rw [h4, h5]; simp only [hG]
    rw [← h2, ← hH, hXE, dotProduct_smul, smul_eq_mul] at h1
    have h4 := eig_of_max (-H) (by
      intro a b
      rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, hHs])
      (Sec n n) (fun x hx => (Sec n n).neg_mem (hubbard_sec hx)) (μ := -E) (fun y hy => by
        have := hmin y hy
        rw [LinearMap.neg_apply, dotProduct_neg]; linarith) hQn (by
        rw [LinearMap.neg_apply, dotProduct_neg, h3]; linarith)
    rw [LinearMap.neg_apply, neg_smul] at h4
    exact neg_injective h4
  -- an eigenvector of the matrix with a nonzero eigenvalue
  obtain ⟨j, hj⟩ : ∃ j, lam j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hX0 (state_ext fun α γ => ?_)
    rw [hdec, Pi.zero_apply]
    exact sum_eq_zero fun k _ => by rw [hcon k, zero_mul]
  obtain ⟨α₀, hα₀⟩ : ∃ α, v j α ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := horth j j
    rw [ite_eq_left rfl, show v j = 0 from funext hcon, zero_dotProduct] at h1
    exact zero_ne_one h1
  have hα₀n : α₀.card = n := by
    by_contra hcon
    exact (mul_ne_zero hj hα₀) (hsupp j α₀ hcon)
  -- a combination of the two lowest states with a kernel
  set R : Finset (Mode V) → ℝ := Q - s j • X with hR
  have hRdec : ∀ α γ, R (conf α γ) = ∑ k, (|lam k| - s j * lam k) * (v k α * v k γ) := by
    intro α γ
    rw [hR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hQdec, hdec, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hRact : ∀ u : Finset V → ℝ, act R u
      = ∑ k, ((|lam k| - s j * lam k) * (v k ⬝ᵥ u)) • v k := by
    intro u
    ext α
    rw [act_apply, Finset.sum_apply]
    simp only [hRdec, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    unfold dotProduct
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun γ _ => by ring
  have hc : ∀ k, 0 ≤ |lam k| - s j * lam k := by
    intro k
    have h1 : |s j| = 1 := by simp only [hs]; split_ifs <;> simp
    have h2 := le_abs_self (s j * lam k)
    rw [abs_mul, h1, one_mul] at h2
    linarith
  have hRpos : ∀ u, 0 ≤ u ⬝ᵥ act R u := by
    intro u
    rw [hRact, dotProduct_sum]
    refine sum_nonneg fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm u, mul_assoc]
    exact mul_nonneg (hc k) (mul_self_nonneg _)
  have hRs : R ∈ (symMat : Submodule ℝ (Finset (Mode V) → ℝ)) := by
    intro α β
    rw [hRdec, hRdec]
    exact sum_congr rfl fun k _ => by ring
  have hRE : H R = E • R := by rw [hR, map_sub, map_smul, hQE, hXE]; module
  have hRn : R ∈ (Sec n n : Submodule ℝ (Finset (Mode V) → ℝ)) :=
    (Sec n n).sub_mem hQn ((Sec n n).smul_mem _ hX)
  have hRker : act R (v j) = 0 := by
    rw [hRact]
    refine sum_eq_zero fun k _ => ?_
    rw [horth]
    by_cases hkj : k = j
    · subst hkj
      have h1 : |lam k| - s k * lam k = 0 := by
        have h2 := hsl k
        have h3 := hss k
        calc |lam k| - s k * lam k = |lam k| - s k * (|lam k| * s k) := by rw [h2]
          _ = |lam k| * (1 - s k * s k) := by ring
          _ = 0 := by rw [h3]; ring
      rw [h1, zero_mul, zero_smul]
    · rw [ite_eq_right hkj, mul_zero, zero_smul]
  have hR0 := eq_zero_of_ker ht hU hRE hRs hRpos hconn hRn hRker hα₀n hα₀
  -- but the overlap with the reference state is positive
  have h1 : refW A n ⬝ᵥ Q = 0 := by
    have h2 : Q = R + s j • X := by rw [hR]; abel
    rw [h2, hR0, zero_add, dotProduct_smul, href, smul_zero]
  have h2 : refW A n ⬝ᵥ Q = ∑ α, amp A n α * Q (conf α α) := by
    rw [dot_conf]
    refine sum_congr rfl fun α _ => ?_
    simp only [refW, ofMat_conf, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_univ α)]
  have hQd : ∀ α, 0 ≤ Q (conf α α) := fun α => by
    rw [hQdec]; exact sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
  have h3 : 0 < Q (conf α₀ α₀) := by
    rw [hQdec]
    exact sum_pos' (fun k _ => mul_nonneg (abs_nonneg _) (mul_self_nonneg _))
      ⟨j, mem_univ j, mul_pos (abs_pos.mpr hj) (mul_self_pos.mpr hα₀)⟩
  have h4 : 0 < refW A n ⬝ᵥ Q := by
    rw [h2]
    exact sum_pos' (fun α _ => mul_nonneg (amp_nonneg A n α) (hQd α))
      ⟨α₀, mem_univ α₀, mul_pos (amp_pos A hα₀n) h3⟩
  exact h4.ne' h1

end FirstTriplet
