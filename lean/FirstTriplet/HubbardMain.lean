import FirstTriplet.Relative
import FirstTriplet.Attract
import FirstTriplet.SingletSymm
import FirstTriplet.Unique

/-!
# The first excited state of an alternant molecule is a triplet

A molecule has a set `V` of atoms with one orbital each.  It is *alternant*: the atoms are divided
into two classes `A` and `Aᶜ`, and electrons hop only between different classes.  Electrons repel
each other when they are on the same atom.  Both classes have the same size and the number of
electrons equals the number of atoms.

* `hubbard_lowest_levels`: there is a singlet ground state, and the lowest energy of the states
  orthogonal to it is attained by a triplet.
* `hubbard_first_excited_triplet`: if the molecule is connected and the repulsion is positive on
  every atom, then the triplet lies strictly above the ground state.  The first excited level
  belongs to a triplet, and no second singlet lies below it.
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ### Symmetries -/

lemma nEl_mv {ι : Type*} [Fintype ι] [LinearOrder ι] (i j : ι) (ψ : Finset ι → ℝ) :
    ∑ k, num k (mv i j ψ) = mv i j (∑ k, num k ψ) := by
  rw [map_sum]
  simp only [num, mv_mv _ _ i j, sum_sub_distrib, sum_add_distrib]
  rw [sum_ite_eq', sum_ite_eq, ite_eq_left (mem_univ i), ite_eq_left (mem_univ j)]
  abel

lemma nEl_def (ψ : Finset (Mode V) → ℝ) : nEl ψ = ∑ k, num k ψ := by
  simp only [nEl, LinearMap.sum_apply]

lemma hubbard_nEl (t : V → V → ℝ) (U : V → ℝ) (ψ : Finset (Mode V) → ℝ) :
    hubbard t U (nEl ψ) = nEl (hubbard t U ψ) := by
  have h1 : hop t (nEl ψ) = nEl (hop t ψ) := by
    rw [hop_apply, hop_apply, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_smul, map_add, nEl_def, nEl_def, nEl_def, nEl_mv, nEl_mv]
  have h2 : ∀ x, onsite x (nEl ψ) = nEl (onsite x ψ) := by
    intro x
    refine state_ext fun α β => ?_
    rw [onsite_apply, nEl_apply, nEl_apply, onsite_apply]; ring
  rw [hubbard_apply, hubbard_apply, map_add, map_neg, map_sum, h1]
  congr 1
  exact sum_congr rfl fun x _ => by rw [map_smul, h2]

lemma hubbard_sZ {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x) (U : V → ℝ)
    (ψ : Finset (Mode V) → ℝ) : hubbard t U (sZ ψ) = sZ (hubbard t U ψ) := by
  have h1 := congrArg (hubbard t U) (sPlus_sMinus ψ)
  rw [map_add, map_smul, hubbard_sPlus, hubbard_sMinus ht, hubbard_sMinus ht, hubbard_sPlus,
    sPlus_sMinus] at h1
  have h2 := add_left_cancel h1
  exact (smul_right_injective _ (two_ne_zero (α := ℝ)) h2).symm

lemma sZ_sym : Sym (sZ : Op (Mode V)) := by
  intro φ ψ
  rw [dot_conf, dot_conf]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  rw [sZ_apply, sZ_apply]; ring

lemma nEl_sym : Sym (nEl : Op (Mode V)) := by
  intro φ ψ
  refine sum_congr rfl fun S _ => ?_
  rw [nEl_apply, nEl_apply]; ring

lemma hubbard_hole {A : Finset V} {t : V → V → ℝ} (h : Alternant A t) (U : V → ℝ)
    (ψ : Finset (Mode V) → ℝ) :
    hubbard t U (hole A ψ) = hole A (hubbard t (fun x => -U x) ψ) := by
  rw [hole_hubbard h]; simp only [neg_neg]

section Balanced

variable {A : Finset V} (hA : 2 * A.card = Fintype.card V)

include hA

lemma dot_hole_hole (φ ψ : Finset (Mode V) → ℝ) : hole A φ ⬝ᵥ hole A ψ = φ ⬝ᵥ ψ := by
  rw [dot_hole hA, hole_hole hA]

lemma card_cls_mode : 2 * (conf A A).card = Fintype.card (Mode V) := by
  rw [card_conf, card_mode]; omega

lemma flip_sec {p q p' q' : ℕ} (hp : p + p' = Fintype.card V) (hq : q + q' = Fintype.card V)
    {ψ : Finset (Mode V) → ℝ} (h : ψ ∈ (Sec p q : Submodule ℝ _)) :
    flipF (conf A A) ψ ∈ (Sec p' q' : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  rw [mem_sec] at h ⊢
  intro α β hαβ
  rw [sg_flip hA, h, mul_zero, mul_zero]
  rintro ⟨h1, h2⟩
  rw [card_compl] at h1 h2
  have := card_le_univ α
  have := card_le_univ β
  exact hαβ ⟨by omega, by omega⟩

lemma dot_flip_flip (φ ψ : Finset (Mode V) → ℝ) :
    flipF (conf A A) φ ⬝ᵥ flipF (conf A A) ψ = φ ⬝ᵥ ψ := by
  rw [dot_flipF (card_cls_mode hA), flipF_flipF (card_cls_mode hA)]

/-- The operator `S⁻` in the attractive picture. -/
lemma hole_lower_apply (y : Finset (Mode V) → ℝ) (α γ : Finset V) :
    hole A (sMinus (hole A y)) (conf α γ) = (-1) ^ α.card * ∑ x, if x ∉ α ∧ x ∉ γ then
      cls A x * (jw ℝ x γ * jw ℝ x α) * y (conf (insert x α) (insert x γ)) else 0 := by
  rw [hole_apply, sMinus_def, Finset.sum_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mv_dn_up]
  by_cases h : x ∉ α ∧ x ∉ γ
  · have h' : x ∉ α ∧ x ∈ γᶜ := ⟨h.1, mem_compl.mpr h.2⟩
    have e1 : (γᶜ.erase x)ᶜ = insert x γ := by ext z; simp
    have e2 : jw ℝ x γᶜ * jw ℝ x univ = jw ℝ x γ := by
      rw [← jw_symmDiff]; congr 1; ext z; simp [Finset.mem_symmDiff]
    have e3 : (cls A x * jw ℝ x univ) * sg A (γᶜ.erase x) = sg A γᶜ := by
      unfold sg; exact mul_prod_erase γᶜ (fun x => cls A x * jw ℝ x univ) h'.2
    have e4 := sg_compl hA γ
    have e5 : cls A x * cls A x = 1 := cls_sq A x
    have e6 := jw_sq (𝕜 := ℝ) x univ
    have e7 : sg A γ * sg A (γᶜ.erase x) = cls A x * jw ℝ x univ := by
      calc sg A γ * sg A (γᶜ.erase x)
          = (cls A x * cls A x) * (jw ℝ x univ * jw ℝ x univ)
            * (sg A γ * sg A (γᶜ.erase x)) := by rw [e5, e6]; ring
        _ = cls A x * jw ℝ x univ
            * (sg A γ * ((cls A x * jw ℝ x univ) * sg A (γᶜ.erase x))) := by ring
        _ = _ := by rw [e3, e4, mul_one]
    rw [ite_eq_left h, ite_eq_left h', hole_apply, e1]
    calc _ = (-1) ^ α.card * ((sg A γ * sg A (γᶜ.erase x)) * jw ℝ x γᶜ * jw ℝ x α
          * y (conf (insert x α) (insert x γ))) := by ring
      _ = (-1) ^ α.card * (cls A x * (jw ℝ x γᶜ * jw ℝ x univ) * jw ℝ x α
          * y (conf (insert x α) (insert x γ))) := by rw [e7]; ring
      _ = _ := by rw [e2]; ring
  · have h' : ¬ (x ∉ α ∧ x ∈ γᶜ) := fun h' => h ⟨h'.1, mem_compl.mp h'.2⟩
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

lemma hole_lower_symMat {n : ℕ} {y : Finset (Mode V) → ℝ}
    (hy : y ∈ (symMat : Submodule ℝ (Finset (Mode V) → ℝ)))
    (hn : hole A (sMinus (hole A y)) ∈ (Sec n n : Submodule ℝ (Finset (Mode V) → ℝ))) :
    hole A (sMinus (hole A y)) ∈ (symMat : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  intro α γ
  by_cases h : α.card = n ∧ γ.card = n
  · rw [hole_lower_apply hA, hole_lower_apply hA, h.1, h.2]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [hy (insert x α) (insert x γ), mul_comm (jw ℝ x α)]
    exact ite_congr (propext and_comm) (fun _ => rfl) (fun _ => rfl)
  · rw [mem_sec.mp hn α γ h, mem_sec.mp hn γ α fun h' => h ⟨h'.2, h'.1⟩]

end Balanced

/-! ### The theorem -/

/-- **The lowest levels of an alternant molecule.** -/
theorem hubbard_lowest_levels [Nonempty V] {A : Finset V} {t : V → V → ℝ} {U : V → ℝ}
    (hbal : 2 * A.card = Fintype.card V) (h : Alternant A t) (hU : ∀ x, 0 ≤ U x) :
    ∃ (G T : Finset (Mode V) → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧
      nEl G = (Fintype.card V : ℝ) • G ∧ hubbard t U G = E₀ • G ∧ sSq G = 0 ∧
      nEl T = (Fintype.card V : ℝ) • T ∧ hubbard t U T = E₁ • T ∧ sSq T = (2 : ℝ) • T ∧
      E₀ ≤ E₁ ∧
      ((SimpleGraph.fromRel fun x y => t x y ≠ 0).Connected → (∀ x, 0 < U x) → E₀ < E₁) ∧
      ∀ ψ, nEl ψ = (Fintype.card V : ℝ) • ψ → G ⬝ᵥ ψ = 0 →
        E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ hubbard t U ψ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, A.card = k + 1 := ⟨A.card - 1, by
    have := Fintype.card_pos (α := V); omega⟩
  have hN : Fintype.card V = 2 * (k + 1) := by omega
  have hAc : Aᶜ.card = k + 1 := by rw [card_compl]; omega
  have hNr : (Fintype.card V : ℝ) = 2 * ((k : ℝ) + 1) := by rw [hN]; push_cast; ring
  set H := hubbard t U with hH
  set H' := hubbard t fun x => -U x with hH'
  have hHs : Sym H := hubbard_sym h.symm U
  -- the lowest states with `n = k + 1` and with `n + 1 = k + 2` electrons of each kind
  have m0 : ∃ α : Finset V, α.card = k + 1 := ⟨A, hk⟩
  have m1 : ∃ α : Finset V, α.card = k + 2 := by
    obtain ⟨j, hj⟩ : Aᶜ.Nonempty := card_pos.mp (by omega)
    exact ⟨insert j A, by rw [card_insert_of_notMem (mem_compl.mp hj), hk]⟩
  obtain ⟨y₀, hy₀, hy₀0, E₀, hyE₀, hmin₀, hS₀, _⟩ := exists_lowest h hU hk.le hAc.le m0
  obtain ⟨y₁, hy₁, hy₁0, E₁, hyE₁, hmin₁, hS₁, hy₁s⟩ :=
    exists_lowest h hU (m := k + 2) (by omega) (by omega) m1
  rw [← hH'] at hyE₀ hmin₀ hyE₁ hmin₁
  set G := hole A y₀ with hGdef
  set T := hole A y₁ with hTdef
  have hG : G ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)) :=
    hole_sec (by omega) hy₀
  have hT : T ∈ (Sec (k + 1 + 1) k : Submodule ℝ (Finset (Mode V) → ℝ)) :=
    hole_sec (by omega) hy₁
  have hG0 : G ≠ 0 := by
    intro h0
    have := hole_hole hbal y₀
    rw [← hGdef, h0, map_zero] at this
    exact hy₀0 this.symm
  have hT0 : T ≠ 0 := by
    intro h0
    have := hole_hole hbal y₁
    rw [← hTdef, h0, map_zero] at this
    exact hy₁0 this.symm
  have hGE : H G = E₀ • G := by rw [hGdef, hH, hubbard_hole h, ← hH', hyE₀, map_smul]
  have hTE : H T = E₁ • T := by rw [hTdef, hH, hubbard_hole h, ← hH', hyE₁, map_smul]
  have hGS : sSq G = 0 := by
    rw [sSq_sec hG, hS₀, map_zero, zero_add, sub_self, zero_div, zero_mul, zero_smul]
  have hTS : sSq T = (2 : ℝ) • T := by
    rw [sSq_sec hT, hS₁, map_zero, zero_add]
    congr 1; push_cast; ring
  have hGN : nEl G = (Fintype.card V : ℝ) • G := by
    rw [nEl_sec hG, hNr]; congr 1; push_cast; ring
  have hTN : nEl T = (Fintype.card V : ℝ) • T := by
    rw [nEl_sec hT, hNr]; congr 1; push_cast; ring
  -- energies in the two pictures
  have hpic : ∀ ψ : Finset (Mode V) → ℝ, ψ ⬝ᵥ H ψ = hole A ψ ⬝ᵥ H' (hole A ψ) := by
    intro ψ; rw [hH', ← hole_hubbard h, dot_hole_hole hbal]
  have hmin0 : ∀ ψ ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)),
      E₀ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ := by
    intro ψ hψ
    rw [hpic, ← dot_hole_hole hbal ψ ψ]
    exact hmin₀ _ (hole_sec (by omega) hψ)
  have hmin1 : ∀ ψ ∈ (Sec (k + 1 + 1) k : Submodule ℝ (Finset (Mode V) → ℝ)),
      E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ := by
    intro ψ hψ
    rw [hpic, ← dot_hole_hole hbal ψ ψ]
    exact hmin₁ _ (hole_sec (by omega) hψ)
  have hflipH : ∀ ψ, flipF (conf A A) (H ψ) = H (flipF (conf A A) ψ) := flip_hubbard h hbal hU
  have hmin1' : ∀ ψ ∈ (Sec k k : Submodule ℝ (Finset (Mode V) → ℝ)),
      E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H' ψ := by
    intro ψ hψ
    have h1 : hole A ψ ∈ (Sec k (k + 1 + 1) : Submodule ℝ (Finset (Mode V) → ℝ)) :=
      hole_sec (by omega) hψ
    have h2 := hmin1 _ (flip_sec hbal (p' := k + 1 + 1) (q' := k) (by omega) (by omega) h1)
    rw [← hflipH, dot_flip_flip hbal, dot_flip_flip hbal, dot_hole_hole hbal, hpic,
      hole_hole hbal] at h2
    exact h2
  -- states with more spins up than down
  have ladder : ∀ d q : ℕ, k + 1 + 1 + d + q = Fintype.card V →
      ∀ x ∈ (Sec (k + 1 + 1 + d) q : Submodule ℝ (Finset (Mode V) → ℝ)), x ≠ 0 →
      ∀ E : ℝ, H x = E • x → E₁ ≤ E := by
    intro d
    induction d with
    | zero =>
      intro q hq x hx hx0 E hE
      obtain rfl : q = k := by omega
      have h1 := hmin1 x hx
      rw [hE, dotProduct_smul, smul_eq_mul] at h1
      exact le_of_mul_le_mul_right h1 (dot_self_pos hx0)
    | succ d ih =>
      intro q hq x hx hx0 E hE
      refine ih (q + 1) (by omega) (sMinus x) (sMinus_sec hx) ?_ E (by
        rw [hH, hubbard_sMinus h.symm, ← hH, hE, map_smul])
      intro h0
      have h1 := sPlus_sMinus x
      rw [h0, map_zero, sZ_sec hx] at h1
      have h2 := congrArg (fun y => y ⬝ᵥ x) h1
      simp only [zero_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h2
      rw [← sPlus_adj] at h2
      have h3 := dot_self_nonneg (sPlus x)
      have h4 := dot_self_pos hx0
      have h5 : (q : ℝ) ≤ k := by
        have : q ≤ k := by omega
        exact_mod_cast this
      have h6 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast at h2
      nlinarith
  -- the triplet has a component with as many spins up as down
  have hx : sMinus T ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)) :=
    sMinus_sec hT
  have hx0 : sMinus T ≠ 0 := by
    intro h0
    have h1 := sPlus_sMinus T
    rw [h0, map_zero, hS₁, map_zero, zero_add, sZ_sec hT, smul_smul] at h1
    refine hT0 ((smul_eq_zero.mp h1.symm).resolve_left ?_)
    push_cast; ring_nf; norm_num
  have hxE : H (sMinus T) = E₁ • sMinus T := by
    rw [hH, hubbard_sMinus h.symm, ← hH, hTE, map_smul]
  have hE : E₀ ≤ E₁ := by
    have h1 := hmin0 _ hx
    rw [hxE, dotProduct_smul, smul_eq_mul] at h1
    exact le_of_mul_le_mul_right h1 (dot_self_pos hx0)
  -- it is not a ground state if the molecule is connected
  have hlt : (SimpleGraph.fromRel fun x y => t x y ≠ 0).Connected → (∀ x, 0 < U x) → E₀ < E₁ := by
    intro hconn hUpos
    refine lt_of_le_of_ne hE fun he => hx0 ?_
    have h1 : hole A (sMinus T) ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)) :=
      hole_sec (by omega) hx
    have h2 := no_orthogonal_lowest (A := A) h.symm hconn hUpos (E := E₁) (by
        rw [← he]; exact hmin₀) h1 (by
        rw [← hole_hubbard h, ← hH, hxE, map_smul]) (hole_lower_symMat hbal hy₁s h1) (by
        rw [dot_hole hbal, dotProduct_comm, ← sPlus_adj, sPlus_hole_refW hk.le hAc.le,
          dotProduct_zero])
    rw [← hole_hole hbal (sMinus T), h2, map_zero]
  -- odd states
  have hodd : ∀ ψ ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)),
      flipF (conf A A) ψ = -ψ → E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ := by
    intro ψ hψ hψo
    by_cases hψ0 : ψ = 0
    · simp [hψ0]
    let W : Submodule ℝ (Finset (Mode V) → ℝ) :=
      { carrier := {x | x ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)) ∧
          flipF (conf A A) x = -x}
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          exact ⟨(Sec _ _).add_mem ha hb, by rw [map_add, ha', hb']; abel⟩
        zero_mem' := ⟨(Sec _ _).zero_mem, by rw [map_zero, neg_zero]⟩
        smul_mem' := by
          rintro c x ⟨hx, hx'⟩
          exact ⟨(Sec _ _).smul_mem c hx, by rw [map_smul, hx', smul_neg]⟩ }
    obtain ⟨b, ⟨hb, hbo⟩, hb0, μ, hbμ, htop⟩ := exists_top_on (-H) (by
        intro a b
        rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, hHs]) W (by
        rintro x ⟨hx, hx'⟩
        refine ⟨(Sec _ _).neg_mem (hubbard_sec hx), ?_⟩
        rw [LinearMap.neg_apply, map_neg, hflipH, hx', map_neg]) ⟨ψ, ⟨hψ, hψo⟩, hψ0⟩
    have hbE : H b = (-μ) • b := by rw [neg_smul, ← hbμ, LinearMap.neg_apply, neg_neg]
    have h1 := htop ψ ⟨hψ, hψo⟩
    rw [LinearMap.neg_apply, dotProduct_neg] at h1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg ψ))
      (by linarith : -μ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ)
    by_cases hr : sPlus b = 0
    swap
    · exact ladder 0 k (by omega) (sPlus b) (sPlus_sec hb) hr _ (by
        rw [hH, hubbard_sPlus, ← hH, hbE, map_smul])
    -- a singlet: use the attractive picture
    set X := hole A b with hX
    have hXs : X ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)) :=
      hole_sec (by omega) hb
    have hXE : H' X = (-μ) • X := by rw [hX, hH', ← hole_hubbard h, ← hH, hbE, map_smul]
    have hr' : sPlus X ≠ 0 := by
      intro h0
      have h2 := flip_of_symm hbal (singlet_symm hb hr) (singlet_symm hXs h0)
      rw [hbo] at h2
      apply hb0
      ext S
      have := congrFun h2 S
      rw [Pi.neg_apply] at this
      change b S = 0
      linarith
    obtain ⟨P, hP, Q, hQ, hPn, hQn, hPQ, _, _⟩ := reflect_state t hU (sPlus_sec hXs)
    rw [← hH'] at hPQ
    have h3 := hmin₁ P hP
    have h4 := hmin1' Q hQ
    have h5 : H' (sPlus X) = (-μ) • sPlus X := by
      rw [hH', hubbard_sPlus, ← hH', hXE, map_smul]
    rw [h5, dotProduct_smul, smul_eq_mul] at hPQ
    rw [hPn] at h3
    rw [hQn] at h4
    exact le_of_mul_le_mul_right (by linarith) (dot_self_pos hr')
  -- states with as many spins up as down
  obtain ⟨G', hG', hsecond⟩ := second_level_hubbard h hU hk hAc hodd
  have hmid : ∀ w ∈ (Sec (k + 1) (k + 1) : Submodule ℝ (Finset (Mode V) → ℝ)),
      G ⬝ᵥ w = 0 → E₁ * (w ⬝ᵥ w) ≤ w ⬝ᵥ H w := by
    intro w hw hGw
    rcases hE.eq_or_lt with h1 | h1
    · rw [← h1]; exact hmin0 w hw
    set a := G' ⬝ᵥ w with ha
    set c := G' ⬝ᵥ G with hc
    have hwG : w ⬝ᵥ G = 0 := by rw [dotProduct_comm]; exact hGw
    have hGHw : G ⬝ᵥ H w = 0 := by rw [hHs, hGE, smul_dotProduct, hGw, smul_zero]
    have h2 := hsecond (a • G - c • w)
      ((Sec _ _).sub_mem ((Sec _ _).smul_mem _ hG) ((Sec _ _).smul_mem _ hw)) (by
        rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, ← ha, ← hc, smul_eq_mul, smul_eq_mul]
        ring)
    simp only [map_sub, map_smul, ← hH, hGE, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hGw, hwG, hGHw] at h2
    have hGp := dot_self_pos hG0
    have hc0 : c ≠ 0 := by
      intro h0
      have h3 := hsecond G hG h0
      rw [← hH, hGE, dotProduct_smul, smul_eq_mul] at h3
      exact absurd (le_of_mul_le_mul_right h3 hGp) (not_le.mpr h1)
    have hc2 : 0 < c * c := mul_self_pos.mpr hc0
    have h4 : 0 ≤ a * a * ((E₁ - E₀) * (G ⬝ᵥ G)) :=
      mul_nonneg (mul_self_nonneg a) (mul_nonneg (by linarith) hGp.le)
    have h5 : 0 ≤ c * c * (w ⬝ᵥ H w - E₁ * (w ⬝ᵥ w)) := by nlinarith
    have h6 := nonneg_of_mul_nonneg_right h5 hc2
    linarith
  refine ⟨G, T, E₀, E₁, hG0, hT0, hGN, hGE, hGS, hTN, hTE, hTS, hE, hlt, ?_⟩
  -- the lowest state orthogonal to `G`
  intro ψ hψN hψG
  by_cases hψ0 : ψ = 0
  · simp [hψ0]
  let W : Submodule ℝ (Finset (Mode V) → ℝ) :=
    { carrier := {x | nEl x = (Fintype.card V : ℝ) • x ∧ G ⬝ᵥ x = 0}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨by rw [map_add, ha, hb, smul_add], by rw [dotProduct_add, ha', hb', add_zero]⟩
      zero_mem' := ⟨by rw [map_zero, smul_zero], dotProduct_zero _⟩
      smul_mem' := by
        rintro c x ⟨hx, hx'⟩
        exact ⟨by rw [map_smul, hx, smul_comm], by rw [dotProduct_smul, hx', smul_zero]⟩ }
  have hWH : ∀ x ∈ W, H x ∈ W := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by rw [hH, ← hubbard_nEl, hx, map_smul], by
      rw [hHs, hGE, smul_dotProduct, hx', smul_zero]⟩
  obtain ⟨x, hxW, hx0', μ, hxμ, htop⟩ := exists_top_on (-H) (by
      intro a b
      rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, hHs]) W
    (fun x hx => W.neg_mem (hWH x hx)) ⟨ψ, ⟨hψN, hψG⟩, hψ0⟩
  have hxE' : H x = (-μ) • x := by rw [neg_smul, ← hxμ, LinearMap.neg_apply, neg_neg]
  have h1 := htop ψ ⟨hψN, hψG⟩
  rw [LinearMap.neg_apply, dotProduct_neg] at h1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg ψ))
    (by linarith : -μ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ)
  -- choose it with a definite `Sᶻ`
  let W' : Submodule ℝ (Finset (Mode V) → ℝ) :=
    { carrier := {z | z ∈ W ∧ H z = (-μ) • z}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨W.add_mem ha hb, by rw [map_add, ha', hb', smul_add]⟩
      zero_mem' := ⟨W.zero_mem, by rw [map_zero, smul_zero]⟩
      smul_mem' := by
        rintro c z ⟨hz, hz'⟩
        exact ⟨W.smul_mem c hz, by rw [map_smul, hz', smul_comm]⟩ }
  have hZG : sZ G = 0 := by rw [sZ_sec hG, sub_self, zero_div, zero_smul]
  obtain ⟨z, ⟨⟨hzN, hzG⟩, hzE⟩, hz0, s, hzs, _⟩ := exists_top_on (sZ : Op (Mode V)) sZ_sym W' (by
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine state_ext fun α β => ?_
        have := congrFun hz1 (conf α β)
        rw [nEl_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [nEl_apply, Pi.smul_apply, smul_eq_mul, sZ_apply]
        linear_combination (((α.card : ℝ) - β.card) / 2) * this
      · rw [sZ_sym, hZG, zero_dotProduct]
      · rw [hH, hubbard_sZ h.symm, ← hH, hz3, map_smul]) ⟨x, ⟨hxW, hxE'⟩, hx0'⟩
  obtain ⟨S₀, hS₀'⟩ : ∃ S, z S ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz0 (funext hcon)
  -- the numbers of spins up and down
  have hnum : ∀ S, z S ≠ 0 → (ups S).card + (dns S).card = Fintype.card V ∧
      (((ups S).card : ℝ) - (dns S).card) / 2 = s := by
    intro S hS
    have e1 := congrFun hzN S
    have e2 := congrFun hzs S
    rw [nEl_apply, Pi.smul_apply, smul_eq_mul] at e1
    rw [← conf_ups_dns S, sZ_apply, Pi.smul_apply, smul_eq_mul, conf_ups_dns] at e2
    have e3 := mul_right_cancel₀ hS e1
    have e4 := mul_right_cancel₀ hS e2
    refine ⟨?_, e4⟩
    have e5 : S.card = Fintype.card V := by exact_mod_cast e3
    rw [← e5, ← card_conf, conf_ups_dns]
  obtain ⟨n1, n2⟩ := hnum S₀ hS₀'
  set p := (ups S₀).card with hp
  set q := (dns S₀).card with hq
  have hzs' : z ∈ (Sec p q : Submodule ℝ (Finset (Mode V) → ℝ)) := by
    rw [mem_supp]
    intro S hS
    by_contra hS'
    obtain ⟨e1, e2⟩ := hnum S hS'
    apply hS
    have e3 : ((ups S).card : ℝ) + (dns S).card = p + q := by
      rw [← n1] at e1; exact_mod_cast e1
    have e4 : ((ups S).card : ℝ) = p := by linarith
    have e5 : ((dns S).card : ℝ) = q := by linarith
    exact ⟨by exact_mod_cast e4, by exact_mod_cast e5⟩
  rcases lt_trichotomy p (k + 1) with hpk | hpk | hpk
  · -- fewer spins up than down: use the flip
    obtain ⟨d, hd⟩ : ∃ d, q = k + 1 + 1 + d := ⟨q - (k + 1 + 1), by omega⟩
    refine ladder d p (by omega) (flipF (conf A A) z) ?_ ?_ _ (by rw [← hflipH, hzE, map_smul])
    · rw [← hd]; exact flip_sec hbal (by omega) (by omega) hzs'
    · intro h0
      apply hz0
      rw [← flipF_flipF (card_cls_mode hbal) z, h0, map_zero]
  · have hq' : q = k + 1 := by omega
    rw [hpk, hq'] at hzs'
    have h2 := hmid z hzs' hzG
    rw [hzE, dotProduct_smul, smul_eq_mul] at h2
    exact le_of_mul_le_mul_right h2 (dot_self_pos hz0)
  · obtain ⟨d, hd⟩ : ∃ d, p = k + 1 + 1 + d := ⟨p - (k + 1 + 1), by omega⟩
    rw [hd] at hzs'
    exact ladder d q (by omega) z hzs' hz0 _ hzE

/-- **The first excited state of a connected alternant molecule is a triplet.**

`G` is a singlet ground state with energy `E₀`, `T` is a triplet with energy `E₁ > E₀`, and every
state with one electron per atom that is orthogonal to `G` has energy at least `E₁`. -/
theorem hubbard_first_excited_triplet [Nonempty V] {A : Finset V} {t : V → V → ℝ} {U : V → ℝ}
    (hbal : 2 * A.card = Fintype.card V) (h : Alternant A t)
    (hconn : (SimpleGraph.fromRel fun x y => t x y ≠ 0).Connected) (hU : ∀ x, 0 < U x) :
    ∃ (G T : Finset (Mode V) → ℝ) (E₀ E₁ : ℝ), G ≠ 0 ∧ T ≠ 0 ∧
      nEl G = (Fintype.card V : ℝ) • G ∧ hubbard t U G = E₀ • G ∧ sSq G = 0 ∧
      nEl T = (Fintype.card V : ℝ) • T ∧ hubbard t U T = E₁ • T ∧ sSq T = (2 : ℝ) • T ∧
      E₀ < E₁ ∧ ∀ ψ, nEl ψ = (Fintype.card V : ℝ) • ψ → G ⬝ᵥ ψ = 0 →
        E₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ hubbard t U ψ := by
  obtain ⟨G, T, E₀, E₁, h1, h2, h3, h4, h5, h6, h7, h8, _, h9, h10⟩ :=
    hubbard_lowest_levels hbal h fun x => (hU x).le
  exact ⟨G, T, E₀, E₁, h1, h2, h3, h4, h5, h6, h7, h8, h9 hconn hU, h10⟩

end FirstTriplet
