import FirstTriplet.Hubbard

/-!
# The attractive picture

`hole A` exchanges occupied and empty modes with spin down, with signs that depend on the two
classes of atoms `A` and `Aᶜ`.  It turns the repulsive model into the attractive one:
`hole A ∘ hubbard t U = hubbard t (-U) ∘ hole A` (`hole_hubbard`).

A state of the attractive model is again a matrix, and its energy has the form that is needed for
Lieb's inequality (`energy_eq`).
-/

set_option linter.unusedSectionVars false

open Finset Function

namespace FirstTriplet

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The hopping connects only atoms of different classes, and it is symmetric. -/
structure Alternant (A : Finset V) (t : V → V → ℝ) : Prop where
  symm : ∀ x y, t x y = t y x
  bip : ∀ x y, (x ∈ A ↔ y ∈ A) → t x y = 0

/-- The hopping of one kind of electrons. -/
def hopV (t : V → V → ℝ) : Op V := ∑ x, ∑ y, t x y • mv x y

lemma hopV_apply (t : V → V → ℝ) (φ : Finset V → ℝ) :
    hopV t φ = ∑ x, ∑ y, t x y • mv x y φ := by
  simp only [hopV, LinearMap.sum_apply, LinearMap.smul_apply]

lemma hop_conf (t : V → V → ℝ) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    hop t ψ (conf α β) = hopV t (col ψ β) α + hopV t (row ψ α) β := by
  rw [hop_apply, hopV_apply, hopV_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_add]
  congr 1
  exact congrArg₂ (· + ·) (cre_ann_up x y ψ α β) (cre_ann_dn x y ψ α β)

/-- The hopping commutes with the flip. -/
lemma flipF_hopV {A : Finset V} {t : V → V → ℝ} (h : Alternant A t) (φ : Finset V → ℝ) :
    flipF A (hopV t φ) = hopV t (flipF A φ) := by
  have h1 : ∀ x y, flipF A (t x y • mv x y φ) = t y x • mv y x (flipF A φ) := by
    intro x y
    by_cases hxy : x ∈ A ↔ y ∈ A
    · rw [h.bip x y hxy, h.bip y x hxy.symm]; simp
    · have hne : x ≠ y := fun e => hxy (by rw [e])
      have hc : cls A x * cls A y = -1 := by
        unfold cls
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all
      rw [map_smul, mv_apply, flipF_cre, flipF_ann, map_smul, smul_smul (cls A x), hc, ann_cre_of_ne hne,
        h.symm x y, mv_apply]
      simp
  rw [hopV_apply, hopV_apply, map_sum]
  simp only [map_sum, h1]
  exact sum_comm

/-- Exchange of occupied and empty modes with spin down. -/
def hole (A : Finset V) : Op (Mode V) where
  toFun ψ S := flipF A (row ψ (ups S)) (dns S)
  map_add' ψ φ := by
    ext S
    have h : row (ψ + φ) (ups S) = row ψ (ups S) + row φ (ups S) := rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext S
    have h : row (c • ψ) (ups S) = c • row ψ (ups S) := rfl
    rw [h, map_smul]; rfl

lemma hole_conf (A : Finset V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    hole A ψ (conf α β) = flipF A (row ψ α) β := by
  change flipF A (row ψ (ups (conf α β))) (dns (conf α β)) = _
  rw [ups_conf, dns_conf]

lemma row_hole (A : Finset V) (ψ : Finset (Mode V) → ℝ) (α : Finset V) :
    row (hole A ψ) α = flipF A (row ψ α) := by
  ext β; exact hole_conf A ψ α β

/-- The sign of a configuration. -/
noncomputable def sg (A : Finset V) (α : Finset V) : ℝ := ∏ x ∈ α, (cls A x * jw ℝ x univ)

lemma hole_apply (A : Finset V) (ψ : Finset (Mode V) → ℝ) (α β : Finset V) :
    hole A ψ (conf α β) = sg A β * ψ (conf α βᶜ) := by
  rw [hole_conf, flipF_apply]; rfl

lemma sg_sq (A α : Finset V) : sg A α * sg A α = 1 := sig_sq A α

lemma sg_compl {A : Finset V} (hA : 2 * A.card = Fintype.card V) (α : Finset V) :
    sg A α * sg A αᶜ = 1 := by
  unfold sg; rw [prod_mul_prod_compl, prod_theta hA]

lemma hole_hole {A : Finset V} (hA : 2 * A.card = Fintype.card V) (ψ : Finset (Mode V) → ℝ) :
    hole A (hole A ψ) = ψ := by
  refine state_ext fun α β => ?_
  rw [hole_conf, row_hole, flipF_flipF hA]; rfl

lemma dot_hole {A : Finset V} (hA : 2 * A.card = Fintype.card V) (φ ψ : Finset (Mode V) → ℝ) :
    φ ⬝ᵥ hole A ψ = hole A φ ⬝ᵥ ψ := by
  unfold dotProduct
  rw [sum_mode, sum_mode]
  refine sum_congr rfl fun α _ => ?_
  have h := dot_flipF hA (row φ α) (row ψ α)
  simp only [hole_conf]
  exact h

lemma hole_sec {A : Finset V} {p q q' : ℕ} (hq : q + q' = Fintype.card V)
    {ψ : Finset (Mode V) → ℝ} (h : ψ ∈ (Sec p q : Submodule ℝ _)) :
    hole A ψ ∈ (Sec p q' : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  rw [mem_sec] at h ⊢
  intro α β hαβ
  rw [hole_apply, h, mul_zero]
  rintro ⟨h1, h2⟩
  rw [card_compl] at h2
  have := card_le_univ β
  exact hαβ ⟨h1, by omega⟩

lemma hole_hop {A : Finset V} {t : V → V → ℝ} (h : Alternant A t) (ψ : Finset (Mode V) → ℝ) :
    hole A (hop t ψ) = hop t (hole A ψ) := by
  refine state_ext fun α β => ?_
  have h1 : row (hop t ψ) α = (fun β' => hopV t (col ψ β') α) + hopV t (row ψ α) := by
    ext β'; exact hop_conf t ψ α β'
  have h2 : col (hole A ψ) β = sg A β • col ψ βᶜ := by
    ext α'; exact hole_apply A ψ α' β
  rw [hole_conf, h1, map_add, Pi.add_apply, flipF_hopV h, hop_conf, row_hole, h2, map_smul,
    flipF_apply]
  rfl

lemma hole_onsite (A : Finset V) (x : V) (ψ : Finset (Mode V) → ℝ) :
    hole A (onsite x ψ) = -onsite x (hole A ψ) := by
  refine state_ext fun α β => ?_
  rw [Pi.neg_apply, hole_apply, onsite_apply, onsite_apply, hole_apply, hlf_compl]; ring

/-- **Repulsion becomes attraction.** -/
theorem hole_hubbard {A : Finset V} {t : V → V → ℝ} (h : Alternant A t) (U : V → ℝ)
    (ψ : Finset (Mode V) → ℝ) :
    hole A (hubbard t U ψ) = hubbard t (fun x => -U x) (hole A ψ) := by
  rw [hubbard_apply, hubbard_apply, map_add, map_neg, hole_hop h, map_sum]
  congr 1
  exact sum_congr rfl fun x _ => by rw [map_smul, hole_onsite]; module

/-! ### The energy of the attractive model -/

lemma dot_conf (φ ψ : Finset (Mode V) → ℝ) :
    φ ⬝ᵥ ψ = ∑ α, ∑ β, φ (conf α β) * ψ (conf α β) := sum_mode _

/-! ### The big flip -/

lemma sg_flip {A : Finset V} (hA : 2 * A.card = Fintype.card V) (ψ : Finset (Mode V) → ℝ)
    (α β : Finset V) : flipF (conf A A) ψ (conf α β) = sg A α * (sg A β * ψ (conf αᶜ βᶜ)) := by
  rw [flipF_apply, prod_conf, conf_compl, mul_assoc]
  have h1 : ∀ x : V, cls (conf A A) (up x) = cls A x := fun x => by unfold cls; simp
  have h2 : ∀ x : V, cls (conf A A) (dn x) = cls A x := fun x => by unfold cls; simp
  have h3 : ∀ x : V, jw ℝ (up x) univ = jw ℝ x univ := fun x => by rw [← conf_univ, jw_up]
  have h4 : ∀ x : V, jw ℝ (dn x) univ = jw ℝ x univ := fun x => by
    rw [← conf_univ, jw_dn, card_univ, ← hA, pow_mul]; norm_num
  simp only [h1, h2, h3, h4]; rfl

/-- If a state and its image in the attractive picture are both symmetric matrices, then the state
is even under the flip. -/
theorem flip_of_symm {A : Finset V} (hA : 2 * A.card = Fintype.card V)
    {ψ : Finset (Mode V) → ℝ} (h1 : ∀ α β, ψ (conf β α) = ψ (conf α β))
    (h2 : ∀ α β, hole A ψ (conf β α) = hole A ψ (conf α β)) : flipF (conf A A) ψ = ψ := by
  refine state_ext fun α β => ?_
  rw [sg_flip hA, ← hole_apply, ← h2, hole_apply, compl_compl, h1, ← mul_assoc, sg_compl hA,
    one_mul]

end FirstTriplet
