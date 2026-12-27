import FirstTriplet.Hole
import FirstTriplet.Reflection
import FirstTriplet.Singlet

/-!
# The lowest states of the attractive model

* `energy_eq`     : the energy of the attractive model has the form of Lieb's inequality;
* `reflect_state` : a state with `p` spins up and `q` spins down has two reflections, with `(p, p)`
  and `(q, q)` electrons, whose mean energy is not higher;
* `exists_lowest` : among the lowest states with `(m, m)` electrons there is one that comes from a
  state of the repulsive model that is annihilated by `S⁺`.
-/

set_option linter.unusedSectionVars false

open Finset Function Filter Topology

open scoped symmDiff

namespace FirstTriplet

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The state with the matrix `X`. -/
def ofMat (X : Finset V → Finset V → ℝ) : Finset (Mode V) → ℝ := fun S => X (ups S) (dns S)

lemma ofMat_conf (X : Finset V → Finset V → ℝ) (α β : Finset V) :
    ofMat X (conf α β) = X α β := by unfold ofMat; rw [ups_conf, dns_conf]

/-! ### Energy -/

lemma dot_hop (t : V → V → ℝ) (ψ : Finset (Mode V) → ℝ) :
    ψ ⬝ᵥ hop t ψ = ∑ β, col ψ β ⬝ᵥ hopV t (col ψ β) + ∑ α, row ψ α ⬝ᵥ hopV t (row ψ α) := by
  rw [dot_conf]
  simp only [hop_conf, mul_add, sum_add_distrib]
  congr 1
  exact sum_comm

lemma dot_onsite (x : V) (ψ : Finset (Mode V) → ℝ) :
    ψ ⬝ᵥ onsite x ψ = ∑ α, ∑ β, hlf x α * hlf x β * (ψ (conf α β) * ψ (conf α β)) := by
  rw [dot_conf]
  exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by rw [onsite_apply]; ring

/-- The energy of the attractive model in terms of the matrix of the state. -/
theorem energy_eq (t : V → V → ℝ) (U : V → ℝ) (ψ : Finset (Mode V) → ℝ) :
    ψ ⬝ᵥ hubbard t (fun x => -U x) ψ = energy (-hopV t) U hlf (fun α β => ψ (conf α β)) := by
  rw [hubbard_apply, dotProduct_add, dotProduct_neg, dot_hop, dotProduct_sum]
  unfold energy
  have h1 : ∀ x, ψ ⬝ᵥ (-U x) • onsite x ψ
      = -(U x * ∑ α, ∑ β, hlf x α * hlf x β * (ψ (conf α β) * ψ (conf α β))) := by
    intro x; rw [dotProduct_smul, smul_eq_mul, dot_onsite, neg_mul]
  simp only [h1, LinearMap.neg_apply, dotProduct_neg, sum_neg_distrib]
  unfold col row
  ring

/-! ### Conservation of the numbers of electrons -/

lemma mv_num (x y : V) {p : ℕ} {φ : Finset V → ℝ} (h : ∀ α : Finset V, α.card ≠ p → φ α = 0)
    (α : Finset V) (hα : α.card ≠ p) : mv x y φ α = 0 := by
  rw [mv_apply, cre_apply]
  by_cases hx : x ∈ α
  · rw [ite_eq_left hx, ann_apply]
    by_cases hy : y ∈ α.erase x
    · rw [ite_eq_left hy, mul_zero]
    · rw [ite_eq_right hy, h, mul_zero, mul_zero]
      rw [card_insert_of_notMem hy, card_erase_of_mem hx]
      have := card_pos.mpr ⟨x, hx⟩
      omega
  · rw [ite_eq_right hx]

lemma hopV_num (t : V → V → ℝ) {p : ℕ} {φ : Finset V → ℝ}
    (h : ∀ α : Finset V, α.card ≠ p → φ α = 0) (α : Finset V) (hα : α.card ≠ p) :
    hopV t φ α = 0 := by
  rw [hopV_apply, Finset.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [Finset.sum_apply]
  refine sum_eq_zero fun y _ => ?_
  rw [Pi.smul_apply, mv_num x y h α hα, smul_zero]

lemma hubbard_sec {t : V → V → ℝ} {U : V → ℝ} {p q : ℕ} {ψ : Finset (Mode V) → ℝ}
    (h : ψ ∈ (Sec p q : Submodule ℝ _)) :
    hubbard t U ψ ∈ (Sec p q : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  rw [mem_sec] at h ⊢
  intro α β hαβ
  rw [hubbard_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, hop_conf]
  have h1 : ∑ x, (U x • onsite x ψ) (conf α β) = 0 :=
    sum_eq_zero fun x _ => by rw [Pi.smul_apply, onsite_apply, h α β hαβ, mul_zero, smul_zero]
  have h2 : hopV t (col ψ β) α = 0 := by
    by_cases hβ : β.card = q
    · exact hopV_num t (p := p) (fun α' hα' => h α' β fun h' => hα' h'.1) α
        fun h' => hαβ ⟨h', hβ⟩
    · have : col ψ β = 0 := by ext α'; exact h α' β fun h' => hβ h'.2
      rw [this, map_zero]; rfl
  have h3 : hopV t (row ψ α) β = 0 := by
    by_cases hα : α.card = p
    · exact hopV_num t (p := q) (fun β' hβ' => h α β' fun h' => hβ' h'.2) β
        fun h' => hαβ ⟨hα, h'⟩
    · have : row ψ α = 0 := by ext β'; exact h α β' fun h' => hα h'.1
      rw [this, map_zero]; rfl
  rw [h1, h2, h3]; ring

/-! ### Symmetric matrices -/

/-- The states whose matrix is symmetric. -/
def symMat : Submodule ℝ (Finset (Mode V) → ℝ) where
  carrier := {ψ | ∀ α β, ψ (conf β α) = ψ (conf α β)}
  add_mem' := by
    intro a b ha hb α β
    rw [Pi.add_apply, Pi.add_apply, ha α β, hb α β]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c a ha α β
    rw [Pi.smul_apply, Pi.smul_apply, ha α β]

lemma hubbard_symMat {t : V → V → ℝ} {U : V → ℝ} {ψ : Finset (Mode V) → ℝ}
    (h : ψ ∈ (symMat : Submodule ℝ (Finset (Mode V) → ℝ))) :
    hubbard t U ψ ∈ (symMat : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  intro α β
  have h1 : ∀ γ, col ψ γ = row ψ γ := fun γ => funext fun δ => h γ δ
  rw [hubbard_apply, Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, hop_conf, hop_conf,
    Finset.sum_apply, Finset.sum_apply, h1, h1, add_comm (hopV t (row ψ α) β)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, onsite_apply, onsite_apply, h α β, mul_comm (hlf x β)]

/-! ### Reflections of a state -/

theorem reflect_state (t : V → V → ℝ) {U : V → ℝ} (hU : ∀ x, 0 ≤ U x) {p q : ℕ}
    {ψ : Finset (Mode V) → ℝ} (hψ : ψ ∈ (Sec p q : Submodule ℝ _)) :
    ∃ P ∈ (Sec p p : Submodule ℝ (Finset (Mode V) → ℝ)),
      ∃ Q ∈ (Sec q q : Submodule ℝ (Finset (Mode V) → ℝ)),
      P ⬝ᵥ P = ψ ⬝ᵥ ψ ∧ Q ⬝ᵥ Q = ψ ⬝ᵥ ψ ∧
      P ⬝ᵥ hubbard t (fun x => -U x) P + Q ⬝ᵥ hubbard t (fun x => -U x) Q
        ≤ 2 * (ψ ⬝ᵥ hubbard t (fun x => -U x) ψ) ∧
      (∀ α, 0 ≤ P (conf α α)) ∧ (ψ ≠ 0 → ∃ α, 0 < P (conf α α)) := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_reflected (-hopV t) hU hlf (fun α β => ψ (conf α β))
  rw [mem_sec] at hψ
  refine ⟨ofMat P, ?_, ofMat Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_sec]
    intro α β h
    rw [ofMat_conf]
    by_cases hα : α.card = p
    · exact (h4 β (fun γ => hψ β γ fun h' => h ⟨hα, h'.1⟩) α).2
    · exact (h4 α (fun γ => hψ α γ fun h' => hα h'.1) β).1
  · rw [mem_sec]
    intro α β h
    rw [ofMat_conf]
    by_cases hα : α.card = q
    · exact (h5 β (fun γ => hψ γ β fun h' => h ⟨hα, h'.2⟩) α).2
    · exact (h5 α (fun γ => hψ γ α fun h' => hα h'.2) β).1
  · rw [dot_conf, dot_conf]; simp only [ofMat_conf]; exact h1
  · rw [dot_conf, dot_conf]; simp only [ofMat_conf]; exact h2
  · rw [energy_eq, energy_eq, energy_eq]; simp only [ofMat_conf]; exact h3
  · intro α; rw [ofMat_conf]; exact h6 α
  · intro h0
    obtain ⟨α, hα⟩ := h7 (by
      by_contra hcon
      push Not at hcon
      exact h0 (state_ext hcon))
    exact ⟨α, by rwa [ofMat_conf]⟩

/-! ### The reference state -/

lemma prod_cls (A α : Finset V) : ∏ x ∈ α, cls A x = (-1) ^ (α \ A).card := by
  unfold cls
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 2
  ext x; simp

/-- The amplitudes `a! b!` of the reference state. -/
noncomputable def amp (A : Finset V) (m : ℕ) (α : Finset V) : ℝ :=
  (∏ x ∈ α, cls A x) * refState A m α

lemma amp_eq (A : Finset V) (m : ℕ) (α : Finset V) : amp A m α =
    if α.card = m then ((α ∩ A).card.factorial : ℝ) * ((α \ A).card.factorial : ℝ) else 0 := by
  unfold amp refState
  rw [prod_cls]
  split_ifs
  · have : ((-1 : ℝ) ^ (α \ A).card) * (-1) ^ (α \ A).card = 1 := by rw [← mul_pow]; norm_num
    calc _ = (((-1 : ℝ) ^ (α \ A).card) * (-1) ^ (α \ A).card)
          * (((α ∩ A).card.factorial : ℝ) * ((α \ A).card.factorial : ℝ)) := by ring
      _ = _ := by rw [this, one_mul]
  · rw [mul_zero]

lemma amp_nonneg (A : Finset V) (m : ℕ) (α : Finset V) : 0 ≤ amp A m α := by
  rw [amp_eq]; split_ifs <;> positivity

lemma amp_pos (A : Finset V) {m : ℕ} {α : Finset V} (h : α.card = m) : 0 < amp A m α := by
  rw [amp_eq, ite_eq_left h]
  have h1 : (0 : ℝ) < ((α ∩ A).card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < ((α \ A).card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  exact mul_pos h1 h2

/-- The reference state of the attractive model: a diagonal matrix. -/
noncomputable def refW (A : Finset V) (m : ℕ) : Finset (Mode V) → ℝ :=
  ofMat fun α β => if α = β then amp A m α else 0

lemma refW_sec (A : Finset V) (m : ℕ) :
    refW A m ∈ (Sec m m : Submodule ℝ (Finset (Mode V) → ℝ)) := by
  rw [mem_sec]
  intro α β h
  rw [refW, ofMat_conf]
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left rfl, amp_eq, ite_eq_right fun h' => h ⟨h', h'⟩]
  · rw [ite_eq_right hαβ]

/-- The corresponding state of the repulsive model is annihilated by `S⁺`. -/
lemma sPlus_hole_refW {A : Finset V} {m : ℕ} (h1 : A.card ≤ m) (h2 : Aᶜ.card ≤ m) :
    sPlus (hole A (refW A m)) = 0 := by
  refine state_ext fun α β => ?_
  rw [sPlus_def, Finset.sum_apply, Pi.zero_apply]
  by_cases hβ : β = αᶜ
  · subst hβ
    have key : ∀ x ∈ α, mv (up x) (dn x) (hole A (refW A m)) (conf α αᶜ)
        = ((-1) ^ (α.card - 1) * sg A αᶜ * ∏ y ∈ α, cls A y) * refState A m (α.erase x) := by
      intro x hx
      have hx' : x ∉ αᶜ := by simp [hx]
      have e1 : (insert x αᶜ)ᶜ = α.erase x := by ext y; simp [mem_erase]
      have e2 : jw ℝ x α * jw ℝ x αᶜ = jw ℝ x univ := by
        rw [← jw_symmDiff]; congr 1; ext y; simp
      have e3 : sg A (insert x αᶜ) = (cls A x * jw ℝ x univ) * sg A αᶜ := by
        unfold sg; exact prod_insert hx'
      rw [mv_up_dn, ite_eq_left ⟨hx, hx'⟩, hole_apply, e1, refW, ofMat_conf, ite_eq_left rfl, e3,
        card_erase_of_mem hx, amp, ← mul_prod_erase α (cls A) hx]
      calc _ = (jw ℝ x α * jw ℝ x αᶜ) * jw ℝ x univ * ((-1) ^ (α.card - 1) * sg A αᶜ
            * (cls A x * ∏ y ∈ α.erase x, cls A y) * refState A m (α.erase x)) := by ring
        _ = _ := by rw [e2, jw_sq, one_mul]
    rw [← sum_subset (subset_univ α) fun x _ hx => by
      rw [mv_up_dn, ite_eq_right fun h => hx h.1], sum_congr rfl key, ← mul_sum, ← raise_apply,
      raise_refState h1 h2, Pi.zero_apply, mul_zero]
  · refine sum_eq_zero fun x _ => ?_
    rw [mv_up_dn]
    by_cases h : x ∈ α ∧ x ∉ β
    · rw [ite_eq_left h, hole_apply, refW, ofMat_conf, ite_eq_right, mul_zero, mul_zero, mul_zero,
        mul_zero]
      intro h3
      apply hβ
      ext y
      have h4 := Finset.ext_iff.mp h3 y
      simp only [mem_erase, mem_compl, mem_insert] at h4 ⊢
      by_cases hy : y = x
      · subst hy; simp [h.1, h.2]
      · simp only [hy, ne_eq, not_false_eq_true, true_and, false_or] at h4
        rw [h4, not_not]
    · rw [ite_eq_right h]

/-! ### The lowest states -/

/-- Among the lowest states of the attractive model with `(m, m)` electrons there is one that is
annihilated by `S⁺` in the repulsive picture. -/
theorem exists_lowest {A : Finset V} {t : V → V → ℝ} {U : V → ℝ} (h : Alternant A t)
    (hU : ∀ x, 0 ≤ U x) {m : ℕ} (h1 : A.card ≤ m) (h2 : Aᶜ.card ≤ m)
    (hm : ∃ α : Finset V, α.card = m) :
    ∃ y ∈ (Sec m m : Submodule ℝ (Finset (Mode V) → ℝ)), y ≠ 0 ∧ ∃ E : ℝ,
      hubbard t (fun x => -U x) y = E • y ∧
      (∀ ψ ∈ (Sec m m : Submodule ℝ (Finset (Mode V) → ℝ)),
        E * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ hubbard t (fun x => -U x) ψ) ∧ sPlus (hole A y) = 0 ∧
      ∀ α β, y (conf β α) = y (conf α β) := by
  classical
  set H := hubbard t fun x => -U x with hH
  have hHs : Sym H := hubbard_sym h.symm _
  have hHW : ∀ x ∈ (Sec m m : Submodule ℝ (Finset (Mode V) → ℝ)), H x ∈ (Sec m m : Submodule ℝ _) :=
    fun x hx => hubbard_sec hx
  obtain ⟨α₀, hα₀⟩ := hm
  have hr0 : refW A m ≠ 0 := by
    intro h0
    have h3 := congrFun h0 (conf α₀ α₀)
    rw [refW, ofMat_conf, ite_eq_left rfl] at h3
    exact (amp_pos A hα₀).ne' h3
  have hne : ∃ x ∈ (Sec m m : Submodule ℝ (Finset (Mode V) → ℝ)), x ≠ 0 :=
    ⟨_, refW_sec A m, hr0⟩
  obtain ⟨x, hx, hx0, μ, hxμ, htop⟩ := exists_top_on (-H) (by
    intro a b; rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, hHs])
    (Sec m m) (fun x hx => (Sec m m).neg_mem (hHW x hx)) hne
  obtain ⟨_, _, _, c₀, _, hc₀⟩ := exists_top_on H hHs (Sec m m) hHW hne
  have hmin : ∀ ψ ∈ (Sec m m : Submodule ℝ (Finset (Mode V) → ℝ)),
      -μ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ H ψ := by
    intro ψ hψ
    have h3 := htop ψ hψ
    rw [LinearMap.neg_apply, dotProduct_neg] at h3
    linarith
  -- a lowest state with nonnegative diagonal
  obtain ⟨P, hP, Q, hQ, hPn, hQn, hPQ, hPd, hPp⟩ := reflect_state t hU hx
  have hxE : x ⬝ᵥ H x = -μ * (x ⬝ᵥ x) := by
    have h3 : H x = (-μ) • x := by
      rw [neg_smul, ← hxμ, LinearMap.neg_apply, neg_neg]
    rw [h3, dotProduct_smul, smul_eq_mul]
  have hPE : (-H) P = μ • P := by
    refine eig_of_max (-H) (by
      intro a b
      rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, hHs])
      (Sec m m) (fun x hx => (Sec m m).neg_mem (hHW x hx)) htop hP ?_
    rw [LinearMap.neg_apply, dotProduct_neg]
    have h3 := hmin Q hQ
    rw [← hH] at hPQ
    rw [hxE] at hPQ
    rw [hQn] at h3
    rw [hPn]; linarith
  -- power iteration from the reference state
  set c : ℝ := |c₀| + |μ| + 1 with hc
  have hcμ : 0 < c + μ := by
    have := neg_abs_le μ; have := abs_nonneg c₀; linarith
  set T : Op (Mode V) := c • LinearMap.id - H with hT
  have hTa : ∀ z, T z = c • z - H z := fun z => rfl
  obtain ⟨y, hy, hyT, hlim, hdot⟩ := power_limit T (by
      intro a b
      rw [hTa, hTa, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, hHs])
    (Sec m m) (fun z hz => (Sec m m).sub_mem ((Sec m m).smul_mem _ hz) (hHW z hz)) hcμ
    (by
      intro z hz
      rw [hTa, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h3 := hc₀ z hz
      have h4 := dot_self_nonneg z
      have h5 : c₀ ≤ c := by have := le_abs_self c₀; have := abs_nonneg μ; linarith
      nlinarith)
    (by
      intro z hz
      rw [hTa, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h3 := hmin z hz
      linarith) (refW_sec A m)
  have hyE : H y = (-μ) • y := by
    rw [hTa] at hyT
    have h3 : H y = c • y - (c + μ) • y := by rw [← hyT]; abel
    rw [h3]; module
  refine ⟨y, hy, ?_, -μ, hyE, hmin, ?_, ?_⟩
  · -- the overlap with `P` is positive
    have h3 : P ⬝ᵥ y = P ⬝ᵥ refW A m := hdot P hP (by
      rw [hTa]
      have h4 : H P = (-μ) • P := by rw [neg_smul, ← hPE, LinearMap.neg_apply, neg_neg]
      rw [h4]; module)
    have h5 : P ⬝ᵥ refW A m = ∑ α, P (conf α α) * amp A m α := by
      rw [dot_conf]
      refine sum_congr rfl fun α _ => ?_
      simp only [refW, ofMat_conf, mul_ite, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_univ α)]
    have h6 : 0 < P ⬝ᵥ refW A m := by
      rw [h5]
      obtain ⟨α, hα⟩ := hPp hx0
      have h7 : α.card = m := by
        by_contra hcon
        exact hα.ne' (mem_sec.mp hP α α fun h' => hcon h'.1)
      exact sum_pos' (fun β _ => mul_nonneg (hPd β) (amp_nonneg A m β))
        ⟨α, mem_univ α, mul_pos hα (amp_pos A h7)⟩
    rintro rfl
    rw [dotProduct_zero] at h3
    exact h6.ne h3
  · -- `S⁺` annihilates all iterates
    set N : Submodule ℝ (Finset (Mode V) → ℝ) := LinearMap.ker (sPlus ∘ₗ hole A) with hN
    have hNT : ∀ z ∈ N, T z ∈ N := by
      intro z (hz : sPlus (hole A z) = 0)
      change sPlus (hole A (T z)) = 0
      rw [hTa, map_sub, map_sub, map_smul, map_smul, hz, hH, hole_hubbard h, ← hubbard_sPlus, hz,
        map_zero, smul_zero, sub_zero]
    have hNk : ∀ k : ℕ, (T ^ k) (refW A m) ∈ N := by
      intro k
      induction k with
      | zero => exact sPlus_hole_refW h1 h2
      | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hNT _ ih
    have hNcl : IsClosed (N : Set (Finset (Mode V) → ℝ)) := Submodule.closed_of_finiteDimensional N
    exact hNcl.mem_of_tendsto hlim (Eventually.of_forall fun k => N.smul_mem _ (hNk k))
  · -- all iterates are symmetric matrices
    have hNk : ∀ k : ℕ, (T ^ k) (refW A m) ∈ (symMat : Submodule ℝ (Finset (Mode V) → ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro α β
        change refW A m (conf β α) = refW A m (conf α β)
        rw [refW, ofMat_conf, ofMat_conf]
        by_cases hαβ : α = β
        · rw [hαβ]
        · rw [ite_eq_right hαβ, ite_eq_right fun h => hαβ h.symm]
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact symMat.sub_mem (symMat.smul_mem _ ih) (hubbard_symMat ih)
    have hNcl : IsClosed ((symMat : Submodule ℝ (Finset (Mode V) → ℝ)) :
        Set (Finset (Mode V) → ℝ)) := Submodule.closed_of_finiteDimensional symMat
    exact hNcl.mem_of_tendsto hlim (Eventually.of_forall fun k => symMat.smul_mem _ (hNk k))

end FirstTriplet
