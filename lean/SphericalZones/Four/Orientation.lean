/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Rank
import Mathlib.Tactic.Linarith

/-! # Orienting the dependence and locating the missing signs -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

def changeSide (ρ : Signs n) : Equiv.Perm (Signs n) where
  toFun e i := if ρ i then e i else !(e i)
  invFun e i := if ρ i then e i else !(e i)
  left_inv e := by funext i; cases h : ρ i <;> simp [h]
  right_inv e := by funext i; cases h : ρ i <;> simp [h]

theorem oriented_change (u : Fin n → Vec d) (ρ e : Signs n) :
    oriented (oriented u ρ) e = oriented u (changeSide ρ e) := by
  funext i
  cases hρ : ρ i <;> cases he : e i <;> simp [oriented, changeSide, hρ, he]

theorem radius_change (u : Fin n → Vec d) (b : Fin n → ℝ) (ρ e : Signs n) :
    radius (oriented u ρ) b e = radius u b (changeSide ρ e) := by
  simp only [radius, Fits, oriented_change]

theorem total_change (u : Fin n → Vec d) (b : Fin n → ℝ) (ρ : Signs n) :
    total (oriented u ρ) b = total u b := by
  unfold total
  simp_rw [radius_change]
  rw [Equiv.sum_comp]

theorem count_change (u : Fin n → Vec d) (b : Fin n → ℝ) (ρ : Signs n) :
    liveCount (oriented u ρ) b = liveCount u b := by
  apply Finset.card_nbij' (changeSide ρ) (changeSide ρ).symm
  · intro e he
    simpa only [Finset.mem_coe, mem_liveSigns, radius_change] using he
  · intro e he
    simpa only [Finset.mem_coe, mem_liveSigns, radius_change, Equiv.apply_symm_apply] using he
  · exact fun _ _ => Equiv.symm_apply_apply _ _
  · exact fun _ _ => Equiv.apply_symm_apply _ _

variable {v : Fin 4 → Vec d} {b : Fin 4 → ℝ}

theorem Selected.orient (h : Selected v b) (ρ : Signs 4) : Selected (oriented v ρ) b := by
  refine ⟨oriented_unit h.unit ρ, h.pos, ?_, ?_, ?_, ?_⟩
  · rw [total_change]; exact h.small
  · rw [count_change, h.count]
  · intro w c hw hc hL
    rw [total_change]
    exact h.least w c hw hc hL
  · intro c hc hL ht
    rw [total_change, total_change] at ht
    exact h.extreme c hc hL ht

def allPlus : Signs 4 := fun _ => true

def singleMinus (k : Fin 4) : Signs 4 := fun i => decide (i ≠ k)

def splitSign (k o : Fin 4) : Signs 4 := fun i => decide (i ≠ k ∧ i ≠ o)

theorem signed_positive {e : Signs 4} {x : Vec d} (h : Selected v b) (hf : Fits v b e x 0)
    (i : Fin 4) : 0 < ⟪oriented v e i, x⟫ := by
  have hp : 0 < sin (b i) := Real.sin_pos_of_pos_of_lt_pi (h.pos i)
    (by have hi := h.ltL i; unfold L at hi; linarith [Real.pi_pos])
  have hi := fit_inner h.unit (fun j => (h.pos j).le) le_rfl hf i
  rw [add_zero] at hi
  exact hp.trans_le hi

theorem infeasible_of_sum (h : Selected v b) {p : Fin 4 → ℝ} {e : Signs 4}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) (hs : ∑ i, p i • oriented v e i = 0) :
    ¬ Feasible v b e := by
  rintro ⟨x, hx⟩
  have hpos : 0 < ∑ i, p i * ⟪oriented v e i, x⟫ := by
    obtain ⟨i, hi⟩ := hp'
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (signed_positive h hx j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (signed_positive h hx i)⟩
  simp_rw [← real_inner_smul_left, ← sum_inner, hs, inner_zero_left] at hpos
  exact lt_irrefl _ hpos

theorem feasible_except (h : Selected v b) (hno : ¬Feasible v b allPlus)
    {e : Signs 4} (hp : e ≠ allPlus) (hm : e ≠ reverseSigns allPlus) : Feasible v b e := by
  classical
  let C := (closedSigns v b)ᶜ
  have hc : C.card ≤ 2 := by
    have hs : Fintype.card (Signs 4) = 16 := by simp [Signs]
    unfold C
    rw [Finset.card_compl, hs]
    have := h.many_feasible
    omega
  by_contra he
  have hsub : {e, allPlus, reverseSigns allPlus} ⊆ C := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp [C, he, hno, reverse_feasible_iff]
  have hh := Finset.card_le_card hsub
  have hne := reverseSigns_ne (by decide : 1 ≤ 4) allPlus
  simp [hp, hm, Ne.symm hne] at hh
  omega

theorem single_ne_all (k : Fin 4) : singleMinus k ≠ allPlus := by
  intro he
  simpa [singleMinus, allPlus] using congrFun he k

theorem single_ne_reverse (k : Fin 4) : singleMinus k ≠ reverseSigns allPlus := by
  intro he
  obtain ⟨j, hj⟩ := exists_ne k
  simpa [singleMinus, reverseSigns, allPlus, hj] using congrFun he j

/-- A nonnegative dependence must have full support, since another omitted
coordinate would exclude another antipodal sign pair. -/
theorem positive_dependence (h : Selected v b) {p : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) (hs : ∑ i, p i • v i = 0) :
    ∀ i, 0 < p i := by
  have hno : ¬ Feasible v b allPlus := infeasible_of_sum h hp hp'
    (by simpa [oriented, allPlus] using hs)
  intro k
  by_contra! hk
  have hz := le_antisymm hk (hp k)
  have he : ∑ i, p i • oriented v (singleMinus k) i = 0 := by
    apply Eq.trans _ hs
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = k
    · simp [hi, hz]
    · simp [oriented, singleMinus, hi]
  exact infeasible_of_sum h hp hp' he (feasible_except h hno (single_ne_all k) (single_ne_reverse k))

theorem Selected.positive_orientation (h : Selected v b) :
    ∃ (w : Fin 4 → Vec d) (p : Fin 4 → ℝ), Selected w b ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i • w i = 0 := by
  obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h.dependent
  let ρ : Signs 4 := fun i => decide (0 ≤ a i)
  have hs : ∑ i, |a i| • oriented v ρ i = 0 := by
    apply Eq.trans _ ha
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ a i
    · simp [oriented, ρ, hi, abs_of_nonneg hi]
    · simp [oriented, ρ, hi, abs_of_neg (lt_of_not_ge hi)]
  have hw := h.orient ρ
  exact ⟨_, _, hw, positive_dependence hw (fun i => abs_nonneg (a i))
    ⟨j, abs_pos.mpr hj⟩ hs, hs⟩

end SphericalZones.Four
