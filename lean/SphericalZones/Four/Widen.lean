/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equal widening and selection of the number of live cells -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {u : Fin n → Vec d} {β : Fin n → ℝ}

@[simp] theorem mem_liveSigns {e : Signs n} :
    e ∈ liveSigns u β ↔ 0 < radius u β e := by
  simp [liveSigns]

theorem liveCount_twice (hn : 1 ≤ n) (u : Fin n → Vec d) (β : Fin n → ℝ) :
    ∃ m : ℕ, liveCount u β = 2 * m := by
  let i : Fin n := ⟨0, hn⟩
  let s := liveSigns u β
  let p : Signs n → Prop := fun e => e i = true
  classical
  have he : (s.filter p).card = (s.filter fun e => ¬ p e).card := by
    apply Finset.card_nbij' reverseSigns reverseSigns
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, s, mem_liveSigns, p] at he ⊢
      exact ⟨by rw [radius_neg_sign]; exact he.1, by simp [reverseSigns, he.2]⟩
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, s, mem_liveSigns, p] at he ⊢
      exact ⟨by rw [radius_neg_sign]; exact he.1, by simpa [reverseSigns] using he.2⟩
    · exact fun e _ => reverseSigns_reverseSigns e
    · exact fun e _ => reverseSigns_reverseSigns e
  refine ⟨(s.filter p).card, ?_⟩
  change s.card = _
  have hs := Finset.card_filter_add_card_filter_not (s := s) p
  omega

def widen (β : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := fun i => β i + t

theorem fits_widen_iff (e : Signs n) (x : Vec d) (r t : ℝ) :
    Fits u (widen β t) e x r ↔ Fits u β e x (r + t) := by
  simp only [Fits, widen]
  exact and_congr_right fun _ => forall_congr' fun i => by constructor <;> intro h <;> linarith

/-- The positive part of every clearance decreases linearly down to zero. -/
theorem radius_widen (hn : 1 ≤ n) (u : Fin n → Vec d) (β : Fin n → ℝ)
    (e : Signs n) {t : ℝ} (ht : 0 ≤ t) :
    radius u (widen β t) e = max 0 (radius u β e - t) := by
  apply le_antisymm
  · apply radius_le_of_forall (le_max_left _ _)
    intro x r _ hf
    exact le_max_of_le_right (le_sub_iff_add_le.mpr
      (le_radius_of_fits hn ((fits_widen_iff e x r t).mp hf)))
  · apply max_le (radius_nonneg _ _ _)
    rw [sub_le_iff_le_add]
    apply radius_le_of_forall (add_nonneg (radius_nonneg _ _ _) ht)
    intro x r _ hf
    rw [← sub_le_iff_le_add]
    apply le_radius_of_fits hn (x := x)
    rwa [fits_widen_iff, sub_add_cancel]

theorem total_widen (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ e ∈ liveSigns u β, t ≤ radius u β e) :
    total u (widen β t) = total u β + ((n : ℝ) - (liveCount u β : ℝ) / 2) * t := by
  classical
  have step (e : Signs n) : radius u (widen β t) e =
      radius u β e - (if e ∈ liveSigns u β then t else 0) := by
    rw [radius_widen hn u β e ht]
    split
    · exact max_eq_right (sub_nonneg.mpr (hm e ‹_›))
    · have he : radius u β e = 0 :=
        le_antisymm (le_of_not_gt (mt mem_liveSigns.mpr ‹_›)) (radius_nonneg _ _ _)
      rw [he, sub_zero, max_eq_left (by linarith)]
  unfold total
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [widen, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin, liveCount]
  ring

/-- Widen to the first disappearing pair. This step needs no compactness
or genericity, and simultaneous disappearances are allowed. -/
theorem fewer_live (hn : 1 ≤ n) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (hm : 2 * n ≤ liveCount u β) :
    ∃ γ : Fin n → ℝ, (∀ i, 0 < γ i) ∧ (∀ i, γ i ≤ L) ∧
      total u γ ≤ total u β ∧ liveCount u γ < liveCount u β := by
  have hpos : 0 < liveCount u β := by omega
  obtain ⟨a, ha, hmin⟩ := (liveSigns u β).exists_min_image (radius u β)
    (Finset.card_pos.mp hpos)
  let t := radius u β a
  have ht : 0 < t := mem_liveSigns.mp ha
  refine ⟨widen β t, fun i => add_pos (hb i) ht, fun i => ?_, ?_, ?_⟩
  · show β i + t ≤ L
    rw [add_comm]
    exact radius_add_le hL i
  · rw [total_widen hn ht.le hmin]
    have hmr : 2 * (n : ℝ) ≤ (liveCount u β : ℝ) := by exact_mod_cast hm
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
  · apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro e he
      rw [mem_liveSigns, radius_widen hn _ _ _ ht.le, lt_max_iff] at he
      rw [mem_liveSigns]
      rcases he with h | h <;> linarith
    · intro h
      have he := h ha
      rw [mem_liveSigns, radius_widen hn _ _ _ ht.le] at he
      simp [t] at he

/-- A smallest live count among strict failures must be six, and the family
must have four walls. The poles stay fixed throughout this reduction. -/
theorem reduce_to_six (two : TwoPairBound) (hd : 2 ≤ d) (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (hfail : total u β < L) :
    n = 4 ∧ ∃ γ : Fin n → ℝ, (∀ i, 0 < γ i) ∧ (∀ i, γ i ≤ L) ∧
      total u γ ≤ total u β ∧ liveCount u γ = 6 := by
  classical
  let P : ℕ → Prop := fun k => ∃ γ : Fin n → ℝ, (∀ i, 0 < γ i) ∧
    (∀ i, γ i ≤ L) ∧ total u γ ≤ total u β ∧ liveCount u γ = k
  have hp : ∃ k, P k := ⟨_, β, hb, hL, le_rfl, rfl⟩
  obtain ⟨γ, hγ, hγL, hle, hcard⟩ := Nat.find_spec hp
  have hlo : 4 < liveCount u γ :=
    lt_of_not_ge fun h => (hle.trans_lt hfail).not_ge (two hd hn u γ hu hγ hγL h)
  have hhi : liveCount u γ < 2 * n := by
    by_contra! h
    obtain ⟨δ, hδ, hδL, hle', hlt⟩ := fewer_live hn hγ hγL h
    have hh : P (liveCount u δ) := ⟨δ, hδ, hδL, hle'.trans hle, rfl⟩
    exact (hlt.trans_eq hcard).not_ge (Nat.find_min' hp hh)
  obtain ⟨m, hm⟩ := liveCount_twice hn u γ
  exact ⟨by omega, γ, hγ, hγL, hle, by omega⟩

theorem up_to_three (two : TwoPairBound) (hd : 2 ≤ d) (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) :
    L ≤ total u β := by
  by_contra! h
  have h4 := (reduce_to_six two hd hn (by omega) hu hb hL h).1
  omega

end SphericalZones.Four
