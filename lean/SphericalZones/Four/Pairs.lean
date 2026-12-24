/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Ghosts
import Mathlib.Tactic.Linarith

/-! # Projective sign counts and the radius sum -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {u v : Fin 4 → Vec d} {b : Fin 4 → ℝ} {e : Signs 4}

open Classical in
def closedSigns (u : Fin 4 → Vec d) (b : Fin 4 → ℝ) : Finset (Signs 4) :=
  Finset.univ.filter (Feasible u b)

def pairRows (u : Fin 4 → Vec d) (b : Fin 4 → ℝ) : Finset (Signs 4) :=
  (closedSigns u b).filter (fun e => e 0 = true)

@[simp] theorem mem_closedSigns : e ∈ closedSigns u b ↔ Feasible u b e := by
  simp [closedSigns]

@[simp] theorem mem_pairRows : e ∈ pairRows u b ↔ Feasible u b e ∧ e 0 = true := by
  simp [pairRows]

theorem reverse_feasible_iff : Feasible u b (reverseSigns e) ↔ Feasible u b e :=
  ⟨fun h => by simpa using h.reverse, Feasible.reverse⟩

theorem Selected.many_feasible (h : Selected u b) : 14 ≤ (closedSigns u b).card := by
  classical
  let G := ghostPairs u b
  let R := G.image reverseSigns
  have hgr : Disjoint G R := by
    rw [Finset.disjoint_left]
    intro e he hr
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hr
    have he₀ := (mem_ghostPairs.mp he).1
    simp [reverseSigns, (mem_ghostPairs.mp hf).1] at he₀
  have hinj : Function.Injective (@reverseSigns 4) :=
    Function.LeftInverse.injective reverseSigns_reverseSigns
  have hr : R.card = G.card := Finset.card_image_of_injective G hinj
  have ghost {e : Signs 4} (he : e ∈ G ∪ R) : Ghost u b e := by
    rcases Finset.mem_union.mp he with he | he
    · exact (mem_ghostPairs.mp he).2
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      exact (mem_ghostPairs.mp hf).2.reverse
  have hd : Disjoint (liveSigns u b) (G ∪ R) := by
    rw [Finset.disjoint_left]
    exact fun _ hl hg => (mem_liveSigns.mp hl).ne' (ghost hg).2
  have hsub : liveSigns u b ∪ (G ∪ R) ⊆ closedSigns u b := by
    intro e he
    rw [mem_closedSigns]
    rcases Finset.mem_union.mp he with he | he
    · exact feasible_of_pos (by decide) (mem_liveSigns.mp he)
    · exact (ghost he).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hgr, hr] at hc
  have hg : 4 ≤ G.card := h.four_ghost_pairs
  have hl : (liveSigns u b).card = 6 := h.count
  omega

theorem Selected.exists_live (h : Selected u b) : ∃ e, 0 < radius u b e := by
  have hp : 0 < (liveSigns u b).card := by
    change 0 < liveCount u b
    rw [h.count]
    decide
  obtain ⟨e, he⟩ := Finset.card_pos.mp hp
  exact ⟨e, mem_liveSigns.mp he⟩

theorem pairRows_of_feasible (hf : Feasible u b e) :
    e ∈ pairRows u b ∨ reverseSigns e ∈ pairRows u b := by
  cases h : e 0
  · exact Or.inr (mem_pairRows.mpr ⟨hf.reverse, by simp [reverseSigns, h]⟩)
  · exact Or.inl (mem_pairRows.mpr ⟨hf, h⟩)

theorem Selected.rows_nonempty (h : Selected u b) : (pairRows u b).Nonempty := by
  obtain ⟨e, he⟩ := h.exists_live
  rcases pairRows_of_feasible (feasible_of_pos (by decide) he) with h | h <;> exact ⟨_, h⟩

theorem sum_pairRows (u : Fin 4 → Vec d) (b : Fin 4 → ℝ) :
    ∑ s : ↥(pairRows u b), radius u b s.1 = (∑ e, radius u b e) / 2 := by
  classical
  let T := (Finset.univ : Finset (Signs 4)).filter fun e => e 0 = true
  let F := (Finset.univ : Finset (Signs 4)).filter fun e => ¬ e 0 = true
  have rev : ∑ e ∈ T, radius u b e = ∑ e ∈ F, radius u b e := by
    apply Finset.sum_bij' (fun e _ => reverseSigns e) (fun e _ => reverseSigns e)
    · intro e he
      simp [T, F, reverseSigns] at he ⊢
      exact he
    · intro e he
      simp [T, F, reverseSigns] at he ⊢
      exact he
    · exact fun e _ => reverseSigns_reverseSigns e
    · exact fun e _ => reverseSigns_reverseSigns e
    · exact fun e _ => (radius_neg_sign u b e).symm
  have hT : ∑ e ∈ pairRows u b, radius u b e = ∑ e ∈ T, radius u b e := by
    apply Finset.sum_subset (fun e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_pairRows.mp he).2⟩)
    intro e he hne
    exact zero_of_infeasible (by decide) fun hf =>
      hne (mem_pairRows.mpr ⟨hf, (Finset.mem_filter.mp he).2⟩)
  have hsum : ∑ e ∈ T, radius u b e + ∑ e ∈ F, radius u b e = ∑ e, radius u b e :=
    Finset.sum_filter_add_sum_filter_not _ (fun e : Signs 4 => e 0 = true) (radius u b)
  rw [Finset.sum_coe_sort, hT]
  linarith

theorem Selected.row_total (h : Selected u b) :
    ∑ s : ↥(pairRows u b), radius u b s.1 + ∑ i, b i < L := by
  rw [sum_pairRows, add_comm]
  exact h.small

theorem Selected.decrease_impossible (h : Selected u b) (hv : ∀ i, ‖v i‖ = 1)
    (hdead : ∀ e, ¬ Feasible u b e → ¬ Feasible v b e)
    (hdrop : ∀ e ∈ pairRows u b, ∀ x, ¬ Fits v b e x (radius u b e)) : False := by
  have hlt (e : Signs 4) (hp : 0 < radius v b e) : radius v b e < radius u b e := by
    have he : Feasible u b e := by
      by_contra hf
      exact hdead e hf (feasible_of_pos (by decide) hp)
    obtain ⟨x, hx⟩ := best_of_live (by decide) hv hp
    by_contra! hn
    have hf := hx.fit.mono hn
    rcases pairRows_of_feasible he with h₁ | h₂
    · exact hdrop _ h₁ _ hf
    · exact hdrop _ h₂ _ (by rw [radius_neg_sign]; exact hf.reverse)
  have hsum : ∑ e, radius v b e < ∑ e, radius u b e := by
    apply Finset.sum_lt_sum
    · intro e _
      rcases (radius_nonneg v b e).eq_or_lt with he | he
      · exact he.symm.trans_le (radius_nonneg _ _ _)
      · exact (hlt e he).le
    · obtain ⟨e, he⟩ := h.exists_live
      refine ⟨e, Finset.mem_univ _, ?_⟩
      rcases (radius_nonneg v b e).eq_or_lt with hf | hf
      · exact hf.symm.trans_lt he
      · exact hlt e hf
  have hleast := h.least v b hv (fun i => (h.pos i).le) (fun i => (h.ltL i).le)
  unfold total at hleast
  linarith

end SphericalZones.Four
