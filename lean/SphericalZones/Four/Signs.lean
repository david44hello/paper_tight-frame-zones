/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Circuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # The singleton and two-against-two sign patterns -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

/-- Four distinct wall indices, displayed in the current order. -/
structure Quad (i j k l : Fin 4) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

variable {i j k l : Fin 4}

theorem Quad.exhaust (q : Quad i j k l) (m : Fin 4) :
    m = i ∨ m = j ∨ m = k ∨ m = l := by
  have eq : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [q.ij, q.ik, q.il, q.jk, q.jl, q.kl]
  have h : m ∈ ({i, j, k, l} : Finset (Fin 4)) := eq.symm ▸ Finset.mem_univ m
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

theorem Quad.sum {E : Type} [AddCommMonoid E] (q : Quad i j k l) (f : Fin 4 → E) :
    ∑ m, f m = f i + f j + f k + f l := by
  have eq : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [q.ij, q.ik, q.il, q.jk, q.jl, q.kl]
  rw [← eq]
  simp [q.ij, q.ik, q.il, q.jk, q.jl, q.kl, add_assoc]

theorem Quad.swapLeft (q : Quad i j k l) : Quad j i k l :=
  ⟨q.ij.symm, q.jk, q.jl, q.ik, q.il, q.kl⟩

theorem Quad.swapRight (q : Quad i j k l) : Quad i j l k :=
  ⟨q.ij, q.il, q.ik, q.jl, q.jk, q.kl.symm⟩

theorem Quad.swapMiddle (q : Quad i j k l) : Quad i k j l :=
  ⟨q.ik, q.ij, q.il, q.jk.symm, q.kl, q.jl⟩

theorem Quad.exchange (q : Quad i j k l) : Quad k l i j :=
  ⟨q.kl, q.ik.symm, q.jk.symm, q.il.symm, q.jl.symm, q.ij⟩

theorem Quad.perm (σ : Equiv.Perm (Fin 4)) : Quad (σ 0) (σ 1) (σ 2) (σ 3) :=
  ⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide),
    σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩

theorem single_index (h : singleMinus i = singleMinus j ∨
    singleMinus i = reverseSigns (singleMinus j)) : i = j := by
  rcases h with h | h
  · by_contra hh
    simpa [singleMinus, hh] using congrFun h i
  · have ne : ∃ m : Fin 4, m ≠ i ∧ m ≠ j := by
      have hcard : ({i, j} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card :=
        (Finset.card_insert_le _ _).trans_lt (by simp)
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨m, by simpa using hm⟩
    obtain ⟨m, hm, hm'⟩ := ne
    simpa [singleMinus, reverseSigns, hm, hm'] using congrFun h m

variable {v : Fin 4 → Vec d} {b p : Fin 4 → ℝ}

theorem Circuit.face_contact (h : Circuit v b p) (i : Fin 4) :
    ∃ x a, Contact v b (singleMinus i) x 0 a ∧ a i = 0 ∧ ∀ j, j ≠ i → 0 < a j := by
  obtain ⟨x, a, ha, j, hj⟩ := h.ghost_omission (h.all_ghosts i)
  have hij := single_index (h.omit_shape ha hj)
  subst j
  refine ⟨x, a, ha, hj, fun m hm => lt_of_le_of_ne (ha.nonneg m) ?_⟩
  exact fun heq => hm (single_index (h.omit_shape ha heq.symm)).symm

theorem Circuit.split_live (h : Circuit v b p) (q : Quad i j k l) :
    0 < radius v b (splitSign k l) := by
  have hfe : Feasible v b (splitSign k l) := by
    apply h.feasible
    · intro he
      simpa [splitSign, allPlus] using congrFun he k
    · intro he
      simpa [splitSign, allPlus, reverseSigns, q.ik, q.il] using congrFun he i
  by_contra! hn
  obtain ⟨m, hm⟩ := h.ghost_shape ⟨hfe, le_antisymm hn (radius_nonneg _ _ _)⟩
  rcases hm with h₁ | h₂
  · have hk : k = m := by simpa [singleMinus, splitSign] using congrFun h₁ k
    have hl : l = m := by simpa [singleMinus, splitSign] using congrFun h₁ l
    exact q.kl (hk.trans hl.symm)
  · have hi : i = m := by
      simpa [singleMinus, splitSign, reverseSigns, q.ik, q.il] using congrFun h₂ i
    have hj : j = m := by
      simpa [singleMinus, splitSign, reverseSigns, q.jk, q.jl] using congrFun h₂ j
    exact q.ij (hi.trans hj.symm)

end SphericalZones.Four
