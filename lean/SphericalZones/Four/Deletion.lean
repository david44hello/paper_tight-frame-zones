/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Dominated
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-! # Delete a narrowest wall and count the parent signs -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p : Fin 4 → ℝ} {e : Signs 4}
    {i j k l : Fin 4} {f : Signs 3} {y : Vec d} {r : ℝ}

def dropSign (k : Fin 4) (e : Signs 4) : Signs 3 := e ∘ k.succAbove

def parentRadius (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (k : Fin 4) (f : Signs 3) : ℝ :=
  radius (v ∘ k.succAbove) (b ∘ k.succAbove) f

theorem parent_fit (h : Fits (v ∘ k.succAbove) (b ∘ k.succAbove) (dropSign k e) y r)
    (m : Fin 4) (hm : m ≠ k) : angle y (oriented v e m) + b m + r ≤ L := by
  rcases Fin.eq_self_or_eq_succAbove k m with h' | ⟨j, h'⟩
  · exact (hm h').elim
  · subst m
    exact h.2 j

theorem Circuit.positive_parent (h : Circuit v b p) (k : Fin 4) :
    parentRadius v b k (dropSign k allPlus) ≤ radius v b allPlus := by
  apply radius_le_of_forall (radius_nonneg _ _ _)
  intro y r _ hr
  have hle : r ≤ 0 := by
    apply h.triple_bound k hr.1
    intro m hm
    simpa [oriented, allPlus] using parent_fit hr m hm
  exact hle.trans (radius_nonneg _ _ _)

theorem Frame.dominated (F : Frame v b p) (q : Quad i j k l)
    (hki : b k ≤ b i) (hkl : b k ≤ b l) (hlj : b l ≤ b j) :
    parentRadius v b k (dropSign k (splitSign k l)) ≤ radius v b (splitSign k l) := by
  apply radius_le_of_forall (radius_nonneg _ _ _)
  intro y r _ hr
  by_contra! hlt
  apply F.no_trial q hki hkl hlj (y := y)
  refine ⟨hr.1, fun m hm => ?_⟩
  linarith [parent_fit hr m hm]

theorem le_children (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (k : Fin 4) (e : Signs 4) :
    radius v b e ≤ childSum v b k (dropSign k e) := by
  have he : extendSign k (dropSign k e) (e k) = e :=
    Fin.insertNth_self_removeNth k e
  unfold childSum
  cases h : e k with
  | true =>
    rw [h] at he
    rw [he]
    exact le_add_of_nonneg_right (radius_nonneg _ _ _)
  | false =>
    rw [h] at he
    rw [he]
    exact le_add_of_nonneg_left (radius_nonneg _ _ _)

/-- A parent sign and its antipode have equal costs. -/
def SamePair (f g : Signs 3) : Prop := f = g ∨ f = reverseSigns g

theorem paid_parent (h : parentRadius v b k (dropSign k e) ≤ radius v b e)
    (hf : SamePair f (dropSign k e)) :
    parentRadius v b k f ≤ childSum v b k f := by
  rcases hf with he | he
  · rw [he]
    exact h.trans (le_children _ _ _ _)
  · rw [he]
    have hr : parentRadius v b k (reverseSigns (dropSign k e)) ≤ radius v b (reverseSigns e) := by
      unfold parentRadius at *
      rwa [radius_neg_sign, radius_neg_sign]
    exact hr.trans (le_children v b k (reverseSigns e))

theorem drop_eq (q : Quad i j k l) {e g : Signs 4}
    (hj : e j = g j) (hk : e k = g k) (hl : e l = g l) :
    dropSign i e = dropSign i g := by
  funext m
  change e (i.succAbove m) = g (i.succAbove m)
  rcases q.exhaust (i.succAbove m) with he | he | he | he
  · exact (Fin.succAbove_ne _ _ he).elim
  · rwa [he]
  · rwa [he]
  · rwa [he]

theorem parent_cases (q : Quad i j k l) (f : Signs 3) :
    SamePair f (dropSign i allPlus) ∨
    SamePair f (dropSign i (splitSign i j)) ∨
    SamePair f (dropSign i (splitSign i k)) ∨
    SamePair f (dropSign i (splitSign i l)) := by
  let g := extendSign i f true
  have hg : dropSign i g = f := by
    funext m
    simp [dropSign, g, extendSign]
  rw [← hg]
  have pos (s : Signs 4) (h₁ : g j = s j) (h₂ : g k = s k) (h₃ : g l = s l) :
      SamePair (dropSign i g) (dropSign i s) := Or.inl (drop_eq q h₁ h₂ h₃)
  have neg (s : Signs 4) (h₁ : g j = !(s j)) (h₂ : g k = !(s k)) (h₃ : g l = !(s l)) :
      SamePair (dropSign i g) (dropSign i s) := Or.inr
    (drop_eq q (e := g) (g := reverseSigns s) h₁ h₂ h₃)
  cases hj : g j <;> cases hk : g k <;> cases hl : g l
  · left; apply neg <;> simp [allPlus, hj, hk, hl]
  · right; right; right; apply neg <;> simp [splitSign, hj, hk, hl, q.ij.symm, q.ik.symm, q.jl, q.kl]
  · right; right; left; apply neg <;> simp [splitSign, hj, hk, hl, q.ij.symm, q.il.symm, q.jk, q.kl.symm]
  · right; left; apply pos <;> simp [splitSign, hj, hk, hl, q.ik.symm, q.il.symm, q.jk.symm, q.jl.symm]
  · right; left; apply neg <;> simp [splitSign, hj, hk, hl, q.ik.symm, q.il.symm, q.jk.symm, q.jl.symm]
  · right; right; left; apply pos <;> simp [splitSign, hj, hk, hl, q.ij.symm, q.il.symm, q.jk, q.kl.symm]
  · right; right; right; apply pos <;> simp [splitSign, hj, hk, hl, q.ij.symm, q.ik.symm, q.jl, q.kl]
  · left; apply pos <;> simp [allPlus, hj, hk, hl]

theorem Frame.delete_narrowest (F : Frame v b p) (q : Quad i j k l)
    (hij : b i ≤ b j) (hjk : b j ≤ b k) (hkl : b k ≤ b l) :
    total (v ∘ i.succAbove) (b ∘ i.succAbove) ≤ total v b := by
  classical
  let g := dropSign i (splitSign i l)
  have hcard : ({g, reverseSigns g} : Finset (Signs 3)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  apply delete_of_exceptions (n := 3) (by decide) (F.base.unit i) (fun m => (F.base.pos m).le)
    {g, reverseSigns g} hcard
  intro f hf
  rcases parent_cases q f with h₀ | h₁ | h₂ | h₃
  · exact paid_parent (F.base.positive_parent i) h₀
  · exact paid_parent (F.dominated q.exchange (hij.trans hjk) hij (hjk.trans hkl)) h₁
  · exact paid_parent (F.dominated q.swapMiddle.exchange hij (hij.trans hjk) hkl) h₂
  · exact (hf (by simpa only [Finset.mem_insert, Finset.mem_singleton, SamePair, g] using h₃)).elim

theorem Frame.impossible (F : Frame v b p) (two : TwoPairBound) (hd : 2 ≤ d) : False := by
  let σ := Tuple.sort b
  have hm : Monotone (b ∘ σ) := Tuple.monotone_sort b
  have hdel := F.delete_narrowest (Quad.perm σ)
    (hm (show (0 : Fin 4) ≤ 1 by decide)) (hm (show (1 : Fin 4) ≤ 2 by decide))
    (hm (show (2 : Fin 4) ≤ 3 by decide))
  have hlow := up_to_three_closed two hd (by decide : 1 ≤ 3) (by decide)
    (u := v ∘ (σ 0).succAbove) (β := b ∘ (σ 0).succAbove)
    (fun m => F.base.unit _) (fun m => (F.base.pos _).le)
  exact F.base.small.not_ge (hlow.trans hdel)

end SphericalZones.Four
