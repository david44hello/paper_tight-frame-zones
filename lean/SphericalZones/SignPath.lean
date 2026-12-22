/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
import Mathlib.Tactic.Linarith

/-! # Counting the half-widths and radii along a sequence of sign changes -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {g : Signs n}

def changes (e g : Signs n) : Finset (Fin n) :=
  Finset.univ.filter fun i => e i ≠ g i

@[simp] theorem mem_changes {i : Fin n} : i ∈ changes e g ↔ e i ≠ g i := by
  simp [changes]

def changeWidth (β : Fin n → ℝ) (e g : Signs n) : ℝ := ∑ i ∈ changes e g, β i

def remaining (e g : Signs n) : Finset (Signs n) :=
  Finset.univ.filter fun f => changes f g ⊆ changes e g

@[simp] theorem mem_remaining : f ∈ remaining e g ↔ changes f g ⊆ changes e g := by
  simp [remaining]

def pathSum (u : Fin n → Vec d) (β : Fin n → ℝ) (e g : Signs n) :=
  ∑ s ∈ remaining e g, radius u β s

theorem changes_split (h : ∀ i, e i = g i → f i = g i) :
    changes e f ∪ changes f g = changes e g ∧ Disjoint (changes e f) (changes f g) := by
  constructor
  · ext i
    simp only [Finset.mem_union,mem_changes]
    specialize h i
    grind
  · rw [Finset.disjoint_left]
    intro i
    simp only [mem_changes]
    specialize h i
    cases he : e i <;> cases hf : f i <;> cases hg : g i <;> simp [he,hf,hg] at h ⊢

theorem changeWidth_split (β : Fin n → ℝ) (h : ∀ i, e i = g i → f i = g i) :
    changeWidth β e f + changeWidth β f g = changeWidth β e g := by
  obtain ⟨h₁,h₂⟩ := changes_split h
  unfold changeWidth
  rw [← Finset.sum_union h₂,h₁]

theorem changeWidth_reverse (β : Fin n → ℝ) (e : Signs n) :
    changeWidth β e (reverseSigns e) = ∑ i, β i := by
  have h : changes e (reverseSigns e) = Finset.univ := by
    ext i
    simp [reverseSigns]
  rw [changeWidth,h]

theorem pathSum_start (u : Fin n → Vec d) (β : Fin n → ℝ) (e g : Signs n) :
    radius u β e ≤ pathSum u β e g :=
  Finset.single_le_sum (f := radius u β) (fun _ _ => radius_nonneg _ _ _)
    (mem_remaining.mpr (Finset.Subset.refl _))

theorem pathSum_step (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hne : f ≠ e) (h : ∀ i, e i = g i → f i = g i) :
    (changes f g).card < (changes e g).card ∧
    radius u β e + pathSum u β f g ≤ pathSum u β e g := by
  obtain ⟨h₁,h₂⟩ := changes_split h
  have hsub : changes f g ⊆ changes e g := h₁ ▸ Finset.subset_union_right
  have hnot : ¬changes e g ⊆ changes f g := by
    intro hs
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hi' : i ∈ changes e f := mem_changes.mpr hi.symm
    exact Finset.disjoint_left.mp h₂ hi' (hs (by rw [← h₁]; exact Finset.mem_union_left _ hi'))
  have hpath : insert e (remaining f g) ⊆ remaining e g := by
    intro s hs
    rw [mem_remaining]
    rcases Finset.mem_insert.mp hs with rfl|h'
    · exact Finset.Subset.refl _
    · exact (mem_remaining.mp h').trans hsub
  refine ⟨Finset.card_lt_card ⟨hsub,hnot⟩,?_⟩
  unfold pathSum
  rw [← Finset.sum_insert (by simpa using hnot : e ∉ remaining f g)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hpath (fun _ _ _ => radius_nonneg _ _ _)

/-- An already changed coordinate chooses at most one sign of each pair. -/
theorem pathSum_half (u : Fin n → Vec d) (β : Fin n → ℝ) (hne : f ≠ e) :
    2*pathSum u β f (reverseSigns e) ≤ ∑ s, radius u β s := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let S := remaining f (reverseSigns e)
  have hi' : f i = reverseSigns e i := by
    unfold reverseSigns
    cases hf : f i <;> cases he : e i <;> simp [he,hf] at hi ⊢
  have same (s : Signs n) (hs : s ∈ S) : s i = reverseSigns e i := by
    by_contra hn
    exact (mem_changes.mp ((mem_remaining.mp hs) (mem_changes.mpr hn))) hi'
  have hd : Disjoint S (S.image reverseSigns) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs'
    have hh := same _ hs
    have h' := same t ht
    simp [reverseSigns] at h' hh
    simp [h'] at hh
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (S ∪ S.image reverseSigns)) (f := radius u β)
    (fun _ _ _ => radius_nonneg _ _ _)
  have hi : Function.Injective (@reverseSigns n) :=
    Function.LeftInverse.injective reverseSigns_reverseSigns
  rw [Finset.sum_union hd,Finset.sum_image hi.injOn] at hsum
  simp only [radius_neg_sign] at hsum
  rw [two_mul]
  exact hsum

end SphericalZones
