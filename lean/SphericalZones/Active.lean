/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Facets
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Retaining only balls with a spherical patch on the boundary -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {A : Finset (Signs n)}

def Determines (u : Fin n → Vec d) (β : Fin n → ℝ) (A : Finset (Signs n)) : Prop :=
  ∀ y, (∀ e ∈ A, ‖y + center u β e‖ ≤ 1) → inAll u β y

open Classical in
def activeSigns (u : Fin n → Vec d) (β : Fin n → ℝ) : Finset (Signs n) :=
  Finset.univ.filter (Active u β)

@[simp] theorem mem_activeSigns : e ∈ activeSigns u β ↔ Active u β e := by
  simp [activeSigns]

theorem active_count (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) :
    (activeSigns u β).card ≤ liveCount u β :=
  Finset.card_le_card fun _ he => (mem_activeSigns.mp he).live hd hn hu hb hB

theorem margin_exists (h : ∀ f ∈ A, ‖y + center u β f‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ f ∈ A, r ≤ 1 - ‖y + center u β f‖ := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · exact ⟨1,one_pos,by simp [hA]⟩
  obtain ⟨f,hf,hm⟩ := Finset.exists_min_image A (fun f => 1 - ‖y + center u β f‖) hA
  exact ⟨_,sub_pos.mpr (h f hf),hm⟩

/-- Strictness is needed only for the other retained inequalities. -/
theorem active_of_tight (hA : Determines u β A) (ht : ‖y + center u β e‖ = 1)
    (hs : ∀ f ∈ A.erase e, ‖y + center u β f‖ < 1) : Active u β e := by
  obtain ⟨r,hr,hm⟩ := margin_exists hs
  refine ⟨y + center u β e,r,ht,hr,?_⟩
  intro p hp
  refine ⟨hp.1,hA _ ?_⟩
  intro f hf
  by_cases he : f = e
  · rw [he, sub_add_cancel, hp.1]
  have hdist := (chord_le_angle ht hp.1).trans_lt hp.2
  rw [norm_sub_rev] at hdist
  rw [show p - center u β e + center u β f =
    (p - (y + center u β e)) + (y + center u β f) by abel]
  apply (norm_add_le _ _).trans
  linarith [hm f (Finset.mem_erase.mpr ⟨he,hf⟩)]

theorem strict_segment {v : Vec d} {t : ℝ} (hv : ‖v‖ < 1)
    (hy : ‖y + v‖ ≤ 1) (ht : 0 ≤ t) (h1 : t < 1) : ‖t • y + v‖ < 1 := by
  rw [show t • y + v = t • (y + v) + (1-t) • v by module]
  apply lt_of_le_of_lt (norm_add_le _ _)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_pos (sub_pos.mpr h1)]
  nlinarith [mul_le_mul_of_nonneg_left hy ht, mul_lt_mul_of_pos_left hv (sub_pos.mpr h1)]

theorem indispensable_active (h0 : ∀ f, ‖center u β f‖ < 1) (hA : Determines u β A)
    (hsmall : ¬ Determines u β (A.erase e)) : Active u β e := by
  unfold Determines at hsmall
  push Not at hsmall
  obtain ⟨y,hy,hout⟩ := hsmall
  have hlarge : 1 < ‖y + center u β e‖ := by
    by_contra! h
    apply hout (hA y ?_)
    intro f hf
    by_cases he : f = e
    · exact he.symm ▸ h
    · exact hy f (Finset.mem_erase.mpr ⟨he,hf⟩)
  let g : ℝ → ℝ := fun t => ‖t • y + center u β e‖
  have h₀ : g 0 < 1 := by simpa [g] using h0 e
  have h₁ : 1 < g 1 := by simpa [g] using hlarge
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1 : ℝ) ∈ Icc (g 0) (g 1) from ⟨h₀.le,h₁.le⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun he => by subst t; exact h₁.ne heq.symm
  apply active_of_tight (y := t • y) hA heq
  exact fun f hf => strict_segment (h0 f) (hy f hf) ht.1 ht1

theorem active_determines (h0 : ∀ f, ‖center u β f‖ < 1) :
    Determines u β (activeSigns u β) := by
  classical
  let S := Finset.univ.filter (Determines u β)
  have hn : S.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun _ h f => h f (Finset.mem_univ _)⟩⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image S Finset.card hn
  have ha := (Finset.mem_filter.mp hA).2
  intro y hy
  apply ha y
  intro e he
  refine hy e (mem_activeSigns.mpr (indispensable_active h0 ha ?_))
  exact fun h => (Finset.card_erase_lt_of_mem he).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem active_exists (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (h0 : ∀ f, ‖center u β f‖ < 1) : ∃ e, Active u β e := by
  by_contra! h
  let i : Fin n := ⟨0,hn⟩
  let e : Signs n := fun _ => true
  have hh := active_determines h0 ((2 : ℝ) • u i - center u β e)
    (fun f hf => False.elim (h f (mem_activeSigns.mp hf))) e
  rw [sub_add_cancel,norm_smul,hu,Real.norm_eq_abs] at hh
  norm_num at hh

end SphericalZones
