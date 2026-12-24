/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Bridge
import Mathlib.Tactic.Linarith

/-! # Antipodal components and the sharp one-zone bound -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

theorem cell_antipode (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    (fun x => -x) '' cell u β e = cell u β (reverseSigns e) := by
  ext p
  simp [cell]

/-- The pointwise antipode of a component is a different component with the
same inradius, even when some widths vanish. -/
theorem component_antipode (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {C : Set (Vec d)} (hC : C ∈ components u β) :
    (fun x => -x) '' C ∈ components u β ∧ (fun x => -x) '' C ≠ C ∧
    inradius ((fun x => -x) '' C) = inradius C := by
  have h := cell_bijective (u := u) hn hb hL
  obtain ⟨e, he, rfl⟩ := h.surjOn hC
  rw [cell_antipode]
  have hne : (cell u β (reverseSigns e)).Nonempty := by
    rw [← cell_antipode]
    exact Set.Nonempty.image _ he
  refine ⟨h.mapsTo hne,fun eq => reverseSigns_ne hn e (h.injOn hne he eq),?_⟩
  rw [inradius_eq_radius hd hu hb hL,inradius_eq_radius hd hu hb hL,radius_neg_sign]

theorem one_radius (u : Fin 1 → Vec d) (β : Fin 1 → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hL : ∀ i, β i ≤ L) (e : Signs 1) : radius u β e = L - β 0 := by
  apply le_antisymm (le_sub_iff_add_le.mpr (radius_add_le hL 0))
  have h := oriented_unit hu e 0
  have hne : oriented u e 0 ≠ 0 := norm_ne_zero_iff.mp (by simp [h])
  apply le_radius_of_fits (by decide) (x := oriented u e 0)
  refine ⟨h,fun i => ?_⟩
  rw [Subsingleton.elim i 0,angle_self hne]
  linarith

theorem one_total (u : Fin 1 → Vec d) (β : Fin 1 → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hL : ∀ i, β i ≤ L) : total u β = L := by
  have hc : Fintype.card (Signs 1) = 2 := by simp [Signs]
  simp only [total,one_radius u β hu hL,Finset.sum_const,Finset.card_univ,hc,
    Fin.sum_univ_one]
  norm_num

end SphericalZones
