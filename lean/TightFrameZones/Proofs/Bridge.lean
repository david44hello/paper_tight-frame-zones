/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Bridge
public import TightFrameZones.Defs.Frame
import Mathlib.Tactic.Linarith

/-! # From lower bounds on the signed sum `total` to the component functional

`total u β = ∑ β + (∑ over all sign patterns of the radius) / 2`. The sum of the inradii over the
(finitely many) components equals the sum of the radii over all sign patterns. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ} {u : Fin n → Vec D} {β : Fin n → ℝ}

/-- The components are finite, and their inradii sum to the radii of all sign patterns. -/
theorem component_sum_eq (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (components u β).Finite ∧
      ∀ C : Finset (Set (Vec D)), (C : Set (Set (Vec D))) = components u β →
        ∑ K ∈ C, inradius K = ∑ e : Signs n, radius u β e := by
  classical
  have bij := components_image hn hu hb hL
  let C0 := (liveSigns u β).image (cell u β)
  have eq : (C0 : Set (Set (Vec D))) = components u β := by
    rw [show C0 = _ from rfl, Finset.coe_image, bij.image_eq]
  refine ⟨eq ▸ C0.finite_toSet, fun C hC => ?_⟩
  have hdC : C = C0 := Finset.coe_injective (hC.trans eq.symm)
  rw [hdC]
  unfold C0
  rw [Finset.sum_image bij.injOn, ← sum_live_radius]
  exact Finset.sum_congr rfl fun e _ => inradius_eq_radius hD hu hb hL e

/-- The component functional equals `total`. -/
theorem phiEq_total (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    PhiEq u β (total u β) := by
  obtain ⟨fin, hs⟩ := component_sum_eq hD hn hu hb hL
  refine ⟨fin, fun C hC => ?_⟩
  rw [hs C hC]
  rfl

/-- A lower bound on `total` is a lower bound on `Φ`. -/
theorem phiAtLeast_of_le_total (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {c : ℝ} (h : c ≤ total u β) :
    PhiAtLeast u β c := by
  obtain ⟨fin, hs⟩ := phiEq_total hD hn hu hb hL
  exact ⟨fin, fun C hC => (hs C hC).symm ▸ h⟩

/-- An equality for `total` is an equality for `Φ`. -/
theorem phiEq_of_total_eq (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {c : ℝ} (h : total u β = c) :
    PhiEq u β c :=
  h ▸ phiEq_total hD hn hu hb hL

/-- `Φ ≥ L` in the component form `componentBound`. -/
theorem componentBound_of_phiAtLeast (h : PhiAtLeast u β L) : componentBound u β := by
  refine ⟨h.1, fun C hC => ?_⟩
  have := h.2 C hC
  unfold L at this
  linarith

/-- A bound `L ≤ total` gives the printed inequality. -/
theorem componentBound_of_le_total (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (h : L ≤ total u β) : componentBound u β :=
  componentBound_of_phiAtLeast (phiAtLeast_of_le_total hD hn hu hb hL h)

end TightFrameZones
