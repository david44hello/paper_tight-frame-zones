/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Antipodes
public import TightFrameZones.Defs.Frame

/-! # Section 2.1: sign regions, fitting balls, opposite radii (from the shared geometry files) -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

theorem cells_are_sign_regions_proved (hn : 1 ≤ n) (u : Fin n → Vec D) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (∀ e, IsPreconnected (cell u β e)) ∧
      Set.BijOn (cell u β) {e | (cell u β e).Nonempty} (components u β) :=
  ⟨fun e => cell_preconnected hn hb hL e, cell_bijective hn hb hL⟩

theorem ball_in_cell_iff_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (e : Signs n) (x : Vec D)
    (hx : ‖x‖ = 1) (r : ℝ) (hr : 0 < r) :
    openCap x r ⊆ cell u β e ↔ ∀ i, angle x (oriented u e i) + r ≤ L - β i := by
  rw [cap_fits_iff hD hu hb hL hx hr]
  constructor
  · intro h i
    have := h.2 i
    linarith
  · intro h
    exact ⟨hx, fun i => by have := h i; linarith⟩

theorem opposite_radius_proved (u : Fin n → Vec D) (β : Fin n → ℝ) (e : Signs n) :
    radius u β (reverseSigns e) = radius u β e :=
  radius_neg_sign u β e

end TightFrameZones
