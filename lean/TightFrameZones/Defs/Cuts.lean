/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Frame

/-! # Zones, the regular simplex, first failures, minimizers, and cuts of an inscribed ball -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- The poles have the Gram matrix of a centered regular simplex: off-diagonal `-1/(n-1)`. -/
def RegularSimplex (u : Fin n → Vec D) : Prop :=
  ∀ i j, i ≠ j → ⟪u i, u j⟫ = -1 / ((n : ℝ) - 1)

end TightFrameZones
