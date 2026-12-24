/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Compression
public import TightFrameZones.Defs.Frame

/-! # Section 2.1: radii depend only on the Gram matrix and the widths -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

theorem radius_gram_invariant_proved {D' : ℕ} (_hD : 2 ≤ D) (_hD' : 2 ≤ D') (hn : 1 ≤ n)
    (u : Fin n → Vec D) (u' : Fin n → Vec D') (hu : ∀ i, ‖u i‖ = 1) (hu' : ∀ i, ‖u' i‖ = 1)
    (hG : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i)
    (_hL : ∀ i, β i ≤ L) (e : Signs n) :
    radius u β e = radius u' β e := by
  exact congrFun (same_gram hn hu hu' hb hG).1 e

end TightFrameZones
