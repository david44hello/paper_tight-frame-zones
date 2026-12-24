/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Cuts
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Subfamilies of poles, bases, inverse Gram norms, and volume sampling -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- `|v|_S² = v^T G_S⁻¹ v`. -/
def snormSq (u : Fin n → Vec D) (S : Finset (Fin n)) (v : Fin S.card → ℝ) : ℝ :=
  v ⬝ᵥ (gram (sub u S))⁻¹.mulVec v

end TightFrameZones
