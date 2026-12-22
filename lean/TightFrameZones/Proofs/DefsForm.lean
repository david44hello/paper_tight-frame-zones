/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Frame

/-! # The inner-product and numeral forms of three definitions

`TightFrame`, `PhiAtLeast` and `meanSupError` are written with coordinates and with the numeral
`((2 : ℕ) : ℝ)`, so that a standalone statement file can restate them verbatim. Each is
definitionally equal to its form with the scalar product `⟪u i, x⟫` and the numeral `2`; these
lemmas record that, and give the form most proofs use. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- `TightFrame` with the scalar product: `∑ i ⟪u i, x⟫² = (n/d) ‖x‖²` on the span. -/
theorem tightFrame_iff_inner (u : Fin n → Vec D) :
    TightFrame u ↔ ∀ x ∈ Submodule.span ℝ (Set.range u),
      ∑ i, ⟪u i, x⟫ ^ 2 = ((n : ℝ) / (poleRank u : ℝ)) * ‖x‖ ^ 2 :=
  Iff.rfl

/-- The tight-frame identity at a point of the span, in scalar-product form. -/
theorem TightFrame.inner_sq {u : Fin n → Vec D} (htf : TightFrame u) {x : Vec D}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) :
    ∑ i, ⟪u i, x⟫ ^ 2 = ((n : ℝ) / (poleRank u : ℝ)) * ‖x‖ ^ 2 :=
  (tightFrame_iff_inner u).1 htf x hx

/-- `PhiAtLeast` with the numeral `2`. -/
theorem phiAtLeast_iff_two (u : Fin n → Vec D) (β : Fin n → ℝ) (c : ℝ) :
    PhiAtLeast u β c ↔ (components u β).Finite ∧
      ∀ C : Finset (Set (Vec D)), (C : Set (Set (Vec D))) = components u β →
        c ≤ (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 :=
  Iff.rfl

/-- `meanSupError` with the numeral `2`. -/
theorem meanSupError_eq_two_pow (u : Fin n → Vec D) :
    meanSupError u = (∑ e : Signs n, supNorm ((kernelProjection u).mulVec (signVec e))) / 2 ^ n :=
  rfl

end TightFrameZones
