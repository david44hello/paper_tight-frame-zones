/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TightFrameZones.Proofs.Volume

/-! # Equation (21): the adjugate sum

The algebra (Cauchy–Binet, Cramer's rule and the row-by-row evaluation of the adjugate sum) is in
`Proofs/Volume.lean`, namespace `VolumeSampling`. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

theorem minor_identity_proved {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) (x : Fin m → ℝ) :
    ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) =
      (frameMatrix V).det * (x ⬝ᵥ (kernelK V).mulVec x) ∧
      ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        0 ≤ sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) :=
  ⟨VolumeSampling.adjugate_form_sum V
      (isUnit_iff_ne_zero.2 (VolumeSampling.frame_det_ne_zero_of_span hspan)) x,
    fun _ hS => VolumeSampling.adjugate_form_nonneg V x (Finset.mem_powersetCard.1 hS).2⟩

end TightFrameZones
