/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Tight frames, pole rank, excess, and the zone functional at a common half-width

The definitions of the compared statements are in `Defs/All.lean`: zones, components, inradii and
signed radii (namespace `SphericalZones`) and tight frames, `PhiAtLeast` and the frame operator.
This file adds the notions that only the supporting theorems and the proofs use. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- `Φ = c`, in the same reading as `PhiAtLeast`. -/
def PhiEq (u : Fin n → Vec D) (β : Fin n → ℝ) (c : ℝ) : Prop :=
  (components u β).Finite ∧
    ∀ C : Finset (Set (Vec D)), (C : Set (Set (Vec D))) = components u β →
      (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 = c

/-- A set of sign patterns containing no antipodal pair: it names distinct sign pairs `{s,-s}`. -/
def PairFree (T : Finset (Signs n)) : Prop :=
  ∀ e ∈ T, reverseSigns e ∉ T

/-- `H(s)`: the radius of sign pattern `s` at zero widths (zero for an absent chamber). -/
def chamberRadius (u : Fin n → Vec D) (e : Signs n) : ℝ :=
  radius u (fun _ => 0) e

/-- The sum of the `n` largest values of `H(s)` over sign pairs. -/
def topChamberSum (u : Fin n → Vec D) : ℝ :=
  sSup {S : ℝ | ∃ T : Finset (Signs n), T.card = n ∧ PairFree T ∧
    S = ∑ e ∈ T, chamberRadius u e}

/-- The signed clearance at `x`: `min_i (arcsin (s_i u_i^T x) - β_i)`. -/
def clearance (u : Fin n → Vec D) (β : Fin n → ℝ) (e : Signs n) (x : Vec D) : ℝ :=
  ⨅ i, (arcsin ⟪oriented u e i, x⟫ - β i)

/-- `h_s`: the supremum of the signed clearance over the unit sphere. -/
def maxClearance (u : Fin n → Vec D) (β : Fin n → ℝ) (e : Signs n) : ℝ :=
  ⨆ x : {x : Vec D // ‖x‖ = 1}, clearance u β e x

/-- For a tight frame, the complementary projection `P = I - (d/n) U^T U`. -/
def tightComplement (u : Fin n → Vec D) : Matrix (Fin n) (Fin n) ℝ :=
  1 - ((poleRank u : ℝ) / n) • gram u

end TightFrameZones
