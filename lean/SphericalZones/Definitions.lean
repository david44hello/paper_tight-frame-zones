/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.All
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

/-! # Spherical zones, open complementary components, and signed angular clearances -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)

def cell (e : Signs n) : Set (Vec d) :=
  {x | ‖x‖ = 1 ∧ ∀ i, sin (β i) < ⟪oriented u e i, x⟫}

open Classical in
def liveSigns : Finset (Signs n) :=
  Finset.univ.filter (fun e => 0 < radius u β e)

/-- Count both orientations, so two antipodal pairs mean four live signs. -/
def liveCount : ℕ := (liveSigns u β).card

/-- The signed-cell form of the two-pair theorem, for use in the four-zone argument. -/
def TwoPairBound : Prop :=
  ∀ {d n : ℕ}, 2 ≤ d → 1 ≤ n → ∀ (v : Fin n → Vec d) (b : Fin n → ℝ),
    (∀ i, ‖v i‖ = 1) → (∀ i, 0 < b i) → (∀ i, b i ≤ L) →
    liveCount v b ≤ 4 → L ≤ total v b

end SphericalZones
