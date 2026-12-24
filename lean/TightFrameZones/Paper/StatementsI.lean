/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.StepsI1
public import TightFrameZones.Paper.StatementsD

/-! # The plane example: each cell splits into at most two

In the discussion example near a plane, adding the vertical zone to the equatorial zones splits
each of their cells into at most two cells. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

/-- §7 example: every cell of the full arrangement (the `n - 1` equatorial zones of half-width
`(L - 2ε)/(n - 1)` and the vertical zone of half-width `δ`) lies in a cell of the equatorial zones
alone, and each cell of the equatorial zones contains at most two cells of the full arrangement. -/
theorem plane_cells_split (n : ℕ) (hn : 3 ≤ n) (ε δ : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L)
    (hδ : 0 < δ) (hδ' : δ < L) :
    let u : Fin n → Vec 3 := fun i => if (i : ℕ) < n - 1 then
      !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
      else !₂[0, 0, 1]
    let β : Fin n → ℝ := fun i => if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ
    let u' : Fin (n - 1) → Vec 3 := fun i =>
      !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
    let β' : Fin (n - 1) → ℝ := fun _ => (L - 2 * ε) / ((n : ℝ) - 1)
    (∀ K ∈ components u β, ∃ K' ∈ components u' β', K ⊆ K') ∧
      ∀ K' ∈ components u' β', {K ∈ components u β | K ⊆ K'}.encard ≤ 2 :=
  plane_cells_split_proved n hn ε δ hε hε' hδ hδ'

end TightFrameZones
