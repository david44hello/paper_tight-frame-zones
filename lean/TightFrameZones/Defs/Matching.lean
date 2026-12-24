/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Basis

/-! # Matchings, the moments `A_τ(K, w)` and the average over product choices -/

@[expose] public section
noncomputable section
namespace TightFrameZones

/-- The empty matching. -/
def Matching.empty (d : ℕ) : Matching d :=
  ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

end TightFrameZones
