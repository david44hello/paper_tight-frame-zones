/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.TwoPairs
public import SphericalZones.Four

/-! # The two ranges of the spherical zone inequality -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)

/-- The open cells are exactly the connected components, each with a unique sign pattern. -/
theorem cell_components (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    Set.BijOn (cell u β) {e | (cell u β e).Nonempty} (components u β) := by
  exact cell_bijective hn hb hL

/-- Positive clearances give exactly the radii of open balls fitting in a signed cell. -/
theorem cap_iff_fits (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (e : Signs n) (x : Vec d)
    (hx : ‖x‖ = 1) (r : ℝ) (hr : 0 < r) :
    openCap x r ⊆ cell u β e ↔ Fits u β e x r := by
  exact cap_fits_iff hd hu hb hL hx hr

theorem cell_radius (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (e : Signs n) :
    inradius (cell u β e) = radius u β e ∧
    (0 < radius u β e ↔ (cell u β e).Nonempty) := by
  exact ⟨inradius_eq_radius hd hu hb hL e, radius_pos_iff_cell hn hu hb hL⟩

theorem sign_bridge (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (components u β).Finite ∧ (components u β).ncard = liveCount u β ∧
    (componentBound u β ↔ L ≤ total u β) := by
  exact geometric_iff_signed hd hn hu hb hL

theorem two_pair_bound : TwoPairBound := by
  exact two_pairs_proof

theorem four_sign_bound (two : TwoPairBound) (hd : 2 ≤ d) (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) :
    L ≤ total u β := by
  exact Four.four_sign_bound u β two hd hn hn4 hu hb hL

/-- Theorem 1.1, first range. Count every component, so the lower bound is π. -/
theorem up_to_four (hd : 2 ≤ d) (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) :
    componentBound u β := by
  apply (sign_bridge u β hd hn hu (fun i => (hb i).le) hL).2.2.mpr
  exact four_sign_bound u β two_pair_bound hd hn hn4 hu hb hL

/-- Theorem 1.1, second range. At most four components means at most two antipodal pairs. -/
theorem at_most_two_pairs (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (hm : (components u β).ncard ≤ 4) : componentBound u β := by
  have bridge := sign_bridge u β hd hn hu (fun i => (hb i).le) hL
  apply bridge.2.2.mpr
  exact two_pair_bound hd hn u β hu hb hL (bridge.2.1 ▸ hm)

end SphericalZones
