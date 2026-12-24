/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Deletion

/-! # The signed inequality for up to four spherical zones -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

/-- The two-pair inequality settles up to three walls by uniform widening.
For four walls, a violating minimum would have a positive orientation and
four ghost vertices, and deletion would contradict the three-wall case. -/
theorem four_sign_bound {d n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
    (two : TwoPairBound) (hd : 2 ≤ d) (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) :
    L ≤ total u β := by
  apply four_of_no_selected two hd hn hn4 hu hb hL
  intro v b h
  obtain ⟨w, p, hw, hp, hsum⟩ := h.positive_orientation
  have hc : Circuit w b p := ⟨hw, hp, hsum⟩
  obtain ⟨F⟩ := hc.frame
  exact F.impossible two hd

end SphericalZones.Four
