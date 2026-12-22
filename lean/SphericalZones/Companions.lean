/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.TwoPairs
public import SphericalZones.Four.Three
import Mathlib.Tactic.Linarith

/-! # Consequences for a putative four-zone minimum -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

open Four

/-- In particular, no bound on the number of gaps is needed for three zones. -/
theorem three_closed (hd : 2 ≤ d) (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) :
    L ≤ total u β :=
  up_to_three_closed two_pairs_proof hd hn hn3 hu hb

variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {s : Signs 4} {r : ℝ}
  {i j k l : Fin 4}

/-- Any hypothetical strict failure yields a selected four-zone minimum. -/
theorem selection (hd : 2 ≤ d) (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (h : total u β < L) : ∃ w : Fin 4 → Vec d, ∃ c, Selected w c := by
  have he := (reduce_to_six two_pairs_proof hd hn hn4 hu hb hL h).1
  subst n
  exact selected_exists two_pairs_proof hd hu hb hL h

theorem separated (hd : 2 ≤ d) (h : Selected v b) (s : Signs 4) (hij : i ≠ j) :
    b i + b j < angle (oriented v s i) (oriented v s j) := by
  by_contra! hle
  obtain ⟨m,w,c,hn,hm,hw,hc,-,-,ht⟩ :=
    merge_pair h.unit h.pos ((width_sum_le_total v b).trans_lt h.small) hij hle
  exact h.small.not_ge ((three_closed hd hn (by omega) hw (fun i => (hc i).le)).trans ht)

/-- A contact supported on at most two walls suffices even before selecting a minimum. -/
theorem two_supported (hd : 2 ≤ d) (hu : ∀ m, ‖v m‖ = 1) (hb : ∀ m, 0 ≤ b m)
    (hr : 0 ≤ r) (ha : Contact v b s x r a) (hkl : k ≠ l) (hk : a k = 0) (hl : a l = 0) :
    L ≤ total v b :=
  two_wall_bound two_pairs_proof hd hu hb hr ha hkl hk hl

/-- The live sign has exactly three tight walls and one angular certificate. -/
theorem three_tight (hd : 2 ≤ d) (h : Circuit v b p)
    (hr : 0 < radius v b s) (hx : Fits v b s x (radius v b s)) :
    (∃! μ, Angular v b s x (radius v b s) μ) ∧
    ∃ μ k, Angular v b s x (radius v b s) μ ∧ μ k = 0 ∧
      sin (b k + radius v b s) < ⟪oriented v s k, x⟫ ∧
      ∀ i, i ≠ k → 0 < μ i ∧ ⟪oriented v s i, x⟫ = sin (b i + radius v b s) :=
  h.angular_three two_pairs_proof hd hr hx

/-- In the split with k and l on one side, l is tight if k is narrowest. -/
theorem narrow_partner_tight (hd : 2 ≤ d) (F : Four.Frame v b p)
    (q : Quad i j k l) (hki : b k ≤ b i) (hkj : b k ≤ b j) (hkl : b k ≤ b l)
    (hx : Fits v b (splitSign k l) x (radius v b (splitSign k l))) :
    ⟪oriented v (splitSign k l) l, x⟫ = sin (b l + radius v b (splitSign k l)) :=
  F.narrow_partner two_pairs_proof hd q hki hkj hkl hx

theorem narrow_slack (hd : 2 ≤ d) (F : Four.Frame v b p) (q : Quad i j k l)
    (hij : b i ≤ b j) (hjk : b j ≤ b k) (hkl : b k ≤ b l)
    (hx : Fits v b (splitSign i j) x (radius v b (splitSign i j)))
    (hy : Fits v b (splitSign i k) y (radius v b (splitSign i k))) :
    sin (b i + radius v b (splitSign i j)) < ⟪oriented v (splitSign i j) i, x⟫ ∧
    sin (b i + radius v b (splitSign i k)) < ⟪oriented v (splitSign i k) i, y⟫ :=
  F.narrow_slack_twice two_pairs_proof hd q hij hjk hkl hx hy

end SphericalZones
