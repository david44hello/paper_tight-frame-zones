/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Angular
import Mathlib.Tactic.Linarith

/-! # The angular certificate of a live quadrilateral -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a μ : Fin 4 → ℝ} {e : Signs 4} {x : Vec d}

/-- The maximizing center of a live sign has a unique angular certificate.
Exactly three walls are tight and these are exactly its positive entries. -/
theorem Circuit.angular_three (h : Circuit v b p) (two : TwoPairBound) (hd : 2 ≤ d)
    (hr : 0 < radius v b e) (hx : Fits v b e x (radius v b e)) :
    (∃! μ, Angular v b e x (radius v b e) μ) ∧
    ∃ μ k, Angular v b e x (radius v b e) μ ∧ μ k = 0 ∧
      sin (b k + radius v b e) < ⟪oriented v e k, x⟫ ∧
      ∀ i, i ≠ k → 0 < μ i ∧ ⟪oriented v e i, x⟫ = sin (b i + radius v b e) := by
  have hbest : Best v b e x (radius v b e) :=
    ⟨hx, fun hf => le_radius_of_fits (by decide) hf⟩
  obtain ⟨a, ha⟩ := contact_exists (by decide) h.unit h.pos hr.le hbest
  have hc := ha.delta_cos h.toSelected hr.le
  have hs (i) : 0 < sin (b i + radius v b e) := by
    have hL := h.strict_add e i
    unfold L at hL
    exact Real.sin_pos_of_pos_of_lt_pi (add_pos (h.pos i) hr) (by linarith [Real.pi_pos])
  have hm := ha.to_angular h.unit (fun i => (h.pos i).le) hr.le hc
  constructor
  · refine ⟨_, hm, ?_⟩
    intro ν hν
    obtain ⟨a', ha', he⟩ := hν.to_contact hc hs
    rw [← he, h.unique_contact hr ha' ha]
  · obtain ⟨k, hk, hslack, htight⟩ := h.three_tight two hd hr ha
    refine ⟨_, k, hm, by simp [angularWeights, hk], hslack, fun i hi => ?_⟩
    have ht := htight i hi
    exact ⟨mul_pos (inv_pos.mpr (ha.mass_pos h.toSelected hr.le)) (mul_pos ht.1 (hc i)), ht.2⟩

/-- With positive widths sorted in increasing order the least wall cannot
be the lone tight member of its side, including ties in the ordering. -/
theorem Frame.narrow_partner {i j k l : Fin 4} (F : Frame v b p)
    (two : TwoPairBound) (hd : 2 ≤ d) (q : Quad i j k l)
    (hki : b k ≤ b i) (hkj : b k ≤ b j) (hkl : b k ≤ b l)
    (hx : Fits v b (splitSign k l) x (radius v b (splitSign k l))) :
    ⟪oriented v (splitSign k l) l, x⟫ = sin (b l + radius v b (splitSign k l)) := by
  have hr := F.base.split_live q
  have hbest : Best v b (splitSign k l) x (radius v b (splitSign k l)) :=
    ⟨hx, fun hf => le_radius_of_fits (by decide) hf⟩
  obtain ⟨a, ha⟩ := contact_exists (by decide) F.base.unit F.base.pos hr.le hbest
  apply ha.tight F.base.unit (fun i => (F.base.pos i).le) hr.le
  intro hl
  have hk := F.narrow_not_lone q hki hkj hkl ha hl
  exact (F.base.other_coeff_pos two hd hr.le ha hl q.kl).ne' hk

end SphericalZones.Four
