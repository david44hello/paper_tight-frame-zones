/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Proofs.Reversal
import Mathlib.Tactic.Linarith

/-! # Section 2.2: how many chambers suffice (equation (3))

At a common half-width `α` every signed radius is `[H(s) - α]_+`, where `H(s)` is the radius at
zero widths. This gives the identity `Φ = nα + ∑_s [H(s) - α]_+` and the bound by any `n` sign
pairs. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ} {u : Fin n → Vec D} {e : Signs n} {x : Vec D} {α r : ℝ}

/-- A ball at common half-width `α` is a ball of radius `α` larger at zero widths. -/
theorem fits_zero_of_common (h : Fits u (common n α) e x r) :
    Fits u (fun _ => 0) e x (α + r) :=
  ⟨h.1, fun i => by
    have h1 : angle x (oriented u e i) + α + r ≤ L := h.2 i
    show angle x (oriented u e i) + 0 + (α + r) ≤ L
    linarith⟩

/-- A ball at zero widths shrinks by `α` at common half-width `α`. -/
theorem fits_common_of_zero (h : Fits u (fun _ => 0) e x r) :
    Fits u (common n α) e x (r - α) :=
  ⟨h.1, fun i => by
    have h1 : angle x (oriented u e i) + 0 + r ≤ L := h.2 i
    show angle x (oriented u e i) + α + (r - α) ≤ L
    linarith⟩

/-- §2.2: `r_s = [H(s) - α]_+` at common half-width `α ≥ 0`. -/
theorem common_width_radius_proved (hn : 1 ≤ n) (u : Fin n → Vec D) (α : ℝ) (hα : 0 ≤ α)
    (e : Signs n) :
    radius u (common n α) e = pos (chamberRadius u e - α) := by
  unfold pos chamberRadius
  apply le_antisymm
  · apply radius_le_of_forall (le_max_right _ _)
    intro x r _ hfit
    have h := le_radius_of_fits hn (fits_zero_of_common hfit)
    exact le_max_of_le_left (by linarith)
  · refine max_le ?_ (radius_nonneg _ _ _)
    by_contra hlt
    push Not at hlt
    have hlt' : radius u (common n α) e + α < radius u (fun _ => 0) e := by linarith
    have hne : ({r : ℝ | r = 0 ∨ (0 < r ∧ ∃ x : Vec D, Fits u (fun _ => 0) e x r)}).Nonempty :=
      ⟨0, Or.inl rfl⟩
    obtain ⟨s, hs, hsl⟩ := exists_lt_of_lt_csSup hne hlt'
    rcases hs with rfl | ⟨_, y, hy⟩
    · linarith [radius_nonneg u (common n α) e]
    · have h := le_radius_of_fits hn (fits_common_of_zero (α := α) hy)
      linarith

/-- Equation (3): `Φ = nα + ∑_s [H(s) - α]_+`, the sum over all sign patterns halved. -/
theorem chambers_identity_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiEq u (common n α) (n * α + (∑ e : Signs n, pos (chamberRadius u e - α)) / 2) := by
  apply phiEq_of_total_eq (β := common n α) hD hn hu (fun _ => hα) (fun _ => hαL)
  unfold total
  rw [Finset.sum_congr rfl fun e _ => common_width_radius_proved hn u α hα e]
  simp [common]

/-- Equation (3): `Φ ≥ ∑_{s ∈ T} H(s)` for at most `n` sign pairs. -/
theorem chambers_bound_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L)
    (T : Finset (Signs n)) (hT : T.card ≤ n) (hpair : PairFree T) :
    PhiAtLeast u (common n α) (∑ e ∈ T, chamberRadius u e) := by
  apply phiAtLeast_of_le_total (β := common n α) hD hn hu (fun _ => hα) (fun _ => hαL)
  refine le_trans ?_ (sum_width_add_radius_le u hα T hpair hT)
  apply Finset.sum_le_sum
  intro e _
  have h := common_width_radius_proved hn u α hα e
  change chamberRadius u e ≤ α + radius u (common n α) e
  rw [h]
  unfold pos
  have := le_max_left (chamberRadius u e - α) 0
  linarith

end TightFrameZones
