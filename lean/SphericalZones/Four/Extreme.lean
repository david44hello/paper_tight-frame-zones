/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Selection
public import SphericalZones.Four.Midpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict extremality under width variation -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open Filter Topology

variable {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}

/-- Includes every live sign and those with zero best signed clearance. -/
def Feasible (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) : Prop :=
  ∃ x, Fits u β e x 0

def Ghost (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) : Prop :=
  Feasible u β e ∧ radius u β e = 0

theorem feasible_of_pos (hn : 1 ≤ n) (h : 0 < radius u β e) : Feasible u β e := by
  obtain ⟨x, r, hr, hf⟩ := (radius_pos_iff hn).mp h
  exact ⟨x, hf.mono hr.le⟩

theorem zero_of_infeasible (hn : 1 ≤ n) (h : ¬Feasible u β e) : radius u β e = 0 :=
  le_antisymm (not_lt.mp fun hp => h (feasible_of_pos hn hp)) (radius_nonneg _ _ _)

theorem Feasible.reverse (h : Feasible u β e) : Feasible u β (reverseSigns e) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨-x, hx.reverse⟩

theorem Ghost.reverse (h : Ghost u β e) : Ghost u β (reverseSigns e) :=
  ⟨h.1.reverse, by rw [radius_neg_sign, h.2]⟩

/-- Strict infeasibility persists under small changes of poles and widths. -/
theorem eventually_infeasible (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (h : ¬ Feasible u β e) :
    ∀ᶠ p : (Fin n → Vec d) × (Fin n → ℝ) in 𝓝 (u, β), ¬ Feasible p.1 p.2 e := by
  obtain ⟨x, r, hx⟩ := exists_best hn hu β e
  have hr : r < 0 := lt_of_not_ge fun hr => h ⟨x, hx.fit.mono hr⟩
  have small : ∀ᶠ p : (Fin n → Vec d) × (Fin n → ℝ) in 𝓝 (u, β),
      ∀ i, angle (p.1 i) (u i) + |p.2 i - β i| < -r / 2 := by
    rw [eventually_all]
    intro i
    have h0 : u i ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
    have ha : ContinuousAt (fun p : (Fin n → Vec d) × (Fin n → ℝ) =>
        angle (p.1 i) (u i)) (u, β) :=
      (continuousAt_angle (x := (u i, u i)) h0 h0).comp
        (x := (u, β)) (f := fun p : (Fin n → Vec d) × (Fin n → ℝ) => (p.1 i, u i))
        (by fun_prop)
    have hb : ContinuousAt (fun p : (Fin n → Vec d) × (Fin n → ℝ) =>
        |p.2 i - β i|) (u, β) := by fun_prop
    exact (ha.add hb).eventually (gt_mem_nhds (by simp [angle_self h0, hr]))
  filter_upwards [small] with p hp
  rintro ⟨y, hy⟩
  linarith [hx.upper (fits_perturb hy (fun i => (hp i).le))]

theorem widthSq_strict {a b c : Fin n → ℝ} (hab : ∀ i, a i + b i = 2 * c i)
    (hne : a ≠ b) : 2 * widthSq c < widthSq a + widthSq b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  unfold widthSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j _
    have h := congrArg (fun x : ℝ => x ^ 2) (hab j)
    nlinarith [sq_nonneg (a j - b j)]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    have h := congrArg (fun x : ℝ => x ^ 2) (hab i)
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]

variable {v : Fin 4 → Vec d} {a b c : Fin 4 → ℝ}

/-- At the chosen minimum, no nontrivial symmetric perturbation has the
same live signs at both ends as at the midpoint. -/
theorem Selected.rigid (h : Selected v b) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) L)
    (hc : ∀ i, c i ∈ Ioo (0 : ℝ) L) (hmid : ∀ i, a i + c i = 2 * b i)
    (hla : ∀ e, 0 < radius v a e ↔ 0 < radius v b e)
    (hlc : ∀ e, 0 < radius v c e ↔ 0 < radius v b e) : a = c := by
  have he : (fun i => (a i + c i) / 2) = b := by ext i; linarith [hmid i]
  have hrad (e : Signs 4) : radius v a e + radius v c e ≤ 2 * radius v b e := by
    by_cases hp : 0 < radius v b e
    · have h' := radius_midpoint (by decide) h.unit (fun i => (ha i).1)
        (fun i => (hc i).1) ((hla e).mpr hp) ((hlc e).mpr hp)
      rw [he] at h'
      linarith
    · linarith [le_of_not_gt (mt (hla e).mp hp), le_of_not_gt (mt (hlc e).mp hp),
        radius_nonneg v b e]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hrad e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hw := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hmid i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hw
  have ht : total v a + total v c ≤ 2 * total v b := by
    unfold total
    linarith
  have hlow (f : Fin 4 → ℝ) (hf : ∀ i, f i ∈ Ioo (0 : ℝ) L) : total v b ≤ total v f :=
    h.least v f h.unit (fun i => (hf i).1.le) (fun i => (hf i).2.le)
  have hs (f : Fin 4 → ℝ) (hf : ∀ i, f i ∈ Ioo (0 : ℝ) L) (ht : total v f ≤ total v b) :=
    h.extreme f (fun i => (hf i).1.le) (fun i => (hf i).2.le) ht
  by_contra hne
  linarith [widthSq_strict hmid hne, hs a ha (by linarith [hlow c hc]),
    hs c hc (by linarith [hlow a ha])]

end SphericalZones.Four
