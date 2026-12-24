/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Bridge
public import TightFrameZones.Defs.Frame
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Section 2.1: the inradius formula `r_s = [h_s]_+` -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- For unit vectors, the angle is `π/2 - arcsin` of the inner product. -/
private lemma angle_eq_half_pi_sub_arcsin {x v : Vec D} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    angle x v = π / 2 - arcsin ⟪v, x⟫ := by
  rw [InnerProductGeometry.angle, hx, hv, mul_one, div_one, real_inner_comm,
    Real.arccos_eq_pi_div_two_sub_arcsin]

/-- One zone: `angle x (s_i u_i) + β_i + r ≤ L` iff `r ≤ arcsin ⟪s_i u_i, x⟫ - β_i`. -/
private lemma fits_one_iff {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (e : Signs n) {x : Vec D} (hx : ‖x‖ = 1) (r : ℝ) (i : Fin n) :
    angle x (oriented u e i) + β i + r ≤ L ↔ r ≤ arcsin ⟪oriented u e i, x⟫ - β i := by
  rw [angle_eq_half_pi_sub_arcsin hx (oriented_unit hu e i)]
  unfold SphericalZones.L
  constructor <;> intro h <;> linarith

/-- At a unit `x`, a ball of radius `r` fits iff `r` is at most the signed clearance. -/
private lemma fits_iff_le_clearance (hn : 1 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (e : Signs n) {x : Vec D} (hx : ‖x‖ = 1) (r : ℝ) :
    Fits u β e x r ↔ r ≤ clearance u β e x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [clearance, le_ciInf_iff (Set.finite_range _).bddBelow]
  exact ⟨fun h i => (fits_one_iff hu β e hx r i).mp (h.2 i),
    fun h => ⟨hx, fun i => (fits_one_iff hu β e hx r i).mpr (h i)⟩⟩

/-- The signed clearance is continuous: a finite minimum of continuous functions. -/
private lemma continuous_clearance (hn : 1 ≤ n) (u : Fin n → Vec D) (β : Fin n → ℝ)
    (e : Signs n) : Continuous (clearance u β e) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : Fin n → Vec D → ℝ := fun i x => arcsin ⟪oriented u e i, x⟫ - β i
  have hf : clearance u β e = fun x => Finset.univ.inf' Finset.univ_nonempty (f · x) := by
    funext x
    rw [Finset.inf'_univ_eq_ciInf]
    rfl
  rw [hf]
  exact Continuous.finset_inf'_apply _ fun i _ =>
    (Real.continuous_arcsin.comp (continuous_const.inner continuous_id)).sub continuous_const

/-- The signed clearance attains its maximum on the unit sphere. -/
private lemma exists_max_clearance (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (β : Fin n → ℝ) (e : Signs n) :
    ∃ x0 : Vec D, ‖x0‖ = 1 ∧ ∀ x : Vec D, ‖x‖ = 1 → clearance u β e x ≤ clearance u β e x0 := by
  have hne : (Metric.sphere (0 : Vec D) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  obtain ⟨x0, hx0, hmax⟩ := (isCompact_sphere (0 : Vec D) 1).exists_isMaxOn hne
    (continuous_clearance hn u β e).continuousOn
  exact ⟨x0, by simpa using hx0, fun x hx => isMaxOn_iff.mp hmax x (by simpa using hx)⟩

/-- A maximizer of the clearance realizes the supremum `h_s`. -/
private lemma maxClearance_eq {u : Fin n → Vec D} {β : Fin n → ℝ} {e : Signs n} {x0 : Vec D}
    (hx0 : ‖x0‖ = 1) (hmax : ∀ x : Vec D, ‖x‖ = 1 → clearance u β e x ≤ clearance u β e x0) :
    maxClearance u β e = clearance u β e x0 := by
  have : Nonempty {x : Vec D // ‖x‖ = 1} := ⟨⟨x0, hx0⟩⟩
  let f : {x : Vec D // ‖x‖ = 1} → ℝ := fun x => clearance u β e x
  have hbdd : BddAbove (range f) := ⟨clearance u β e x0, by rintro _ ⟨x, rfl⟩; exact hmax x x.2⟩
  exact le_antisymm (ciSup_le fun x => hmax x x.2) (le_ciSup hbdd ⟨x0, hx0⟩)

theorem inradius_formula_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (e : Signs n) :
    (∃ x : Vec D, ‖x‖ = 1 ∧ clearance u β e x = maxClearance u β e) ∧
      inradius (cell u β e) = pos (maxClearance u β e) ∧
      radius u β e = pos (maxClearance u β e) := by
  -- Attainment of `h_s` at a unit `x0`.
  obtain ⟨x0, hx0, hmax⟩ := exists_max_clearance hD hn u β e
  have hh := maxClearance_eq hx0 hmax
  -- `r_s = [h_s]_+`: every fitting radius is at most `h_s`, and `x0` fits radius `h_s`.
  have hrad : radius u β e = pos (maxClearance u β e) := by
    apply le_antisymm
    · apply radius_le_of_forall (le_max_right _ _)
      intro x r _ hfit
      rw [hh]
      exact le_max_of_le_left
        (((fits_iff_le_clearance hn hu β e hfit.1 r).mp hfit).trans (hmax x hfit.1))
    · apply max_le _ (radius_nonneg u β e)
      exact le_radius_of_fits hn ((fits_iff_le_clearance hn hu β e hx0 _).mpr hh.le)
  -- The inradius of the cell is its signed radius.
  exact ⟨⟨x0, hx0, hh.symm⟩, (inradius_eq_radius hD hu hb hL e).trans hrad, hrad⟩

end TightFrameZones
