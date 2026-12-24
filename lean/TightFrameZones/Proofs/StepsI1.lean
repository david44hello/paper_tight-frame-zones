/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TightFrameZones.Defs.Matching
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Freeze 5 proofs (StepsI1), helper h6plane -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

section Restrict

variable {d m : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {u' : Fin m → Vec d} {β' : Fin m → ℝ}

/-- Dropping zones enlarges the uncovered set. -/
private theorem uncovered_restrict (h : m ≤ n) (hu : ∀ i, u (Fin.castLE h i) = u' i)
    (hβ : ∀ i, β (Fin.castLE h i) = β' i) : uncovered u β ⊆ uncovered u' β' := by
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  rw [← hu i, ← hβ i]
  exact hx.2 _

/-- A cell of the full arrangement lies in the cell of the restricted sign pattern. -/
private theorem cell_restrict (h : m ≤ n) (hu : ∀ i, u (Fin.castLE h i) = u' i)
    (hβ : ∀ i, β (Fin.castLE h i) = β' i) (e : Signs n) :
    cell u β e ⊆ cell u' β' (fun i => e (Fin.castLE h i)) := by
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  have hi := hx.2 (Fin.castLE h i)
  simpa only [oriented, hu, hβ] using hi

/-- Every component of the full arrangement lies in a component of the restricted one. -/
private theorem components_refine (hsub : uncovered u β ⊆ uncovered u' β') :
    ∀ K ∈ components u β, ∃ K' ∈ components u' β', K ⊆ K' := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hsub hx, rfl⟩, connectedComponentIn_mono x hsub⟩

end Restrict

/-- A sign pattern on `n` indices is its restriction to the first `n - 1`, plus its last sign. -/
private theorem signs_eq_extend {e : Signs n} {e' : Signs (n - 1)} {k : Fin n}
    (hk : (k : ℕ) = n - 1) (he : ∀ i, e (Fin.castLE (Nat.sub_le n 1) i) = e' i) :
    e = fun i : Fin n => if h : (i : ℕ) < n - 1 then e' ⟨i, h⟩ else e k := by
  funext i
  by_cases h : (i : ℕ) < n - 1
  · simp only [h, dite_true, ← he]
    rfl
  · simp only [h, dite_false]
    congr 1
    ext
    omega

/-- With `n - 1 ≥ 1` zones, each component of the first `n - 1` zones contains at most two
components of all `n` zones. -/
private theorem components_split {u : Fin n → Vec D} {β : Fin n → ℝ}
    {u' : Fin (n - 1) → Vec D} {β' : Fin (n - 1) → ℝ} (hn : 2 ≤ n)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (hb' : ∀ i, 0 ≤ β' i) (hL' : ∀ i, β' i ≤ L)
    (hu : ∀ i, u (Fin.castLE (Nat.sub_le n 1) i) = u' i)
    (hβ : ∀ i, β (Fin.castLE (Nat.sub_le n 1) i) = β' i) :
    ∀ K' ∈ components u' β', {K ∈ components u β | K ⊆ K'}.encard ≤ 2 := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨e', he'⟩ := exists_cell_of_uncovered hy
  rw [component_eq_cell (by omega) hb' hL' he']
  -- the two extensions of `e'` by a last sign
  set E : Bool → Signs n := fun b i => if h : (i : ℕ) < n - 1 then e' ⟨i, h⟩ else b with hE
  have hS : {K ∈ components u β | K ⊆ cell u' β' e'} ⊆ {cell u β (E true), cell u β (E false)} := by
    rintro _ ⟨⟨x, hx, rfl⟩, hK⟩
    obtain ⟨e, he⟩ := exists_cell_of_uncovered hx
    rw [component_eq_cell (by omega) hb hL he] at hK ⊢
    -- the restriction of `e` is `e'`, since `x` lies in both cells of the first `n - 1` zones
    have hres := cell_sign_unique hb' hL' (cell_restrict (Nat.sub_le n 1) hu hβ e he) (hK he)
    have hext := signs_eq_extend (k := ⟨n - 1, by omega⟩) rfl (congrFun hres)
    cases hlast : e ⟨n - 1, by omega⟩
    · right
      rw [Set.mem_singleton_iff, hext, hlast]
    · left
      rw [hext, hlast]
  refine (Set.encard_le_encard hS).trans ((Set.encard_insert_le _ _).trans ?_)
  rw [Set.encard_singleton]
  norm_num

theorem plane_cells_split_proved (n : ℕ) (hn : 3 ≤ n) (ε δ : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L)
    (hδ : 0 < δ) (hδ' : δ < L) :
    let u : Fin n → Vec 3 := fun i => if (i : ℕ) < n - 1 then
      !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
      else !₂[0, 0, 1]
    let β : Fin n → ℝ := fun i => if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ
    let u' : Fin (n - 1) → Vec 3 := fun i =>
      !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
    let β' : Fin (n - 1) → ℝ := fun _ => (L - 2 * ε) / ((n : ℝ) - 1)
    (∀ K ∈ components u β, ∃ K' ∈ components u' β', K ⊆ K') ∧
      ∀ K' ∈ components u' β', {K ∈ components u β | K ⊆ K'}.encard ≤ 2 := by
  intro u β u' β'
  have hn1 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the equatorial half-width lies in `[0, L]`
  have hw0 : 0 ≤ (L - 2 * ε) / ((n : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hwL : (L - 2 * ε) / ((n : ℝ) - 1) ≤ L :=
    (div_le_self (by linarith) (by linarith)).trans (by linarith)
  have hb : ∀ i, 0 ≤ β i := fun i => by
    simp only [β]
    split
    · exact hw0
    · exact hδ.le
  have hL : ∀ i, β i ≤ L := fun i => by
    simp only [β]
    split
    · exact hwL
    · exact hδ'.le
  -- the first `n - 1` zones of `u, β` are `u', β'`
  have hu : ∀ i, u (Fin.castLE (Nat.sub_le n 1) i) = u' i := fun i => by
    simp [u, u']
  have hβ : ∀ i, β (Fin.castLE (Nat.sub_le n 1) i) = β' i := fun i => by
    simp [β, β']
  refine ⟨components_refine (uncovered_restrict (Nat.sub_le n 1) hu hβ), ?_⟩
  exact components_split (by omega) hb hL (fun _ => hw0) (fun _ => hwL) hu hβ

end TightFrameZones
