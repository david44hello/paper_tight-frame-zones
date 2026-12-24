/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Matching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orthogonal columns and the signed contact equations

The squared entries of a column-normalized array are a fractional matching.
Zero-weight rows and zero columns can stay in the array.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {I J : Type} [Fintype I]

variable {p : I → ℝ} {a : I → J → ℝ}

def columnMass (p : I → ℝ) (a : I → J → ℝ) (i : J) :=
  ∑ s, p s * a s i ^ 2

def columnWeight (p : I → ℝ) (a : I → J → ℝ) (s : I) (i : J) :=
  p s * a s i ^ 2 / columnMass p a i

theorem columnMass_nonneg (hp : ∀ s, 0 ≤ p s) (a : I → J → ℝ) (i : J) :
    0 ≤ columnMass p a i :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (sq_nonneg _)

theorem columnWeight_nonneg (hp : ∀ s, 0 ≤ p s) (a : I → J → ℝ) (s : I) (i : J) :
    0 ≤ columnWeight p a s i :=
  div_nonneg (mul_nonneg (hp s) (sq_nonneg _)) (columnMass_nonneg hp a i)

theorem columnWeight_col (p : I → ℝ) (a : I → J → ℝ) (i : J) :
    ∑ s, columnWeight p a s i ≤ 1 := by
  unfold columnWeight
  rw [← Finset.sum_div]
  change columnMass p a i / columnMass p a i ≤ 1
  by_cases h : columnMass p a i = 0
  · simp [h]
  · rw [div_self h]

variable [Fintype J]

/-- Orthogonality removes the mixed terms in a weighted sum of squares. -/
theorem column_energy (orth : ∀ i j, i ≠ j → ∑ s, p s * a s i * a s j = 0)
    (c : J → ℝ) :
    ∑ s, p s * (∑ i, c i * a s i) ^ 2 = ∑ i, c i ^ 2 * columnMass p a i := by
  classical
  calc
    _ = ∑ s, ∑ i, ∑ j, c i * c j * (p s * a s i * a s j) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · simp only [columnMass, sq, mul_assoc]
      · intro j _ hji
        rw [orth i j hji.symm, mul_zero]
      · simp

theorem columnWeight_row (hp : ∀ s, 0 ≤ p s)
    (orth : ∀ i j, i ≠ j → ∑ s, p s * a s i * a s j = 0) (t : I) :
    ∑ i, columnWeight p a t i ≤ 1 := by
  let c := fun i => a t i / columnMass p a i
  let k := ∑ i, c i * a t i
  have he : ∑ i, c i ^ 2 * columnMass p a i = k := by
    apply Finset.sum_congr rfl
    intro i _
    unfold c
    by_cases h : columnMass p a i = 0
    · simp [h]
    · field_simp
  have hle : p t * k ^ 2 ≤ k := by
    calc
      _ ≤ ∑ s, p s * (∑ i, c i * a s i) ^ 2 :=
        Finset.single_le_sum (f := fun s => p s * (∑ i, c i * a s i) ^ 2)
          (fun s _ => mul_nonneg (hp s) (sq_nonneg _)) (Finset.mem_univ t)
      _ = k := (column_energy orth c).trans he
  have hw : ∑ i, columnWeight p a t i = p t * k := by
    unfold k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold columnWeight c
    ring
  rw [hw]
  nlinarith [mul_le_mul_of_nonneg_left hle (hp t), sq_nonneg (p t * k - 1)]

omit [Fintype J] in
/-- Completing a square handles the row normalization without dividing by
a coefficient of an inactive column. -/
theorem columnWeight_estimate (hp : ∀ s, 0 ≤ p s) (a : I → J → ℝ)
    (s : I) (i : J) (q : ℝ) :
    2 * p s * (|a s i| * q) ≤
      p s * columnMass p a i + columnWeight p a s i * q ^ 2 := by
  have hD := columnMass_nonneg hp a i
  unfold columnWeight
  rcases hD.eq_or_lt with h | h
  · have hle : p s * a s i ^ 2 ≤ columnMass p a i :=
      Finset.single_le_sum (f := fun t => p t * a t i ^ 2)
        (fun t _ => mul_nonneg (hp t) (sq_nonneg _)) (Finset.mem_univ s)
    have he := le_antisymm (hle.trans_eq h.symm) (mul_nonneg (hp s) (sq_nonneg _))
    rcases mul_eq_zero.mp he with hs | ha
    · simp [hs]
    · simp [sq_eq_zero_iff.mp ha, ← h]
  · have hsq := mul_nonneg (hp s) (sq_nonneg (columnMass p a i - |a s i| * q))
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ h]
    rw [show a s i ^ 2 = |a s i| ^ 2 from (sq_abs _).symm]
    linarith

theorem no_orthogonal_contacts (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (orth : ∀ i j, i ≠ j → ∑ s, p s * a s i * a s j = 0)
    (mass : ∑ i, columnMass p a i ≤ 1)
    (r : I → ℝ) (b : J → ℝ) (hr : ∀ i, 0 ≤ r i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, r i + ∑ j, b j < L)
    (contact : ∀ s, ∑ i, |a s i| * sin (r s + b i) = 1) : False := by
  have hlt := sin_sq_matching _ (columnWeight_nonneg hp a)
    (columnWeight_row hp orth) (columnWeight_col p a) r b hr hb hs
  have hle (s : I) : p s ≤ ∑ i, columnWeight p a s i * sin (r s + b i) ^ 2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => columnWeight_estimate hp a s i (sin (r s + b i)))
    rw [← Finset.mul_sum, contact s, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    linarith [mul_le_mul_of_nonneg_left mass (hp s)]
  exact hlt.not_ge (hp1 ▸ Finset.sum_le_sum (s := Finset.univ) (fun s _ => hle s))

end SphericalZones.Four
