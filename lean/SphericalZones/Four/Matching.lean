/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A squared-sine bound for fractional matchings -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {I J : Type}

theorem sin_sq_add_super {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ L) :
    sin x ^ 2 + sin y ^ 2 ≤ sin (x + y) ^ 2 := by
  unfold L at h
  have hs : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have ht : 0 ≤ sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.pi_pos])
  have hc : 0 ≤ cos (x + y) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) h
  have he : sin (x + y) ^ 2 - (sin x ^ 2 + sin y ^ 2) =
      2 * sin x * sin y * cos (x + y) := by
    rw [Real.sin_add, Real.cos_add]
    linear_combination
      sin y ^ 2 * Real.sin_sq_add_cos_sq x + sin x ^ 2 * Real.sin_sq_add_cos_sq y
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ 2 * sin x * sin y * cos (x + y)))

theorem sin_sq_sum_le (s : Finset I) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i ≤ L) : ∑ i ∈ s, sin (q i) ^ 2 ≤ sin (∑ i ∈ s, q i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hl : ∑ j ∈ s, q j ≤ L := by linarith [hq i]
    exact (add_le_add le_rfl (ih hl)).trans
      (sin_sq_add_super (hq i) (Finset.sum_nonneg fun j _ => hq j) hs)

variable [Fintype I] [Fintype J]

theorem sin_sq_doubly_stochastic [DecidableEq I] (A : Matrix I I ℝ)
    (hA : A ∈ doublyStochastic ℝ I) (r b : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, r i + ∑ i, b i ≤ L) :
    ∑ i, ∑ j, A i j * sin (r i + b j) ^ 2 ≤ sin (∑ i, r i + ∑ j, b j) ^ 2 := by
  let cost (M : Matrix I I ℝ) := ∑ i, ∑ j, M i j * sin (r i + b j) ^ 2
  let C := sin (∑ i, r i + ∑ j, b j) ^ 2
  have hper (σ : Equiv.Perm I) : cost (σ.permMatrix ℝ) ≤ C := by
    have eq : cost (σ.permMatrix ℝ) = ∑ i, sin (r i + b (σ i)) ^ 2 := by
      simp [cost, Equiv.toPEquiv_apply, ite_mul]
    rw [eq]
    have ht : ∑ i, (r i + b (σ i)) = ∑ i, r i + ∑ i, b i := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp]
    unfold C
    rw [← ht]
    exact sin_sq_sum_le _ (fun i => r i + b (σ i)) (fun i => add_nonneg (hr i) (hb _))
      (ht.trans_le hs)
  have hconv : Convex ℝ {M | cost M ≤ C} := by
    intro M hM N hN a c ha hc hac
    change cost M ≤ C at hM
    change cost N ≤ C at hN
    change cost (a • M + c • N) ≤ C
    have he : cost (a • M + c • N) = a * cost M + c * cost N := by
      simp only [cost, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [he]
    exact (add_le_add (mul_le_mul_of_nonneg_left hM ha) (mul_le_mul_of_nonneg_left hN hc)).trans
      (by rw [← add_mul, hac, one_mul])
  have hc : A ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm I} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]
    exact hA
  exact convexHull_min (by rintro _ ⟨σ, rfl⟩; exact hper σ) hconv hc

/-- Put the transpose in the opposite block and both sets of deficits on
the diagonal. This completion also accommodates zero rows and columns. -/
def completeMatching [DecidableEq I] [DecidableEq J] (w : I → J → ℝ) :
    Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.of fun i j => match i, j with
    | .inl s, .inl t => if s = t then 1 - ∑ k, w s k else 0
    | .inl s, .inr k => w s k
    | .inr k, .inl s => w s k
    | .inr k, .inr l => if k = l then 1 - ∑ s, w s k else 0

theorem completeMatching_mem [DecidableEq I] [DecidableEq J] (w : I → J → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j ≤ 1)
    (hcol : ∀ j, ∑ i, w i j ≤ 1) :
    completeMatching w ∈ doublyStochastic ℝ (I ⊕ J) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j) <;> simp only [completeMatching, Matrix.of_apply]
    · split <;> [exact sub_nonneg.mpr (hrow _); exact le_rfl]
    · exact hw _ _
    · exact hw _ _
    · split <;> [exact sub_nonneg.mpr (hcol _); exact le_rfl]
  · rintro (i | j) <;> simp [Fintype.sum_sum_type, completeMatching]
  · rintro (i | j) <;> simp [Fintype.sum_sum_type, completeMatching]

theorem sin_sq_matching (w : I → J → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, ∑ j, w i j ≤ 1) (hcol : ∀ j, ∑ i, w i j ≤ 1)
    (r : I → ℝ) (b : J → ℝ) (hr : ∀ i, 0 ≤ r i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, r i + ∑ j, b j < L) :
    ∑ i, ∑ j, w i j * sin (r i + b j) ^ 2 < 1 := by
  classical
  let R : I ⊕ J → ℝ := Sum.elim r (fun _ => 0)
  let B : I ⊕ J → ℝ := Sum.elim (fun _ => 0) b
  let A := completeMatching w
  have hA := completeMatching_mem w hw hrow hcol
  have hR : ∀ i, 0 ≤ R i := by rintro (i | j) <;> simp [R, hr]
  have hB : ∀ i, 0 ≤ B i := by rintro (i | j) <;> simp [B, hb]
  have hsum : ∑ i, R i + ∑ j, B j < L := by
    simpa [R, B, Fintype.sum_sum_type] using hs
  have hpos : 0 ≤ ∑ i, R i + ∑ j, B j :=
    add_nonneg (Finset.sum_nonneg fun i _ => hR i) (Finset.sum_nonneg fun j _ => hB j)
  have hcos := Real.cos_pos_of_mem_Ioo
    (show ∑ i, R i + ∑ j, B j ∈ Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith [Real.pi_pos], hsum⟩)
  have hlt : sin (∑ i, R i + ∑ j, B j) ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (∑ i, R i + ∑ j, B j)]
  apply lt_of_le_of_lt _ ((sin_sq_doubly_stochastic A hA R B hR hB hsum.le).trans_lt hlt)
  have hp (i j : I ⊕ J) : 0 ≤ A i j * sin (R i + B j) ^ 2 :=
    mul_nonneg (hA.1 i j) (sq_nonneg _)
  rw [Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hp _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => hp _ _) le_rfl

end SphericalZones.Four
