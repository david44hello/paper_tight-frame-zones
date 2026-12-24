/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Charge
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Theorem 3.1, counting each angle once: the finite algebra

The trace identity, the orthonormal columns built from a diagonal weighted sum of rank-one
matrices, eq. (7) by Cauchy–Schwarz, Bessel's row bound and the closing estimate. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped BigOperators

/-- `∑_s p_s v_s v_sᵀ = diag(D)` against a unit-diagonal `G` with `v_sᵀ G v_s = 1`. -/
theorem diag_trace_identity_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0)
    (G : Matrix κ κ ℝ) (hG1 : ∀ i, G i i = 1) (hv : ∀ s, v s ⬝ᵥ G.mulVec (v s) = 1) :
    ∑ i, D i = ∑ s, p s := by
  have hquad : ∀ s, v s ⬝ᵥ G.mulVec (v s) = ∑ i, ∑ j, G i j * (v s i * v s j) := fun s => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc ∑ i, D i = ∑ i, ∑ j, G i j * (if i = j then D i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hG1]
    _ = ∑ i, ∑ j, ∑ s, p s * (G i j * (v s i * v s j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← hdiag i j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ i, ∑ s, ∑ j, p s * (G i j * (v s i * v s j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ j, p s * (G i j * (v s i * v s j)) := Finset.sum_comm
    _ = ∑ s, p s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [← Finset.mul_sum]
        rw [← hquad s, hv s, mul_one]

/-- The diagonal entries `D_i = ∑_s p_s v_si²` are nonnegative. -/
theorem diag_nonneg_of {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0) (i : κ) :
    0 ≤ D i := by
  have h := hdiag i i
  rw [ite_eq_left rfl] at h
  rw [← h]
  exact Finset.sum_nonneg fun s _ => by rw [mul_assoc]; exact mul_nonneg (hp s) (mul_self_nonneg _)

/-- A zero diagonal entry kills the column in every row of positive weight. -/
theorem column_zero_of {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0) (s : ι) (i : κ)
    (hD : D i = 0) (hps : 0 < p s) : v s i = 0 := by
  have h := hdiag i i
  rw [ite_eq_left rfl, hD] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => by
    rw [mul_assoc]; exact mul_nonneg (hp t) (mul_self_nonneg (v t i)))).1 h s (Finset.mem_univ _)
  rw [mul_assoc] at hterm
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hps.ne')

/-- `√p_s · v_si / √D_i`, rescaled entry by entry. -/
private theorem scaled_mul {p a b x y : ℝ} (hp : 0 ≤ p) :
    (√p * a / x) * (√p * b / y) = p * a * b / (x * y) := by
  rw [div_mul_div_comm]
  congr 1
  linear_combination (a * b) * Real.mul_self_sqrt hp

/-- The contact identity on the retained columns. -/
private theorem contact_retained {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0)
    (θ : ι → κ → ℝ) (s : ι) (hc : ∑ i, |v s i| * sin (θ s i) = 1) :
    √(p s) = ∑ i : {i // 0 < D i}, |√(p s) * v s i / √(D i)| * sin (θ s i) * √(D i) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < D i)
    (fun i => √(p s) * (|v s i| * sin (θ s i)))
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < D i),
      √(p s) * (|v s i| * sin (θ s i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hDi : D i = 0 :=
      le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (diag_nonneg_of p hp v D hdiag i)
    rcases (hp s).lt_or_eq with hps | hps
    · rw [column_zero_of p hp v D hdiag s i hDi hps]
      simp
    · rw [← hps]
      simp
  have hret : ∑ i : {i // 0 < D i}, |√(p s) * v s i / √(D i)| * sin (θ s i) * √(D i) =
      ∑ i ∈ Finset.univ.filter (fun i => 0 < D i), √(p s) * (|v s i| * sin (θ s i)) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < D i)) (fun x => by simp)
      (fun a => |√(p s) * v s a / √(D a)| * sin (θ s a) * √(D a))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hD : 0 < √(D i) := Real.sqrt_pos.2 (Finset.mem_filter.mp hi).2
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hD]
    field_simp
  rw [hret]
  calc √(p s) = √(p s) * ∑ i, |v s i| * sin (θ s i) := by rw [hc, mul_one]
    _ = ∑ i, √(p s) * (|v s i| * sin (θ s i)) := by rw [Finset.mul_sum]
    _ = _ := by rw [← hsplit, hzero, add_zero]

/-- Orthonormal columns on the retained indices, zero columns elsewhere, and the contact
identity. -/
theorem orthonormal_contact_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0) :
    (∀ i j : {i // 0 < D i},
      ∑ s, (√(p s) * v s i / √(D i)) * (√(p s) * v s j / √(D j)) = if i = j then 1 else 0) ∧
    (∀ s i, D i = 0 → 0 < p s → v s i = 0) ∧
    ∀ (θ : ι → κ → ℝ) (s : ι), ∑ i, |v s i| * sin (θ s i) = 1 →
      √(p s) = ∑ i : {i // 0 < D i}, |√(p s) * v s i / √(D i)| * sin (θ s i) * √(D i) := by
  refine ⟨fun i j => ?_, column_zero_of p hp v D hdiag,
    fun θ s hc => contact_retained p hp v D hdiag θ s hc⟩
  have hsum : ∑ s, (√(p s) * v s i / √(D i)) * (√(p s) * v s j / √(D j)) =
      (∑ s, p s * v s i * v s j) / (√(D i) * √(D j)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => scaled_mul (hp s)
  rw [hsum, hdiag]
  by_cases hij : i = j
  · subst hij
    have hD := i.2
    rw [ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt hD.le, div_self hD.ne']
  · have hij' : (i : κ) ≠ j := fun h => hij (Subtype.ext h)
    simp [hij, hij']

/-- Eq. (7): `1 ≤ ∑_{s,i} O_si² sin² θ_si` over the retained columns. -/
theorem charge_lower_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0) (θ : ι → κ → ℝ)
    (hcontact : ∀ s, ∑ i, |v s i| * sin (θ s i) = 1) (htrace : ∑ i, D i = ∑ s, p s)
    (hpos : 0 < ∑ s, p s) :
    1 ≤ ∑ s, ∑ i : {i // 0 < D i}, (√(p s) * v s i / √(D i)) ^ 2 * sin (θ s i) ^ 2 := by
  have hDnn := diag_nonneg_of p hp v D hdiag
  -- the retained diagonal carries the whole trace
  have hret : ∑ i : {i // 0 < D i}, √(D i) ^ 2 = ∑ s, p s := by
    rw [← htrace, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < D i) D,
      ← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < D i)) (fun x => by simp)
        (fun a => √(D a) ^ 2)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < D i), D i = 0 :=
      Finset.sum_eq_zero fun i hi =>
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hDnn i)
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hDnn i)
  -- Cauchy–Schwarz in each row
  have hrow : ∀ s, p s ≤ (∑ s', p s') *
      ∑ i : {i // 0 < D i}, (√(p s) * v s i / √(D i)) ^ 2 * sin (θ s i) ^ 2 := by
    intro s
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : {i // 0 < D i} => |√(p s) * v s i / √(D i)| * sin (θ s i))
      (fun i : {i // 0 < D i} => √(D i))
    rw [← contact_retained p hp v D hdiag θ s (hcontact s), Real.sq_sqrt (hp s), hret] at hcs
    calc p s ≤ (∑ i : {i // 0 < D i}, (|√(p s) * v s i / √(D i)| * sin (θ s i)) ^ 2) *
          ∑ s', p s' := hcs
      _ = (∑ s', p s') *
          ∑ i : {i // 0 < D i}, (√(p s) * v s i / √(D i)) ^ 2 * sin (θ s i) ^ 2 := by
        rw [mul_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs]
  have htot : ∑ s, p s ≤ (∑ s', p s') *
      ∑ s, ∑ i : {i // 0 < D i}, (√(p s) * v s i / √(D i)) ^ 2 * sin (θ s i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => hrow s
  by_contra hlt
  push Not at hlt
  nlinarith

/-- Orthonormal columns: column sums of `O²` are one and row sums at most one (Bessel). -/
theorem orthonormal_columns_sums_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (O : ι → κ → ℝ) (horth : ∀ i j, ∑ s, O s i * O s j = if i = j then 1 else 0) :
    (∀ i, ∑ s, O s i ^ 2 = 1) ∧ ∀ s, ∑ i, O s i ^ 2 ≤ 1 := by
  refine ⟨fun i => by simpa [sq] using horth i i, fun s => ?_⟩
  -- `P = O Oᵀ` is idempotent, so `P_ss = ∑_t P_st² ≥ P_ss²`
  have key : ∑ t, (∑ i, O s i * O t i) ^ 2 = ∑ i, O s i ^ 2 := by
    calc ∑ t, (∑ i, O s i * O t i) ^ 2
        = ∑ t, ∑ i, ∑ j, O s i * O s j * (O t i * O t j) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ t, ∑ j, O s i * O s j * (O t i * O t j) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ t, O s i * O s j * (O t i * O t j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, O s i * O s j * ∑ t, O t i * O t j := by
          simp_rw [Finset.mul_sum]
      _ = ∑ i, O s i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [horth, sq]
  have hself : (∑ i, O s i * O s i) ^ 2 ≤ ∑ t, (∑ i, O s i * O t i) ^ 2 :=
    Finset.single_le_sum (f := fun t => (∑ i, O s i * O t i) ^ 2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ s)
  have hS : ∑ i, O s i * O s i = ∑ i, O s i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq (O s i)).symm
  rw [key, hS] at hself
  have h0 : 0 ≤ ∑ i, O s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- The closing estimate: `∑ O_si² sin²(β_i + r_s) ≤ sin² Φ`, and `sin² Φ < 1` for `Φ < L`. -/
theorem charge_upper_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ]
    (O : ι → κ → ℝ) (horth : ∀ i j, ∑ s, O s i * O s j = if i = j then 1 else 0)
    (β : κ → ℝ) (r : ι → ℝ) (hβ : ∀ i, 0 ≤ β i) (hr : ∀ s, 0 ≤ r s) (Φ : ℝ)
    (hsum : ∑ i, β i + ∑ s, r s ≤ Φ) (hΦ : Φ ≤ L) :
    ∑ s, ∑ i, O s i ^ 2 * sin (β i + r s) ^ 2 ≤ sin Φ ^ 2 ∧ (Φ < L → sin Φ ^ 2 < 1) := by
  obtain ⟨hcol, hrow⟩ := orthonormal_columns_sums_proved O horth
  refine ⟨charge_bound_proved (fun s i => O s i ^ 2) (fun s i => sq_nonneg _) hcol hrow β r hβ hr
    Φ hsum hΦ, fun hlt => ?_⟩
  have hΦ0 : 0 ≤ Φ := le_trans (add_nonneg (Finset.sum_nonneg fun i _ => hβ i)
    (Finset.sum_nonneg fun s _ => hr s)) hsum
  have hlt' : Φ < π / 2 := hlt
  have h1 : sin Φ < 1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl hlt'
    rwa [sin_pi_div_two] at h
  have h0 : 0 ≤ sin Φ := sin_nonneg_of_nonneg_of_le_pi hΦ0 (by linarith [pi_pos])
  nlinarith

end TightFrameZones
