/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TightFrameZones.Defs.Matching
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TightFrameZones.Proofs.Lune
import TightFrameZones.Proofs.Examples6
import TightFrameZones.Proofs.VolumeBound
import TightFrameZones.Proofs.CensusB
import TightFrameZones.Proofs.Plane
import TightFrameZones.Proofs.Simplex
import TightFrameZones.Proofs.Chambers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Freeze 5 proofs (StepsH1), helper h5easy -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

theorem figure_1_improves_quarter_proved (q d₀ : ℕ)
    (hq : (q, d₀) ∈ ({(2, 8), (3, 10), (4, 13), (5, 15), (6, 17)} : Finset (ℕ × ℕ)))
    (d : ℕ) (hd : 9 ≤ d) (hquarter : 4 * (d + q) ≤ 5 * d) :
    d₀ < d := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem le_arcsin_self_proved (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ arcsin x := by
  -- `x = sin (arcsin x) ≤ arcsin x`, since `arcsin x ≥ 0`
  have h0 : 0 ≤ arcsin x := arcsin_nonneg.mpr hx
  calc x = sin (arcsin x) := (sin_arcsin (by linarith) hx1).symm
    _ ≤ arcsin x := sin_le h0

theorem clearance_eq_cap_distance_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (e : Signs n) (x : Vec D) (hx : ‖x‖ = 1) (i : Fin n) :
    arcsin ⟪oriented u e i, x⟫ - β i = L - β i - angle x (oriented u e i) := by
  -- both vectors are unit, so the angle is `arccos ⟪x, v⟫ = π/2 - arcsin ⟪x, v⟫`
  have ho : ‖oriented u e i‖ = 1 := oriented_unit hu e i
  rw [InnerProductGeometry.angle, hx, ho, one_mul, div_one, real_inner_comm,
    arccos_eq_pi_div_two_sub_arcsin]
  unfold L
  ring

/-- Shifting a bounded-below family shifts its infimum. -/
private lemma h1_iInf_sub {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : BddBelow (range f))
    (a : ℝ) : ⨅ i, (f i - a) = (⨅ i, f i) - a := by
  have h := (OrderIso.addRight (-a)).map_ciInf hf
  simpa [sub_eq_add_neg] using h.symm

/-- Shifting a bounded-above family shifts its supremum. -/
private lemma h1_iSup_sub {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : BddAbove (range f))
    (a : ℝ) : ⨆ i, (f i - a) = (⨆ i, f i) - a := by
  have h := (OrderIso.addRight (-a)).map_ciSup hf
  simpa [sub_eq_add_neg] using h.symm

/-- The clearance is at most each of its terms. -/
private lemma h1_clearance_le (u : Fin n → Vec D) (β : Fin n → ℝ) (e : Signs n) (x : Vec D)
    (i : Fin n) : clearance u β e x ≤ arcsin ⟪oriented u e i, x⟫ - β i :=
  ciInf_le (Set.finite_range fun j => arcsin ⟪oriented u e j, x⟫ - β j).bddBelow i

theorem clearance_common_shift_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (α : ℝ)
    (e : Signs n) :
    (∀ x : Vec D, clearance u (common n α) e x = clearance u (fun _ => 0) e x - α) ∧
      maxClearance u (common n α) e = maxClearance u (fun _ => 0) e - α := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the infimum over the finite index set commutes with the shift
  have hcl : ∀ x : Vec D, clearance u (common n α) e x = clearance u (fun _ => 0) e x - α := by
    intro x
    have h := h1_iInf_sub (fun i => arcsin ⟪oriented u e i, x⟫)
      (Set.finite_range fun i => arcsin ⟪oriented u e i, x⟫).bddBelow α
    unfold clearance common
    simp only [sub_zero]
    exact h
  refine ⟨hcl, ?_⟩
  -- the sphere is nonempty and the clearance is at most `π/2`
  have hsph : Nonempty {x : Vec D // ‖x‖ = 1} :=
    ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin D) (1 : ℝ), by simp⟩⟩
  have hbdd : BddAbove (range fun x : {x : Vec D // ‖x‖ = 1} =>
      clearance u (fun _ => 0) e x.1) := by
    refine ⟨π / 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h0 : clearance u (fun _ => 0) e x.1 ≤ arcsin ⟪oriented u e ⟨0, hn⟩, x.1⟫ - 0 :=
      h1_clearance_le u (fun _ => 0) e x.1 ⟨0, hn⟩
    have h1 := arcsin_le_pi_div_two ⟪oriented u e ⟨0, hn⟩, x.1⟫
    show clearance u (fun _ => 0) e x.1 ≤ π / 2
    linarith
  have h := h1_iSup_sub (fun x : {x : Vec D // ‖x‖ = 1} => clearance u (fun _ => 0) e x.1) hbdd α
  unfold maxClearance
  simp only [hcl]
  exact h

/-- `4 m³ ≤ (2^m)²` for `m ≥ 4` (as in `Proofs/ProjWitness.lean`). -/
private theorem h1_four_mul_cube_le {m : ℕ} (hm : 4 ≤ m) : 4 * m ^ 3 ≤ (2 ^ m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k, mul_pow]
    nlinarith

theorem two_pow_ge_rpow_proved (m : ℕ) (hm : 4 ≤ m) :
    (m : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 ^ (m - 1) := by
  have h4 : 4 * (m : ℝ) ^ 3 ≤ ((2 : ℝ) ^ m) ^ 2 := by exact_mod_cast h1_four_mul_cube_le hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- square both sides: `(m^(3/2))² = m³` and `(2^m)² = 4 (2^(m-1))²`
  have hsq : ((m : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (m : ℝ) ^ 3 := by
    rw [sq, ← Real.rpow_add hm0, show (3 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [hsq]
  rw [h2] at h4
  nlinarith

theorem weighted_angle_mem_proved {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s ≤ 1) (hr : ∀ s, 0 ≤ r s) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L)
    (hαr : ∀ s, α + r s ≤ L) :
    0 ≤ α + ∑ s, w s * r s ∧ α + ∑ s, w s * r s ≤ L := by
  constructor
  · have : 0 ≤ ∑ s, w s * r s := Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (hr s)
    linarith
  · -- `∑ w r ≤ (∑ w)(L - α) ≤ L - α`
    have h1 : ∑ s, w s * r s ≤ ∑ s, w s * (L - α) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith [hαr s]) (hw s)
    rw [← Finset.sum_mul] at h1
    have h2 : (∑ s, w s) * (L - α) ≤ 1 * (L - α) :=
      mul_le_mul_of_nonneg_right hw1 (by linarith)
    linarith

theorem cosh_le_exp_half_sq'_proved (v : ℝ) : Real.cosh v ≤ Real.exp (v ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq v

theorem cos_or_sin_ge_proved (γ φ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ π / 2) :
    sin (γ / 2) ≤ |cos φ| ∨ cos (γ / 2) ≤ |sin φ| := by
  -- otherwise `cos² φ + sin² φ < sin² (γ/2) + cos² (γ/2) = 1`
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨h1, h2⟩ := h
  have hs0 : 0 ≤ sin (γ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hγ]) (by linarith [hγ', pi_pos])
  have ha := abs_nonneg (cos φ)
  have hb := abs_nonneg (sin φ)
  have e1 : |cos φ| ^ 2 = cos φ ^ 2 := sq_abs _
  have e2 : |sin φ| ^ 2 = sin φ ^ 2 := sq_abs _
  have s1 := sin_sq_add_cos_sq φ
  have s2 := sin_sq_add_cos_sq (γ / 2)
  nlinarith

/-- `tan x < 2x` on `(0, π/4]` (as in `Proofs/Centers.lean`). -/
private lemma h1_tan_lt_two_mul (x : ℝ) (hx : 0 < x) (hx' : x ≤ π / 4) : tan x < 2 * x := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hx1 : x ≤ 1 := by linarith [pi_le_four]
  rw [tan_eq_sin_div_cos, div_lt_iff₀ hc]
  nlinarith [sin_lt hx, mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := x)) hx.le,
    mul_nonneg hx.le (mul_nonneg (sub_nonneg.2 hx1) (add_pos one_pos hx).le)]

/-- The half-angle formula `(1 - sin β) / cos β = tan ((L - β) / 2)` (as in `Centers.lean`). -/
private lemma h1_half_angle {b : ℝ} (h0 : 0 ≤ b) (h1 : b < L) :
    (1 - sin b) / cos b = tan ((L - b) / 2) := by
  have hLpi : L = π / 2 := rfl
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (L - b) / 2 := ⟨_, rfl⟩
  rw [← hθ]
  have hb : b = π / 2 - 2 * θ := by rw [hθ, hLpi]; ring
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [hb, sin_pi_div_two_sub, cos_pi_div_two_sub, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos,
    div_eq_div_iff (mul_pos (mul_pos two_pos hs) hc).ne' hc.ne']
  linear_combination (-2 * cos θ) * sin_sq_add_cos_sq θ

theorem half_angle_tan_proved (b : ℝ) (h0 : 0 ≤ b) (h1 : b < L) :
    (1 - sin b) / cos b = tan ((L - b) / 2) ∧ tan ((L - b) / 2) < L - b := by
  refine ⟨h1_half_angle h0 h1, ?_⟩
  have hLpi : L = π / 2 := rfl
  -- `(L - b)/2 ∈ (0, π/4]`
  have h := h1_tan_lt_two_mul ((L - b) / 2) (by linarith) (by rw [hLpi]; linarith)
  linarith

/-! ### Sums over sign patterns (as in `Proofs/ProjWitness.lean`) -/

private theorem h1_signVec_mul_self {d : ℕ} (e : Signs d) (i : Fin d) :
    signVec e i * signVec e i = 1 := by
  unfold signVec
  split <;> norm_num

/-- Flip the sign at `i`. -/
private def h1_flipAt {d : ℕ} (i : Fin d) (e : Signs d) : Signs d := Function.update e i (!e i)

private theorem h1_flipAt_involutive {d : ℕ} (i : Fin d) : Function.Involutive (h1_flipAt i) := by
  intro e
  funext k
  by_cases h : k = i
  · subst h
    simp [h1_flipAt]
  · simp [h1_flipAt, h]

private theorem h1_signVec_flipAt_self {d : ℕ} (i : Fin d) (e : Signs d) :
    signVec (h1_flipAt i e) i = -signVec e i := by
  unfold signVec h1_flipAt
  cases e i <;> simp

private theorem h1_signVec_flipAt_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) (e : Signs d) :
    signVec (h1_flipAt i e) j = signVec e j := by
  simp [signVec, h1_flipAt, h]

/-- `∑_s s_i s_j = 2^d δ_ij`. -/
private theorem h1_sum_signs_mul {d : ℕ} (i j : Fin d) :
    ∑ e : Signs d, signVec e i * signVec e j = if i = j then 2 ^ d else 0 := by
  split_ifs with h
  · subst h
    simp [h1_signVec_mul_self, Signs]
  · have hflip : ∑ e : Signs d, signVec e i * signVec e j =
        ∑ e : Signs d, signVec (h1_flipAt i e) i * signVec (h1_flipAt i e) j :=
      (Equiv.sum_comp ((h1_flipAt_involutive i).toPerm _) _).symm
    have hneg : ∑ e : Signs d, signVec (h1_flipAt i e) i * signVec (h1_flipAt i e) j =
        -∑ e : Signs d, signVec e i * signVec e j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [h1_signVec_flipAt_self, h1_signVec_flipAt_ne (Ne.symm h)]
      ring
    linarith

theorem quadratic_mean_trace_proved {d : ℕ} (v : Fin d → Vec D) :
    (∑ s : Signs d, signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)) / 2 ^ d = (gram v)⁻¹.trace := by
  set K := (gram v)⁻¹
  -- move the sum over signs inside and use `∑_s s_i s_j = 2^d δ_ij`
  have hsum : ∑ s : Signs d, signVec s ⬝ᵥ K.mulVec (signVec s) =
      ∑ i, ∑ j, K i j * ∑ s : Signs d, signVec s i * signVec s j := by
    calc ∑ s : Signs d, signVec s ⬝ᵥ K.mulVec (signVec s)
        = ∑ s : Signs d, ∑ i, ∑ j, K i j * (signVec s i * signVec s j) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, ∑ s : Signs d, K i j * (signVec s i * signVec s j) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
      _ = _ := by simp only [Finset.mul_sum]
  rw [hsum]
  simp only [h1_sum_signs_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [← Finset.sum_mul, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]
  rfl

/-- For each edge, the signs `±1` of the product choices sum to zero. -/
private lemma h1_sum_tau_sign {d : ℕ} (M : Matching d) (e : M.edges) :
    ∑ τ : M.edges → Bool, (if τ e then (1 : ℝ) else -1) = 0 := by
  let flip : (M.edges → Bool) → (M.edges → Bool) := fun τ => Function.update τ e (!τ e)
  have hinv : Function.Involutive flip := by
    intro τ
    funext k
    by_cases h : k = e
    · subst h
      simp [flip]
    · simp [flip, h]
  have h1 : ∑ τ : M.edges → Bool, (if τ e then (1 : ℝ) else -1) =
      ∑ τ : M.edges → Bool, (if flip τ e then (1 : ℝ) else -1) :=
    (Equiv.sum_comp hinv.toPerm _).symm
  have h2 : ∑ τ : M.edges → Bool, (if flip τ e then (1 : ℝ) else -1) =
      -∑ τ : M.edges → Bool, (if τ e then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [flip, Function.update_self]
    cases τ e <;> norm_num
  linarith

theorem moment_avg_trace_proved {d : ℕ} (M : Matching d) (K : Matrix (Fin d) (Fin d) ℝ) :
    avgTau M (fun τ => moment M τ K 1) = K.trace := by
  unfold avgTau moment
  simp only [Pi.one_apply, one_pow, mul_one]
  -- the edge terms average to zero
  have hoff : ∑ τ : M.edges → Bool,
      2 * ∑ e : M.edges, (if τ e then (1 : ℝ) else -1) * K e.1.1 e.1.2 = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, h1_sum_tau_sign, zero_mul, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_add_distrib, hoff, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (M.edges → Bool) : ℝ) = 2 ^ M.edges.card := by simp
  rw [hcard, mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem farc_32_5_proved : Real.sqrt (5 / 32) < farc (32 / 5) ∧ 0.39 < Real.sqrt (5 / 32) := by
  have hpow : (32 / 5 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (5 / 32) := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    norm_num
  have hpos : 0 < Real.sqrt (5 / 32) := Real.sqrt_pos.mpr (by norm_num)
  have hle1 : Real.sqrt (5 / 32) ≤ 1 :=
    calc Real.sqrt (5 / 32) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
      _ = 1 := Real.sqrt_one
  refine ⟨?_, ?_⟩
  · -- `y = sin (arcsin y) < arcsin y` for `y > 0`
    unfold farc
    rw [hpow]
    have harc : 0 < arcsin (Real.sqrt (5 / 32)) := arcsin_pos.mpr hpos
    calc Real.sqrt (5 / 32) = sin (arcsin (Real.sqrt (5 / 32))) :=
          (sin_arcsin (by linarith) hle1).symm
      _ < arcsin (Real.sqrt (5 / 32)) := sin_lt harc
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num

theorem farc_deriv_proved (t : ℝ) (ht : 1 < t) :
    HasDerivAt farc (-1 / (2 * t * Real.sqrt (t - 1))) t ∧
      -1 / (2 * t * Real.sqrt (t - 1)) < 0 ∧
      StrictMonoOn (fun t : ℝ => -1 / (2 * t * Real.sqrt (t - 1))) (Ioi 1) := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs1 : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr (by linarith)
  -- `t^(-1/2) = (√t)⁻¹ ∈ (0, 1)` and `t^(-1/2 - 1) = (√t)⁻¹ / t`
  have hy : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht0.le]
  have hy1 : 1 < Real.sqrt t := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hylt : (Real.sqrt t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
  have hypos : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr hs
  have hpow : t ^ (-(1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ / t := by
    rw [Real.rpow_sub ht0, Real.rpow_one, hy]
  have hroot : Real.sqrt (1 - ((Real.sqrt t)⁻¹) ^ 2) = Real.sqrt (t - 1) / Real.sqrt t := by
    rw [inv_pow, Real.sq_sqrt ht0.le, ← Real.sqrt_div' _ ht0.le]
    congr 1
    field_simp
  -- the chain rule for `arcsin ∘ t^(-1/2)`
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1))
      t := Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have h2 := (Real.hasDerivAt_arcsin (x := t ^ (-(1 / 2 : ℝ))) (by rw [hy]; linarith)
    (by rw [hy]; exact hylt.ne)).comp t h1
  have hfarc : farc = arcsin ∘ fun t : ℝ => t ^ (-(1 / 2 : ℝ)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hfarc]
    convert h2 using 1
    rw [hy, hpow, hroot]
    field_simp
  · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · -- `t ↦ 2 t √(t - 1)` is positive and strictly increasing on `(1, ∞)`
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    have hsa : 0 < Real.sqrt (a - 1) := Real.sqrt_pos.mpr (by linarith)
    have hsab : Real.sqrt (a - 1) ≤ Real.sqrt (b - 1) := Real.sqrt_le_sqrt (by linarith)
    have hprod : 2 * a * Real.sqrt (a - 1) < 2 * b * Real.sqrt (b - 1) := by nlinarith
    have hpos : 0 < 2 * a * Real.sqrt (a - 1) := by positivity
    simp only [neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt hpos hprod

private lemma h1_inradius_nonneg (K : Set (Vec D)) : 0 ≤ inradius K := by
  apply Real.sSup_nonneg
  rintro r (hr | hr)
  · exact hr.ge
  · exact hr.1.le

theorem lune_cell_lt_proved (u : Fin n → Vec D) (β : Fin n → ℝ) (hff : FirstFailure u β)
    (a b : Fin n) (hab : a ≠ b) (K : Set (Vec D)) (hK : K ∈ components u β)
    (hKW : K ⊆ lune u β a b) :
    inradius K < (angle (u a) (-u b) - β a - β b) / 2 := by
  obtain ⟨hfin, hprop⟩ := proposition_3_2_proved u β hff a b hab
  have hfinW : {K ∈ components u β | K ⊆ lune u β a b}.Finite := hfin.subset fun K hK => hK.1
  have hC0 : ((hfin.toFinset : Finset (Set (Vec D))) : Set (Set (Vec D))) = components u β :=
    hfin.coe_toFinset
  -- a first failure has `Φ < L`
  have hphi : (∑ i, β i) + (∑ K ∈ hfin.toFinset, inradius K) / 2 < L := by
    by_contra hge
    rw [not_lt] at hge
    apply hff.2.2.2.2.1
    refine ⟨hfin, fun C hC => ?_⟩
    have hCeq : C = hfin.toFinset := Finset.coe_injective (hC.trans hC0.symm)
    rw [hCeq]
    unfold L at hge
    linarith
  -- `K` is one of the components inside the lune, so its inradius is at most their sum
  have hmem : K ∈ hfinW.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hK, hKW⟩
  have hle : inradius K ≤ ∑ K' ∈ hfinW.toFinset, inradius K' :=
    Finset.single_le_sum (fun K' _ => h1_inradius_nonneg K') hmem
  obtain ⟨-, hY⟩ := hprop hfin.toFinset hfinW.toFinset hC0 hfinW.coe_toFinset
  linarith

theorem five_poles_op_norm_proved (u : Fin 5 → Vec 4) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (α : ℝ) (hα : 0 < α) (hα' : α ≤ 0.092)
    (hviol : ¬ componentBound u (common 5 α)) :
    ∃ x : Fin 4 → ℝ, ∑ k, x k ^ 2 = 1 ∧
      0.4445 < Real.sqrt (∑ k, ((frameMatrix u - (5 / 4 : ℝ) • 1).mulVec x k) ^ 2) := by
  obtain ⟨-, -, -, x, hx, hgt⟩ :=
    five_poles_rank_four_of plain_bound_proved u hu hspan α hα hα' hviol
  refine ⟨x, hx, lt_of_lt_of_le hgt (Real.abs_le_sqrt ?_)⟩
  -- Cauchy-Schwarz: `(x · A x)² ≤ ‖x‖² ‖A x‖² = ‖A x‖²`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x
    ((frameMatrix u - (5 / 4 : ℝ) • 1).mulVec x)
  rw [hx, one_mul] at hcs
  exact hcs

theorem plane_weighted_limit_proved (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) :
    Tendsto (fun δ : ℝ => frameMatrix (fun i : Fin n =>
        (if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ) •
        (if (i : ℕ) < n - 1 then
          !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
        else !₂[0, 0, 1])))
      (𝓝 0)
      (𝓝 (Matrix.diagonal ![((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2,
        ((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2, 0])) := by
  -- the frame matrix is `diag(a, a, δ²)`, continuous in `δ`
  simp only [plane_weighted_proved n hn ε]
  set a := ((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2
  have hcont : Continuous fun δ : ℝ => Matrix.diagonal ![a, a, δ ^ 2] :=
    Continuous.matrix_diagonal (by fun_prop)
  simpa using hcont.tendsto 0

theorem plane_no_sigma_bound_proved (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc : 0 < c) :
    ∃ ε δ : ℝ, 0 < ε ∧ 2 * ε < L ∧ 0 < δ ∧ δ < (L - 2 * ε) / ((n : ℝ) - 1) ∧
      let u : Fin n → Vec 3 := fun i => if (i : ℕ) < n - 1 then
        !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
        else !₂[0, 0, 1]
      let β : Fin n → ℝ := fun i => if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ
      (components u β).Finite ∧
        ∀ C : Finset (Set (Vec 3)), (C : Set (Set (Vec 3))) = components u β →
          (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 - L < c * lamMin (frameMatrix u) := by
  have hL : 0 < L := by unfold L; positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- small `ε ≤ c/4` and `δ ≤ c/4`, so that `Φ - L ≤ 2ε + δ < c = c λ_min`
  obtain ⟨ε, hε0, hεc, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ c / 4 ∧ ε ≤ L / 4 :=
    ⟨min (c / 4) (L / 4), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  have hw : 0 < (L - 2 * ε) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨δ, hδ0, hδc, hδw⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ c / 4 ∧
      δ ≤ (L - 2 * ε) / ((n : ℝ) - 1) / 2 :=
    ⟨min (c / 4) ((L - 2 * ε) / ((n : ℝ) - 1) / 2), lt_min (by positivity) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  have hδlt : δ < (L - 2 * ε) / ((n : ℝ) - 1) := by linarith
  have hδL : δ < L := by
    have : (L - 2 * ε) / ((n : ℝ) - 1) ≤ L - 2 * ε := div_le_self (by linarith) (by linarith)
    linarith
  refine ⟨ε, δ, hε0, by linarith, hδ0, hδlt, ?_⟩
  intro u β
  have h := plane_example_proved n hn ε δ hε0 (by linarith) hδ0 hδL
  refine ⟨h.1, fun C hC => ?_⟩
  have hle : (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 - L ≤ 2 * ε + δ := h.2.1 C hC
  have hlam : lamMin (frameMatrix u) = 1 := h.2.2.2
  rw [hlam]
  linarith

theorem simplex_common_width_via_chambers_proved (hD : 2 ≤ D) (hn : 5 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- a chamber pattern `e` with an empty cap of radius `L/n`, so `H(e) ≥ L/n`
  obtain ⟨e, x, hx, hcap, hH⟩ := empty_cap_proved hD hn1 u hu
  have hLn : 0 < L / n := div_pos (by unfold L; positivity) hnpos
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hne : (cell u (fun _ => 0) e).Nonempty :=
    ⟨x, hcap ⟨hx, by rw [angle_self hx0]; exact hLn⟩⟩
  -- `e` has mixed signs, so its orbit gives `n` pair-free patterns with `H = H(e)`
  have hmix := simplex_mixed_signs_proved u hu hs (by omega) e hne
  obtain ⟨T, hcard, hpf, hT⟩ := simplex_n_pairs_proved hD hn u hu hs e hmix
  have hbound := chambers_bound_proved hD hn1 u hu α hα hαL T hcard.le hpf
  have hsum : ∑ e' ∈ T, chamberRadius u e' = n * chamberRadius u e := by
    rw [Finset.sum_congr rfl fun e' he' => (hT e' he').2, Finset.sum_const, hcard, nsmul_eq_mul]
  have hLle : L ≤ ∑ e' ∈ T, chamberRadius u e' := by
    rw [hsum]
    have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
    calc L = n * (L / n) := by field_simp
      _ ≤ n * chamberRadius u e := mul_le_mul_of_nonneg_left hH hnpos.le
  exact componentBound_of_phiAtLeast ⟨hbound.1, fun C hC => hLle.trans (hbound.2 C hC)⟩

end TightFrameZones
