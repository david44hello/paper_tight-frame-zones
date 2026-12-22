/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Proofs.Reversal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Theorem 1.1, Corollary 2.1 and Figure 1

The lower bounds `linear_bound` and `plus_one_bound` on `total` (file `Reversal`) are turned into
the printed statements: the component functional through the shared bridge, and the numerical
thresholds by explicit rational bounds on square roots and on `π`. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Numerical facts -/

theorem L_lt_eleven_sevenths : L < 11 / 7 := by
  have h : π < 3.1416 := Real.pi_lt_d4
  norm_num at h
  unfold L
  linarith

theorem le_sqrt_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ b) : a ≤ √b := by
  have h1 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha] at h1

theorem sqrt_lt_of_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b < a ^ 2) : √b < a := by
  have h1 := Real.sqrt_lt_sqrt hb h
  rwa [Real.sqrt_sq ha] at h1

/-- The pole rank is at most the number of poles. -/
theorem poleRank_le (u : Fin n → Vec D) : poleRank u ≤ n := by
  have h := finrank_range_le_card (R := ℝ) u
  rw [Fintype.card_fin] at h
  exact h

theorem g_antitone {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (h : ρ₁ ≤ ρ₂) : g ρ₂ ≤ g ρ₁ := by
  unfold g
  have h1 : 1 / (1 + ρ₂) ≤ 1 / (1 + ρ₁) := one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- Below the golden ratio, `g(a-1) = 1/a + 1 - a` lies in `(0, 1]`. -/
theorem g_golden {a : ℝ} (ha : 1 ≤ a) (ha' : a < (1 + √5) / 2) :
    0 < g (a - 1) ∧ g (a - 1) ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have h1 : 2 * a - 1 < √5 := by linarith
  have h2 : (2 * a - 1) ^ 2 < 5 := (Real.lt_sqrt (by linarith)).mp h1
  unfold g
  have e : 1 + (a - 1) = a := by ring
  rw [e]
  constructor
  · have h4 : (a - 1) * a < 1 := by nlinarith
    have h5 : a - 1 < 1 / a := by rw [lt_div_iff₀ ha0]; exact h4
    linarith
  · have h6 : 1 / a ≤ 1 := by rw [div_le_iff₀ ha0]; linarith
    linarith

/-- `0 ≤ ρ ≤ 1/4` and `d ≥ 9` give `√d g(ρ) ≥ 33/20 > L`. -/
theorem quarter_value {n d : ℝ} (hd : 9 ≤ d) (hdn : d ≤ n) (hn : 4 * n ≤ 5 * d) :
    L ≤ √d * (1 / (1 + (n - d) / d) - (n - d) / d) := by
  have hd0 : 0 < d := by linarith
  have hρ0 : 0 ≤ (n - d) / d := div_nonneg (by linarith) hd0.le
  have hρ1 : (n - d) / d ≤ 1 / 4 := by rw [div_le_iff₀ hd0]; linarith
  have hinv : 4 / 5 ≤ 1 / (1 + (n - d) / d) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hs : 3 ≤ √d := le_sqrt_of_sq_le (by norm_num) (by norm_num; linarith)
  have hg : 11 / 20 ≤ 1 / (1 + (n - d) / d) - (n - d) / d := by linarith
  have hprod := mul_le_mul hs hg (by norm_num) (Real.sqrt_nonneg d)
  linarith [L_lt_eleven_sevenths]

/-- The threshold of Theorem 1.1: `ρ ≤ a - 1` and `d ≥ (L / g(a-1))²` give `√d g(ρ) ≥ L`. -/
theorem threshold_value {n d a : ℝ} (hd0 : 0 < d) (hdn : d ≤ n) (hna : n ≤ a * d)
    (hg0 : 0 < g (a - 1)) (hd : (L / g (a - 1)) ^ 2 ≤ d) :
    L ≤ √d * g ((n - d) / d) := by
  have hρ0 : 0 ≤ (n - d) / d := div_nonneg (by linarith) hd0.le
  have hρa : (n - d) / d ≤ a - 1 := by rw [div_le_iff₀ hd0]; linarith
  have hgρ := g_antitone hρ0 hρa
  have hLg : 0 ≤ L / g (a - 1) := div_nonneg (by unfold L; positivity) hg0.le
  have hs : L / g (a - 1) ≤ √d := le_sqrt_of_sq_le hLg hd
  calc L = L / g (a - 1) * g (a - 1) := (div_mul_cancel₀ L hg0.ne').symm
    _ ≤ √d * g ((n - d) / d) := mul_le_mul hs hgρ hg0.le (Real.sqrt_nonneg d)

theorem value_q2_n10 :
    L ≤ √(8 : ℝ) / 10 *
      (1 + ((10 : ℝ) - 1) * (1 / (1 + ((10 : ℝ) - 8) / 8) - ((10 : ℝ) - 8) / 8)) := by
  have hs : (14 / 5 : ℝ) ≤ √8 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have e : √(8 : ℝ) / 10 *
      (1 + ((10 : ℝ) - 1) * (1 / (1 + ((10 : ℝ) - 8) / 8) - ((10 : ℝ) - 8) / 8)) =
      119 / 200 * √8 := by ring
  rw [e]
  linarith [L_lt_eleven_sevenths]

theorem value_q3_n13 :
    L ≤ √(10 : ℝ) / 13 *
      (1 + ((13 : ℝ) - 1) * (1 / (1 + ((13 : ℝ) - 10) / 10) - ((13 : ℝ) - 10) / 10)) := by
  have hs : (79 / 25 : ℝ) ≤ √10 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have e : √(10 : ℝ) / 13 *
      (1 + ((13 : ℝ) - 1) * (1 / (1 + ((13 : ℝ) - 10) / 10) - ((13 : ℝ) - 10) / 10)) =
      431 / 845 * √10 := by ring
  rw [e]
  linarith [L_lt_eleven_sevenths]

theorem value_q3_n14 :
    L ≤ √(11 : ℝ) * (1 / (1 + ((14 : ℝ) - 11) / 11) - ((14 : ℝ) - 11) / 11) := by
  have hs : (33 / 10 : ℝ) ≤ √11 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have e : √(11 : ℝ) * (1 / (1 + ((14 : ℝ) - 11) / 11) - ((14 : ℝ) - 11) / 11) =
      79 / 154 * √11 := by ring
  rw [e]
  linarith [L_lt_eleven_sevenths]

/-! ## Theorem 1.1 -/

/-- The first assertion at the level of `total`. -/
theorem le_total_of_quarter {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (hd : 9 ≤ poleRank u) (hn : 4 * n ≤ 5 * poleRank u) {α : ℝ} (hα : 0 ≤ α) :
    L ≤ total u (common n α) := by
  have hdn := poleRank_le u
  refine le_trans ?_ (linear_bound (d := poleRank u) (by omega) hu hα htf)
  exact quarter_value (by exact_mod_cast hd) (by exact_mod_cast hdn) (by exact_mod_cast hn)

theorem theorem_1_1_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hd : 9 ≤ poleRank u) (hn : 4 * n ≤ 5 * poleRank u)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  componentBound_of_le_total hD (by have := poleRank_le u; omega) hu (fun _ => hα)
    (fun _ => hαL) (le_total_of_quarter hu htf hd hn hα)

theorem theorem_1_1_linear_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 3 ≤ n) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α) (Real.sqrt (poleRank u) * g (excessRatio u)) :=
  phiAtLeast_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
    (linear_bound (d := poleRank u) hn hu hα htf)

theorem theorem_1_1_threshold_proved (a : ℝ) (ha : 1 ≤ a) (ha' : a < (1 + Real.sqrt 5) / 2)
    (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (hna : (n : ℝ) ≤ a * poleRank u) (hd : (L / g (a - 1)) ^ 2 ≤ poleRank u)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  obtain ⟨hg0, hg1⟩ := g_golden ha ha'
  have hLpos : 0 < L := by unfold L; positivity
  have hL15 : 3 / 2 < L := by unfold L; linarith [Real.pi_gt_three]
  have hLg : L ≤ L / g (a - 1) := by
    rw [le_div_iff₀ hg0]
    have := mul_le_mul_of_nonneg_left hg1 hLpos.le
    linarith
  have hd2 : (2 : ℝ) < poleRank u := by
    have h1 : L ^ 2 ≤ (L / g (a - 1)) ^ 2 := pow_le_pow_left₀ hLpos.le hLg 2
    have h2 : (3 / 2 : ℝ) ^ 2 < L ^ 2 := pow_lt_pow_left₀ hL15 (by norm_num) two_ne_zero
    linarith
  have hd3 : 3 ≤ poleRank u := by
    have h : 2 < poleRank u := by exact_mod_cast hd2
    omega
  have hdn := poleRank_le u
  have hd0 : (0 : ℝ) < poleRank u := by linarith
  apply componentBound_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
  refine le_trans ?_ (linear_bound (d := poleRank u) (by omega) hu hα htf)
  exact threshold_value hd0 (by exact_mod_cast hdn) hna hg0 hd

theorem theorem_1_1_asymptotic_proved (a : ℝ) (ha : 1 ≤ a) (ha' : a < (1 + Real.sqrt 5) / 2) :
    ∃ d₀ : ℕ, ∀ (D n : ℕ) (u : Fin n → Vec D), 2 ≤ D → (∀ i, ‖u i‖ = 1) → TightFrame u →
      d₀ ≤ poleRank u → (n : ℝ) ≤ a * poleRank u →
      ∀ α : ℝ, 0 ≤ α → α ≤ L → componentBound u (common n α) := by
  refine ⟨⌈(L / g (a - 1)) ^ 2⌉₊, fun D n u hD hu htf hd hna α hα hαL => ?_⟩
  exact theorem_1_1_threshold_proved a ha ha' hD u hu htf hna
    ((Nat.le_ceil _).trans (by exact_mod_cast hd)) α hα hαL

/-! ## Corollary 2.1 -/

theorem corollary_2_1_bound_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 3 ≤ n) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
      (Real.sqrt (poleRank u) / n * (1 + ((n : ℝ) - 1) * g (excessRatio u))) :=
  phiAtLeast_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
    (plus_one_bound (d := poleRank u) hn hu hα htf)

theorem corollary_2_1_q2_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hq : n = poleRank u + 2) (hn : 10 ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  rcases Nat.lt_or_ge n 11 with h | h
  · have hnR : (n : ℝ) = 10 := by exact_mod_cast (show n = 10 by omega)
    have hdR : (poleRank u : ℝ) = 8 := by exact_mod_cast (show poleRank u = 8 by omega)
    apply componentBound_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
    refine le_trans ?_ (plus_one_bound (d := poleRank u) (by omega) hu hα htf)
    rw [hnR, hdR]
    exact value_q2_n10
  · exact theorem_1_1_proved hD u hu htf (by omega) (by omega) α hα hαL

theorem corollary_2_1_q3_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hq : n = poleRank u + 3) (hn : 13 ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  rcases Nat.lt_or_ge n 15 with h | h
  · rcases Nat.lt_or_ge n 14 with h' | h'
    · have hnR : (n : ℝ) = 13 := by exact_mod_cast (show n = 13 by omega)
      have hdR : (poleRank u : ℝ) = 10 := by exact_mod_cast (show poleRank u = 10 by omega)
      apply componentBound_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
      refine le_trans ?_ (plus_one_bound (d := poleRank u) (by omega) hu hα htf)
      rw [hnR, hdR]
      exact value_q3_n13
    · have hnR : (n : ℝ) = 14 := by exact_mod_cast (show n = 14 by omega)
      have hdR : (poleRank u : ℝ) = 11 := by exact_mod_cast (show poleRank u = 11 by omega)
      apply componentBound_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
      refine le_trans ?_ (linear_bound (d := poleRank u) (by omega) hu hα htf)
      rw [hnR, hdR]
      exact value_q3_n14
  · exact theorem_1_1_proved hD u hu htf (by omega) (by omega) α hα hαL

/-! ## The values of Figure 1 and the monotonicity in `d` -/

theorem linear_values_proved :
    Real.sqrt 13 * g (4 / 13) = 101 / (17 * Real.sqrt 13) ∧
    Real.sqrt 15 * g (5 / 15) = 5 * Real.sqrt 15 / 12 ∧
    Real.sqrt 17 * g (6 / 17) = 151 / (23 * Real.sqrt 17) ∧
    11 / 7 < 101 / (17 * Real.sqrt 13) ∧ 11 / 7 < 5 * Real.sqrt 15 / 12 ∧
    11 / 7 < 151 / (23 * Real.sqrt 17) := by
  have h13 : √(13 : ℝ) * √13 = 13 := Real.mul_self_sqrt (by norm_num)
  have h17 : √(17 : ℝ) * √17 = 17 := Real.mul_self_sqrt (by norm_num)
  have g4 : g (4 / 13) = 101 / 221 := by unfold g; norm_num
  have g5 : g (5 / 15) = 5 / 12 := by unfold g; norm_num
  have g6 : g (6 / 17) = 151 / 391 := by unfold g; norm_num
  have u13 : √(13 : ℝ) < 361 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have l15 : (19 / 5 : ℝ) ≤ √15 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have u17 : √(17 : ℝ) < 413 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g4, eq_div_iff (by positivity)]
    calc √(13 : ℝ) * (101 / 221) * (17 * √13) = (√13 * √13) * (101 * 17 / 221) := by ring
      _ = 101 := by rw [h13]; norm_num
  · rw [g5]
    ring
  · rw [g6, eq_div_iff (by positivity)]
    calc √(17 : ℝ) * (151 / 391) * (23 * √17) = (√17 * √17) * (151 * 23 / 391) := by ring
      _ = 151 := by rw [h17]; norm_num
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · linarith
  · rw [lt_div_iff₀ (by positivity)]
    linarith

theorem sqrt_mul_g_strictMono_proved (q : ℝ) (hq : 0 ≤ q) :
    StrictMonoOn (fun d : ℝ => Real.sqrt d * g (q / d)) (Ioi 0) := by
  intro d₁ h₁ d₂ h₂ hlt
  simp only [Set.mem_Ioi] at h₁ h₂
  simp only [g]
  have hs₁ : 0 < √d₁ := Real.sqrt_pos.mpr h₁
  have hs₂ : 0 < √d₂ := Real.sqrt_pos.mpr h₂
  have hslt : √d₁ < √d₂ := Real.sqrt_lt_sqrt h₁.le hlt
  have hA : √d₁ * (1 / (1 + q / d₁)) < √d₂ * (1 / (1 + q / d₂)) := by
    have hq₁ : q / d₂ ≤ q / d₁ := div_le_div_of_nonneg_left hq h₁ hlt.le
    have hw : 1 / (1 + q / d₁) ≤ 1 / (1 + q / d₂) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hw0 : 0 < 1 / (1 + q / d₁) := by positivity
    calc √d₁ * (1 / (1 + q / d₁)) < √d₂ * (1 / (1 + q / d₁)) :=
          mul_lt_mul_of_pos_right hslt hw0
      _ ≤ √d₂ * (1 / (1 + q / d₂)) := mul_le_mul_of_nonneg_left hw hs₂.le
  have e₁ : √d₁ * (q / d₁) = q / √d₁ := by
    rw [eq_div_iff hs₁.ne']
    calc √d₁ * (q / d₁) * √d₁ = q * ((√d₁ * √d₁) / d₁) := by ring
      _ = q := by rw [Real.mul_self_sqrt h₁.le, div_self h₁.ne', mul_one]
  have e₂ : √d₂ * (q / d₂) = q / √d₂ := by
    rw [eq_div_iff hs₂.ne']
    calc √d₂ * (q / d₂) * √d₂ = q * ((√d₂ * √d₂) / d₂) := by ring
      _ = q := by rw [Real.mul_self_sqrt h₂.le, div_self h₂.ne', mul_one]
  have hB : q / √d₂ ≤ q / √d₁ := div_le_div_of_nonneg_left hq hs₁ hslt.le
  rw [mul_sub, mul_sub, e₁, e₂]
  linarith

/-- A starting rank `d₀` with `√d₀ g(q/d₀) ≥ L` gives the inequality for every rank `d ≥ d₀`
with excess `q`, by the linear bound and the monotonicity in `d`. -/
theorem componentBound_of_start (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (q d₀ : ℕ) (hqn : n = poleRank u + q) (hd : d₀ ≤ poleRank u)
    (hd₀ : 3 ≤ d₀) (hval : L ≤ √(d₀ : ℝ) * g (q / d₀)) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  apply componentBound_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
  refine le_trans ?_ (linear_bound (d := poleRank u) (by omega) hu hα htf)
  have hdpos : (0 : ℝ) < poleRank u := by exact_mod_cast (show 0 < poleRank u by omega)
  have hρ : ((n : ℝ) - poleRank u) / poleRank u = q / poleRank u := by
    have h : (n : ℝ) = poleRank u + q := by exact_mod_cast hqn
    rw [h]
    ring
  rw [hρ]
  have hmono := (sqrt_mul_g_strictMono_proved (q : ℝ) (Nat.cast_nonneg q)).monotoneOn
    (Set.mem_Ioi.mpr (by exact_mod_cast (show 0 < d₀ by omega) : (0 : ℝ) < d₀))
    (Set.mem_Ioi.mpr hdpos) (by exact_mod_cast hd)
  exact hval.trans hmono

theorem figure_1_ranges_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (q d₀ : ℕ)
    (hq : (q, d₀) ∈ ({(2, 8), (3, 10), (4, 13), (5, 15), (6, 17)} : Finset (ℕ × ℕ)))
    (hqn : n = poleRank u + q) (hd : d₀ ≤ poleRank u)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  have hv := linear_values_proved
  have hL := L_lt_eleven_sevenths
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact corollary_2_1_q2_proved hD u hu htf hqn (by omega) α hα hαL
  · exact corollary_2_1_q3_proved hD u hu htf hqn (by omega) α hα hαL
  · refine componentBound_of_start hD u hu htf 4 13 hqn hd (by norm_num) ?_ α hα hαL
    push_cast
    linarith [hv.1, hv.2.2.2.1]
  · refine componentBound_of_start hD u hu htf 5 15 hqn hd (by norm_num) ?_ α hα hαL
    push_cast
    linarith [hv.2.1, hv.2.2.2.2.1]
  · refine componentBound_of_start hD u hu htf 6 17 hqn hd (by norm_num) ?_ α hα hαL
    push_cast
    linarith [hv.2.2.1, hv.2.2.2.2.2]

end TightFrameZones
