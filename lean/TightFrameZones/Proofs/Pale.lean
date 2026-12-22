/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import SphericalZones.Statements
import SphericalZones.ZeroWidth
import TightFrameZones.Proofs.Main
import TightFrameZones.Proofs.Chambers
import TightFrameZones.Proofs.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Section 2.2 and Figure 1: excess one and the pale ranges -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Flipping poles

The zones see a pole only through `|⟪u i, x⟫|`, so a pole may be replaced by its antipode. -/

/-- Flipping poles by signs `±1` leaves the uncovered set unchanged. -/
private lemma uncovered_flip (u : Fin n → Vec D) (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (β : Fin n → ℝ) : uncovered (fun i => ε i • u i) β = uncovered u β := by
  ext x
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  simp only [real_inner_smul_left, abs_mul]
  rcases hε i with h | h <;> simp [h]

/-- Hence the printed inequality is unchanged. -/
private lemma componentBound_flip (u : Fin n → Vec D) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (β : Fin n → ℝ) :
    componentBound (fun i => ε i • u i) β ↔ componentBound u β := by
  unfold componentBound components
  rw [uncovered_flip u ε hε]

/-- A lower bound on `Φ` may be weakened. -/
private lemma phiAtLeast_mono {u : Fin n → Vec D} {β : Fin n → ℝ} {c c' : ℝ}
    (h : PhiAtLeast u β c) (hc : c' ≤ c) : PhiAtLeast u β c' :=
  ⟨h.1, fun C hC => hc.trans (h.2 C hC)⟩

/-! ## A chamber radius from a witness direction -/

/-- If `⟪w, s_i u_i⟫ ≥ r ‖w‖` for every zone, a ball of radius `r` at zero widths is centered at
the unit vector along `w` (because `arcsin y ≥ y` on `[0, 1]`). -/
private lemma le_chamberRadius {v : Fin n → Vec D} (hn : 1 ≤ n) (hv : ∀ i, ‖v i‖ = 1)
    {e : Signs n} {w : Vec D} {r : ℝ} (hw : 0 < ‖w‖)
    (h : ∀ i, r * ‖w‖ ≤ ⟪w, oriented v e i⟫) (hr : 0 < r) : r ≤ chamberRadius v e := by
  set x : Vec D := ‖w‖⁻¹ • w with hxdef
  have hx : ‖x‖ = 1 := by
    rw [hxdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw.ne']
  refine le_radius_of_fits hn ⟨hx, fun i => ?_⟩
  have ho : ‖oriented v e i‖ = 1 := oriented_unit hv e i
  -- the signed product `y` at the center lies in `[r, 1]`
  have hy : r ≤ ⟪x, oriented v e i⟫ := by
    rw [hxdef, real_inner_smul_left, le_inv_mul_iff₀ hw]
    linarith [h i, mul_comm r ‖w‖]
  have hy1 : ⟪x, oriented v e i⟫ ≤ 1 := by
    have h1 := real_inner_le_norm x (oriented v e i)
    rwa [hx, ho, mul_one] at h1
  have hsin : ⟪x, oriented v e i⟫ ≤ arcsin ⟪x, oriented v e i⟫ := by
    have h0 : 0 ≤ arcsin ⟪x, oriented v e i⟫ := arcsin_nonneg.mpr (by linarith)
    calc ⟪x, oriented v e i⟫ = sin (arcsin ⟪x, oriented v e i⟫) :=
          (sin_arcsin (by linarith) hy1).symm
      _ ≤ arcsin ⟪x, oriented v e i⟫ := sin_le h0
  -- the angle to each signed pole is `π/2 - arcsin y ≤ π/2 - r`
  show angle x (oriented v e i) + 0 + r ≤ L
  rw [InnerProductGeometry.angle, hx, ho, mul_one, div_one, arccos_eq_pi_div_two_sub_arcsin]
  unfold L
  linarith

/-! ## Excess one with five or six poles: a regular simplex -/

/-- The sign pattern positive exactly at `a` and `b`. -/
private def pat (a b : Fin n) : Signs n := fun i => decide (i = a) || decide (i = b)

/-- In a regular simplex of `n ∈ {5, 6}` unit poles, every two-positive chamber has
`H(s) ≥ 8/(5n)`: center it along `w = u_a + u_b`, where `‖w‖² = 2 - 2/(n-1) ≤ 9/4` and every
signed product with `w` is at least `2/(n-1)`. -/
private lemma simplex_pat_radius {v : Fin n → Vec D} (hn : n = 5 ∨ n = 6)
    (hv : ∀ i, ‖v i‖ = 1) (hg : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -1 / ((n : ℝ) - 1))
    {a b : Fin n} (hab : a ≠ b) : 8 / (5 * (n : ℝ)) ≤ chamberRadius v (pat a b) := by
  have hnR : (n : ℝ) = 5 ∨ (n : ℝ) = 6 := by rcases hn with h | h <;> simp [h]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((n : ℝ) - 1) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t ∧ t ≤ 1 / 4 := by rcases hnR with h | h <;> rw [ht, h] <;> norm_num
  have hg' : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -t := fun i j hij => by rw [hg i j hij, ht]; ring
  have hself : ∀ i, ⟪v i, v i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  -- the norm of `w = v a + v b`
  have hw2 : ‖v a + v b‖ ^ 2 = 2 - 2 * t := by
    rw [norm_add_sq_real, hv, hv, hg' a b hab]
    ring
  have hw0 : 0 < ‖v a + v b‖ := by
    rcases (norm_nonneg (v a + v b)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hw2
      linarith
  have hw32 : ‖v a + v b‖ ≤ 3 / 2 := by nlinarith [norm_nonneg (v a + v b)]
  -- the signed poles of `pat a b`
  have hoa : oriented v (pat a b) a = v a := by simp [oriented, pat]
  have hob : oriented v (pat a b) b = v b := by simp [oriented, pat]
  have hoi : ∀ i, i ≠ a → i ≠ b → oriented v (pat a b) i = -v i := fun i hia hib => by
    simp [oriented, pat, hia, hib]
  -- every signed product with `w` is at least `2t`
  have hinner : ∀ i, 2 * t ≤ ⟪v a + v b, oriented v (pat a b) i⟫ := by
    intro i
    by_cases hia : i = a
    · rw [hia, hoa, inner_add_left, hself, hg' b a hab.symm]
      linarith
    by_cases hib : i = b
    · rw [hib, hob, inner_add_left, hself, hg' a b hab]
      linarith
    rw [hoi i hia hib, inner_neg_right, inner_add_left, hg' a i (Ne.symm hia),
      hg' b i (Ne.symm hib)]
    linarith
  -- `8/(5n) ‖w‖ ≤ 12/(5n) ≤ 2t`
  have hpos : 0 < 8 / (5 * (n : ℝ)) := by rcases hnR with h | h <;> rw [h] <;> norm_num
  have h12 : 8 / (5 * (n : ℝ)) * (3 / 2) ≤ 2 * t := by
    rcases hnR with h | h <;> rw [ht, h] <;> norm_num
  have hr : 8 / (5 * (n : ℝ)) * ‖v a + v b‖ ≤ 8 / (5 * n) * (3 / 2) :=
    mul_le_mul_of_nonneg_left hw32 hpos.le
  exact le_chamberRadius (by omega) hv hw0 (fun i => by linarith [hinner i]) hpos

/-- `n` two-positive chambers of a regular simplex with `n ∈ {5, 6}`, no two antipodal, give
`Φ ≥ n · 8/(5n) = 8/5 > L`. -/
private lemma simplex_bound (hD : 2 ≤ D) {v : Fin n → Vec D} (hn : n = 5 ∨ n = 6)
    (hv : ∀ i, ‖v i‖ = 1) (hg : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -1 / ((n : ℝ) - 1))
    {α : ℝ} (hα : 0 ≤ α) (hαL : α ≤ L) (T : Finset (Signs n)) (hT : T.card = n)
    (hpf : PairFree T) (hpat : ∀ e ∈ T, ∃ a b, a ≠ b ∧ e = pat a b) :
    componentBound v (common n α) := by
  have hn1 : 1 ≤ n := by omega
  have hsum := Finset.card_nsmul_le_sum T (chamberRadius v) (8 / (5 * (n : ℝ))) fun e he => by
    obtain ⟨a, b, hab, rfl⟩ := hpat e he
    exact simplex_pat_radius hn hv hg hab
  rw [hT, nsmul_eq_mul] at hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h85 : (n : ℝ) * (8 / (5 * n)) = 8 / 5 := by field_simp
  refine componentBound_of_phiAtLeast
    (phiAtLeast_mono (chambers_bound_proved hD hn1 v hv α hα hαL T hT.le hpf) ?_)
  linarith [L_lt_eleven_sevenths]

theorem excess_one_common_width_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hq : n = poleRank u + 1) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  have hn1 : 1 ≤ n := by omega
  have hb : ∀ i, 0 ≤ common n α i := fun _ => hα
  have hbL : ∀ i, common n α i ≤ L := fun _ => hαL
  rcases Nat.lt_or_ge n 5 with h4 | h5
  · -- at most four zones: the first range, or zero widths
    rcases hα.lt_or_eq with hpos | rfl
    · exact up_to_four u _ hD hn1 (by omega) hu (fun _ => hpos) hbL
    · exact componentBound_of_le_total hD hn1 hu hb hbL (zero_lower_bound hn1 hu)
  rcases Nat.lt_or_ge n 7 with h6 | h7
  · -- five or six zones: flip the poles to a regular simplex
    obtain ⟨ε, hε, hgram⟩ := excess_one_simplex_proved u hu htf hq (by omega)
    have hv : ∀ i, ‖ε i • u i‖ = 1 := fun i => by
      rcases hε i with h | h <;> simp [h, hu]
    have hg : ∀ i j, i ≠ j → ⟪ε i • u i, ε j • u j⟫ = -1 / ((n : ℝ) - 1) := fun i j hij => by
      rw [real_inner_smul_left, real_inner_smul_right, ← hgram i j hij]
      ring
    rw [← componentBound_flip u ε hε]
    rcases (show n = 5 ∨ n = 6 by omega) with rfl | rfl
    · refine simplex_bound hD (Or.inl rfl) hv hg hα hαL
        {pat 1 2, pat 0 1, pat 0 2, pat 0 3, pat 0 4} (by decide) (by unfold PairFree; decide) ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro e (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨1, 2, by decide, rfl⟩, ⟨0, 1, by decide, rfl⟩, ⟨0, 2, by decide, rfl⟩,
        ⟨0, 3, by decide, rfl⟩, ⟨0, 4, by decide, rfl⟩]
    · refine simplex_bound hD (Or.inr rfl) hv hg hα hαL
        {pat 1 2, pat 0 1, pat 0 2, pat 0 3, pat 0 4, pat 0 5} (by decide)
        (by unfold PairFree; decide) ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro e (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨1, 2, by decide, rfl⟩, ⟨0, 1, by decide, rfl⟩, ⟨0, 2, by decide, rfl⟩,
        ⟨0, 3, by decide, rfl⟩, ⟨0, 4, by decide, rfl⟩, ⟨0, 5, by decide, rfl⟩]
  · -- at least seven zones: the linear bound, `√d g(1/d) ≥ √6 g(1/6) = 29√6/42 > L`
    refine componentBound_of_start hD u hu htf 1 6 hq (by omega) (by norm_num) ?_ α hα hαL
    have hs : (61 / 25 : ℝ) ≤ √6 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
    have hg : g (1 / 6) = 29 / 42 := by unfold g; norm_num
    push_cast
    rw [hg]
    linarith [L_lt_eleven_sevenths]

theorem figure_1_pale_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hpale : n = poleRank u + 1 ∨ poleRank u = 2)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) := by
  rcases hpale with hq | h2
  · exact excess_one_common_width_proved hD u hu htf hq α hα hαL
  · -- pole rank two: the poles lie in the plane `W = span (range u)`
    refine componentBound_of_le_total hD hn hu (fun _ => hα) (fun _ => hαL) ?_
    exact low_rank (W := Submodule.span ℝ (Set.range u)) hD hn hu (fun _ => hα) (fun _ => hαL)
      (show poleRank u ≤ 2 from h2.le) fun i => Submodule.subset_span (Set.mem_range_self i)

end TightFrameZones
