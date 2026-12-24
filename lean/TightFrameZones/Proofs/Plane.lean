/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith

/-! # Section 7: the example near a plane -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## The arrangement with `n = N + 1` zones -/

/-- The equatorial angle `θ_k = kπ/N`. -/
private def theta (N k : ℕ) : ℝ := (k : ℝ) * π / N

/-- `N` equatorial poles at the angles `θ_k`, then the vertical pole `e₃`. -/
private def pole (N : ℕ) (i : Fin (N + 1)) : Vec 3 :=
  if (i : ℕ) < N then !₂[cos (theta N i), sin (theta N i), 0] else !₂[0, 0, 1]

/-- Half-width `(L - 2ε)/N` on the equatorial zones and `δ` on the vertical zone. -/
private def width (N : ℕ) (ε δ : ℝ) (i : Fin (N + 1)) : ℝ :=
  if (i : ℕ) < N then (L - 2 * ε) / N else δ

/-- Equatorial signs equal to `t.1` up to index `t.2.2` and flipped after it; the vertical
sign is `t.2.1`. -/
private def threshold (N : ℕ) (t : Bool × Bool × Fin N) : Signs (N + 1) := fun k =>
  if (k : ℕ) < N then (if (k : ℕ) ≤ (t.2.2 : ℕ) then t.1 else !t.1) else t.2.1

/-! ## Inner products of the poles -/

private theorem inner_vec3 (a b c : ℝ) (x : Vec 3) :
    ⟪!₂[a, b, c], x⟫ = a * x 0 + b * x 1 + c * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem pole_of_lt {N : ℕ} {i : Fin (N + 1)} (hi : (i : ℕ) < N) :
    pole N i = !₂[cos (theta N i), sin (theta N i), 0] := by
  simp [pole, hi]

private theorem pole_last (N : ℕ) : pole N (Fin.last N) = !₂[0, 0, 1] := by
  simp [pole]

private theorem inner_pole {N : ℕ} {i : Fin (N + 1)} (hi : (i : ℕ) < N) (x : Vec 3) :
    ⟪pole N i, x⟫ = cos (theta N i) * x 0 + sin (theta N i) * x 1 := by
  rw [pole_of_lt hi, inner_vec3]
  ring

private theorem pole_inner_pole {N : ℕ} {i j : Fin (N + 1)} (hi : (i : ℕ) < N)
    (hj : (j : ℕ) < N) : ⟪pole N i, pole N j⟫ = cos (theta N i - theta N j) := by
  rw [inner_pole hi, pole_of_lt hj, cos_sub]
  simp

private theorem pole_unit (N : ℕ) (i : Fin (N + 1)) : ‖pole N i‖ = 1 := by
  have h : ‖pole N i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    by_cases hi : (i : ℕ) < N
    · rw [pole_inner_pole hi hi, sub_self, cos_zero]
    · rw [show pole N i = !₂[0, 0, 1] by simp [pole, hi], inner_vec3]
      simp
  nlinarith [norm_nonneg (pole N i)]

private theorem inner_oriented (u : Fin n → Vec D) (e : Signs n) (a b : Fin n) :
    ⟪oriented u e a, oriented u e b⟫ = if e a = e b then ⟪u a, u b⟫ else -⟪u a, u b⟫ := by
  unfold oriented
  cases e a <;> cases e b <;> simp

/-- Unit vectors with inner product `-cos φ` are at angle `π - φ`. -/
private theorem angle_eq_of_inner {a b : Vec 3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {φ : ℝ}
    (h0 : 0 ≤ φ) (hπ : φ ≤ π) (h : ⟪a, b⟫ = -cos φ) : angle a b = π - φ := by
  unfold angle
  rw [ha, hb, mul_one, div_one, h, arccos_neg, arccos_cos h0 hπ]

/-- Every sign pattern has two equatorial oriented poles at angle `π - π/N`: a sign change
between consecutive poles, or else the first and last poles with equal signs. -/
private theorem exists_pair {N : ℕ} (hN : 2 ≤ N) (e : Signs (N + 1)) :
    ∃ a b : Fin (N + 1), (a : ℕ) < N ∧ (b : ℕ) < N ∧
      ⟪oriented (pole N) e a, oriented (pole N) e b⟫ = -cos (π / N) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  by_cases h : ∃ (k : ℕ) (hk : k + 1 < N), e ⟨k, by omega⟩ ≠ e ⟨k + 1, by omega⟩
  · -- a sign change between the consecutive poles `k` and `k + 1`
    obtain ⟨k, hk, hne⟩ := h
    refine ⟨⟨k, by omega⟩, ⟨k + 1, by omega⟩, by simp; omega, by simp; omega, ?_⟩
    rw [inner_oriented, pole_inner_pole (by simp; omega) (by simp; omega)]
    simp only [hne, ↓reduceIte, neg_inj]
    show cos (theta N k - theta N (k + 1)) = cos (π / N)
    rw [show theta N k - theta N (k + 1) = -(π / N) by unfold theta; push_cast; ring, cos_neg]
  · -- no sign change: the poles `0` and `N - 1` carry the same sign
    push Not at h
    have hall : ∀ k (hk : k < N), e ⟨k, by omega⟩ = e ⟨0, by omega⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [← h k hk, ih (by omega)]
    refine ⟨⟨0, by omega⟩, ⟨N - 1, by omega⟩, by simp; omega, by simp; omega, ?_⟩
    rw [inner_oriented, pole_inner_pole (by simp; omega) (by simp; omega)]
    simp only [(hall (N - 1) (by omega)).symm, ↓reduceIte]
    show cos (theta N 0 - theta N (N - 1)) = -cos (π / N)
    rw [show theta N 0 - theta N (N - 1) = -(π - π / N) by
      unfold theta; rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring]
    rw [cos_neg, cos_pi_sub]

/-! ## Each sign pattern has radius at most `2ε/N` -/

private theorem radius_le_gap {N : ℕ} (hN : 2 ≤ N) {ε δ : ℝ} (hε : 0 < ε) (e : Signs (N + 1)) :
    radius (pole N) (width N ε δ) e ≤ 2 * ε / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply radius_le_of_forall (by positivity)
  intro x r _ hf
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pair hN e
  have hφ : π / N ≤ π := div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
  have hang := angle_eq_of_inner (oriented_unit (pole_unit N) e a)
    (oriented_unit (pole_unit N) e b) (by positivity) hφ hab
  -- the triangle inequality for angles through the center `x`
  have htri := angle_le_angle_add_angle (oriented (pole N) e a) x (oriented (pole N) e b)
  rw [hang, angle_comm (oriented (pole N) e a) x] at htri
  have h1 := hf.2 a
  have h2 := hf.2 b
  simp only [width, ha, hb, ↓reduceIte] at h1 h2
  unfold L at h1 h2
  have hw : 2 * ((π / 2 - 2 * ε) / N) = π / N - 2 * (2 * ε / N) := by field_simp
  linarith

/-! ## At most `4N` sign patterns are live -/

private theorem sin_theta_sub_pos {N a b : ℕ} (hab : a < b) (hb : b < N) :
    0 < sin (theta N b - theta N a) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : (a : ℝ) < b := by exact_mod_cast hab
  have h2 : (b : ℝ) < N := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [show theta N b - theta N a = ((b : ℝ) - a) * π / N by unfold theta; ring]
  apply sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (by linarith) pi_pos) hN
  · rw [div_lt_iff₀ hN]
    nlinarith [pi_pos]

private theorem fits_inner_pos {u : Fin n → Vec D} {β : Fin n → ℝ} {e : Signs n} {x : Vec D}
    {r : ℝ} (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hf : Fits u β e x r) (hr : 0 < r)
    (i : Fin n) : 0 < ⟪oriented u e i, x⟫ := by
  have hL : (0 : ℝ) ≤ L := by unfold L; positivity
  have h := (angle_side_iff hf.1 (oriented_unit hu e i) le_rfl hL).mpr
    (by linarith [hf.2 i, hb i])
  simpa using h

/-- Along the equator the signs of a live pattern never alternate `s, -s, s`. -/
private theorem no_alternation {N : ℕ} {e : Signs (N + 1)} {x : Vec 3}
    (hpos : ∀ i, 0 < ⟪oriented (pole N) e i, x⟫) {a b c : Fin (N + 1)}
    (hab : (a : ℕ) < b) (hbc : (b : ℕ) < c) (hc : (c : ℕ) < N) (hac : e a = e c) :
    e b = e a := by
  have hside : ∀ k : Fin (N + 1),
      (e k = true → 0 < ⟪pole N k, x⟫) ∧ (e k = false → ⟪pole N k, x⟫ < 0) := by
    intro k
    have h := hpos k
    unfold oriented at h
    constructor
    · intro hk
      simpa [hk] using h
    · intro hk
      simp only [hk, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at h
      linarith
  -- three coplanar poles: `u_b sin(θ_c - θ_a) = u_a sin(θ_c - θ_b) + u_c sin(θ_b - θ_a)`
  have hid : ⟪pole N b, x⟫ * sin (theta N c - theta N a) =
      ⟪pole N a, x⟫ * sin (theta N c - theta N b) +
        ⟪pole N c, x⟫ * sin (theta N b - theta N a) := by
    rw [inner_pole (by omega), inner_pole (by omega), inner_pole hc]
    simp only [sin_sub]
    ring
  have s1 := sin_theta_sub_pos (N := N) (show (a : ℕ) < c by omega) hc
  have s2 := sin_theta_sub_pos (N := N) hbc hc
  have s3 := sin_theta_sub_pos (N := N) hab (show (b : ℕ) < N by omega)
  rcases Bool.eq_false_or_eq_true (e a) with hea | hea <;>
    rcases Bool.eq_false_or_eq_true (e b) with heb | heb
  · rw [hea, heb]
  · exfalso
    have hA := (hside a).1 hea
    have hB := (hside b).2 heb
    have hC := (hside c).1 (hac ▸ hea)
    nlinarith [mul_pos hA s2, mul_pos hC s3, mul_neg_of_neg_of_pos hB s1]
  · exfalso
    have hA := (hside a).2 hea
    have hB := (hside b).1 heb
    have hC := (hside c).2 (hac ▸ hea)
    nlinarith [mul_neg_of_neg_of_pos hA s2, mul_neg_of_neg_of_pos hC s3, mul_pos hB s1]
  · rw [hea, heb]

private theorem width_nonneg {N : ℕ} {ε δ : ℝ} (hε' : 2 * ε < L) (hδ : 0 ≤ δ)
    (i : Fin (N + 1)) : 0 ≤ width N ε δ i := by
  unfold width
  split
  · exact div_nonneg (by linarith) (Nat.cast_nonneg N)
  · exact hδ

/-- A live pattern is a threshold pattern: its equatorial signs change at most once. -/
private theorem live_mem_image {N : ℕ} (hN : 2 ≤ N) {ε δ : ℝ} (hε' : 2 * ε < L) (hδ : 0 ≤ δ)
    {e : Signs (N + 1)} (he : 0 < radius (pole N) (width N ε δ) e) :
    e ∈ Finset.univ.image (threshold N) := by
  classical
  obtain ⟨x, r, hr, hf⟩ := (radius_pos_iff (by omega)).mp he
  have hpos := fits_inner_pos (pole_unit N) (width_nonneg hε' hδ) hf hr
  -- the last equatorial index whose sign agrees with index `0`
  let S := Finset.univ.filter (fun k : Fin (N + 1) => (k : ℕ) < N ∧ e k = e 0)
  have h0 : (0 : Fin (N + 1)) ∈ S := by simp [S]; omega
  let c := S.max' ⟨0, h0⟩
  have hcS : c ∈ S := S.max'_mem _
  simp only [S, Finset.mem_filter] at hcS
  obtain ⟨-, hcN, hce⟩ := hcS
  refine Finset.mem_image.mpr ⟨(e 0, e (Fin.last N), ⟨c, hcN⟩), Finset.mem_univ _, ?_⟩
  funext k
  show (if (k : ℕ) < N then (if (k : ℕ) ≤ (c : ℕ) then e 0 else !e 0) else e (Fin.last N)) =
    e k
  by_cases hk : (k : ℕ) < N
  · by_cases hkc : (k : ℕ) ≤ c
    · simp only [hk, hkc, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
      · rw [show k = 0 from Fin.ext hk0]
      · rcases eq_or_lt_of_le hkc with hkc' | hkc'
        · rw [show k = c from Fin.ext hkc', hce]
        · exact (no_alternation hpos (a := 0) hk0 hkc' hcN hce.symm).symm
    · have hne : e k ≠ e 0 := by
        intro hke
        have hkS : k ∈ S := by simp [S, hk, hke]
        exact hkc (Fin.le_iff_val_le_val.mp (S.le_max' k hkS))
      simp only [hk, hkc, ↓reduceIte]
      revert hne
      cases e 0 <;> cases e k <;> simp
  · have hkl : k = Fin.last N := Fin.ext (by simp; omega)
    subst hkl
    simp

private theorem radius_sum_le {N : ℕ} (hN : 2 ≤ N) {ε δ : ℝ} (hε : 0 < ε) (hε' : 2 * ε < L)
    (hδ : 0 < δ) : ∑ e : Signs (N + 1), radius (pole N) (width N ε δ) e ≤ 8 * ε := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← sum_live_radius]
  have hcard : ((liveSigns (pole N) (width N ε δ)).card : ℝ) ≤ 4 * N := by
    have h1 : liveSigns (pole N) (width N ε δ) ⊆ Finset.univ.image (threshold N) :=
      fun e he => live_mem_image hN hε' hδ.le (Finset.mem_filter.mp he).2
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h2
    have h3 : (liveSigns (pole N) (width N ε δ)).card ≤ 4 * N := by omega
    exact_mod_cast h3
  calc ∑ e ∈ liveSigns (pole N) (width N ε δ), radius (pole N) (width N ε δ) e
      ≤ ∑ e ∈ liveSigns (pole N) (width N ε δ), 2 * ε / N :=
        Finset.sum_le_sum fun e _ => radius_le_gap hN hε e
    _ = (liveSigns (pole N) (width N ε δ)).card * (2 * ε / N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * N) * (2 * ε / N) := by gcongr
    _ = 8 * ε := by field_simp; ring

private theorem width_sum {N : ℕ} (hN : 1 ≤ N) (ε δ : ℝ) :
    ∑ i, width N ε δ i = L - 2 * ε + δ := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Fin.sum_univ_castSucc]
  simp [width]
  field_simp

/-! ## The frame matrix -/

/-- `∑_k cos 2θ_k = ∑_k sin 2θ_k = 0`: the `N`-th roots of unity sum to zero. -/
private theorem root_sums {N : ℕ} (hN : 2 ≤ N) :
    ∑ i : Fin N, cos (2 * theta N i) = 0 ∧ ∑ i : Fin N, sin (2 * theta N i) = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp N (by omega)
  have hs := hζ.geom_sum_eq_zero (by omega)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  have hterm : ∀ i : Fin N, Complex.exp (2 * π * Complex.I / N) ^ (i : ℕ) =
      Complex.exp (((2 * theta N i : ℝ) : ℂ) * Complex.I) := by
    intro i
    rw [← Complex.exp_nat_mul]
    congr 1
    unfold theta
    push_cast
    ring
  simp only [hterm] at hs
  constructor
  · have h := congrArg Complex.re hs
    rw [Complex.re_sum] at h
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.zero_re] using h
  · have h := congrArg Complex.im hs
    rw [Complex.im_sum] at h
    simpa only [Complex.exp_ofReal_mul_I_im, Complex.zero_im] using h

private theorem trig_sums {N : ℕ} (hN : 2 ≤ N) :
    ∑ i : Fin N, cos (theta N i) * cos (theta N i) = N / 2 ∧
      ∑ i : Fin N, sin (theta N i) * sin (theta N i) = N / 2 ∧
      ∑ i : Fin N, cos (theta N i) * sin (theta N i) = 0 := by
  obtain ⟨hc, hs⟩ := root_sums hN
  have e1 : ∀ i : Fin N, cos (theta N i) * cos (theta N i) =
      1 / 2 + cos (2 * theta N i) / 2 := fun i => by rw [← sq, cos_sq]
  have e2 : ∀ i : Fin N, sin (theta N i) * sin (theta N i) =
      1 / 2 - cos (2 * theta N i) / 2 := fun i => by rw [← sq, sin_sq, cos_sq]; ring
  have e3 : ∀ i : Fin N, cos (theta N i) * sin (theta N i) = sin (2 * theta N i) / 2 :=
    fun i => by rw [sin_two_mul]; ring
  simp only [e1, e2, e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hc,
    hs]
  simp

private theorem frame_pole {N : ℕ} (hN : 2 ≤ N) :
    frameMatrix (pole N) = Matrix.diagonal ![(N : ℝ) / 2, (N : ℝ) / 2, 1] := by
  obtain ⟨hcc, hss, hcs⟩ := trig_sums hN
  have hentry : ∀ a b : Fin 3, frameMatrix (pole N) a b =
      ∑ i : Fin N, pole N i.castSucc a * pole N i.castSucc b +
        pole N (Fin.last N) a * pole N (Fin.last N) b := by
    intro a b
    simp only [frameMatrix, poleMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    rw [Fin.sum_univ_castSucc]
  have hcs' : ∀ i : Fin N, pole N i.castSucc = !₂[cos (theta N i), sin (theta N i), 0] :=
    fun i => by simp [pole]
  ext a b
  rw [hentry, pole_last]
  simp only [hcs']
  fin_cases a <;> fin_cases b <;> simp [hcc, hss, hcs, mul_comm (sin _) (cos _)]

/-- `λ_min diag(p, q, 1) = 1` when `p, q ≥ 1`. -/
private theorem lamMin_diag {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    lamMin (Matrix.diagonal ![p, q, 1]) = 1 := by
  have hval : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (Matrix.diagonal ![p, q, 1]).mulVec x =
      p * x 0 ^ 2 + q * x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
    ring
  let x₀ : {x : Fin 3 → ℝ // ∑ i, x i ^ 2 = 1} := ⟨![0, 0, 1], by simp [Fin.sum_univ_three]⟩
  have hge : ∀ x : {x : Fin 3 → ℝ // ∑ i, x i ^ 2 = 1},
      1 ≤ x.1 ⬝ᵥ (Matrix.diagonal ![p, q, 1]).mulVec x.1 := by
    rintro ⟨x, hx⟩
    rw [Fin.sum_univ_three] at hx
    rw [hval]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have : Nonempty {x : Fin 3 → ℝ // ∑ i, x i ^ 2 = 1} := ⟨x₀⟩
  unfold lamMin
  apply le_antisymm
  · refine (ciInf_le ⟨1, ?_⟩ x₀).trans ?_
    · rintro _ ⟨x, rfl⟩
      exact hge x
    · rw [hval]
      simp [x₀]
  · exact le_ciInf hge

theorem plane_example_proved (n : ℕ) (hn : 3 ≤ n) (ε δ : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L)
    (hδ : 0 < δ) (hδ' : δ < L) :
    let u : Fin n → Vec 3 := fun i => if (i : ℕ) < n - 1 then
      !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
      else !₂[0, 0, 1]
    let β : Fin n → ℝ := fun i => if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ
    (components u β).Finite ∧
      (∀ C : Finset (Set (Vec 3)), (C : Set (Set (Vec 3))) = components u β →
        (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 - L ≤ 2 * ε + δ) ∧
      frameMatrix u = Matrix.diagonal ![((n : ℝ) - 1) / 2, ((n : ℝ) - 1) / 2, 1] ∧
      lamMin (frameMatrix u) = 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 2 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcast : ((N + 1 : ℕ) : ℝ) - 1 = N := by push_cast; ring
  intro u β
  -- the arrangement is `pole N` with half-widths `width N ε δ`
  have hu : u = pole N := by
    funext i
    simp only [u, pole, theta, hcast, Nat.add_sub_cancel]
  have hβ : β = width N ε δ := by
    funext i
    simp only [β, width, hcast, Nat.add_sub_cancel]
  clear_value u β
  subst hu hβ
  rw [hcast]
  have hbL : ∀ i, width N ε δ i ≤ L := by
    intro i
    unfold width
    split
    · exact (div_le_self (by linarith) (by linarith)).trans (by linarith)
    · exact hδ'.le
  obtain ⟨hfin, hsum⟩ := component_sum_eq (by norm_num) (by omega) (pole_unit N)
    (width_nonneg hε' hδ.le) hbL
  have hframe := frame_pole hN
  refine ⟨hfin, fun C hC => ?_, hframe, ?_⟩
  · -- `Φ - L ≤ (L - 2ε + δ) + 8ε/2 - L`
    rw [hsum C hC, width_sum (by omega)]
    have := radius_sum_le hN hε hε' hδ
    linarith
  · rw [hframe]
    exact lamMin_diag (by linarith) (by linarith)

end TightFrameZones
