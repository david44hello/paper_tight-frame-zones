/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.DefsForm
public import TightFrameZones.Defs.Frame
import Mathlib.LinearAlgebra.Trace

/-! # Section 2.2: the complementary projection of a tight frame; excess one -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### The pole rank -/

/-- With at least one unit pole, the span of the poles is nonzero: `1 ≤ d`. -/
private lemma poleRank_pos {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) (hn : 1 ≤ n) :
    0 < poleRank u := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [poleRank, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h
  have h1 := hu ⟨0, hn⟩
  rw [h _ (Set.mem_range_self _), norm_zero] at h1
  exact zero_ne_one h1

/-- The span of `n` poles has dimension at most `n`. -/
private lemma poleRank_le (u : Fin n → Vec D) : poleRank u ≤ n := by
  have h := finrank_range_le_card (R := ℝ) u
  rwa [Fintype.card_fin] at h

/-! ### The Gram matrix of a tight frame -/

/-- The polarized tight-frame identity on the span: `∑ i ⟪u i, x⟫ ⟪u i, y⟫ = (n/d) ⟪x, y⟫`. -/
private lemma tight_polar {u : Fin n → Vec D} (htf : TightFrame u) {x y : Vec D}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) (hy : y ∈ Submodule.span ℝ (Set.range u)) :
    ∑ i, ⟪u i, x⟫ * ⟪u i, y⟫ = ((n : ℝ) / poleRank u) * ⟪x, y⟫ := by
  have hxy := htf.inner_sq (Submodule.add_mem _ hx hy)
  have hsq : ∑ i, ⟪u i, x + y⟫ ^ 2 =
      ∑ i, ⟪u i, x⟫ ^ 2 + 2 * ∑ i, ⟪u i, x⟫ * ⟪u i, y⟫ + ∑ i, ⟪u i, y⟫ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_add_right]; ring
  rw [hsq, htf.inner_sq hx, htf.inner_sq hy, norm_add_sq_real] at hxy
  linear_combination hxy / 2

/-- `G² = (n/d) G`: apply the polarized identity to `x = u i`, `y = u j`. -/
private lemma gram_mul_gram {u : Fin n → Vec D} (htf : TightFrame u) :
    gram u * gram u = ((n : ℝ) / poleRank u) • gram u := by
  ext i j
  have hmem : ∀ k, u k ∈ Submodule.span ℝ (Set.range u) :=
    fun k => Submodule.subset_span (Set.mem_range_self k)
  simp only [Matrix.mul_apply, gram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← tight_polar htf (hmem i) (hmem j)]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (u i) (u k)]

/-- The Gram matrix is symmetric. -/
private lemma gram_transpose (u : Fin n → Vec D) : (gram u).transpose = gram u := by
  ext i j
  exact real_inner_comm (u i) (u j)

/-- If `G² = a G` and `c (c a) = c`, then `1 - c G` is idempotent. -/
private lemma one_sub_smul_idem {G : Matrix (Fin n) (Fin n) ℝ} {a c : ℝ} (hG : G * G = a • G)
    (hc : c * (c * a) = c) : (1 - c • G) * (1 - c • G) = 1 - c • G := by
  simp only [sub_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul,
    hc, sub_self, sub_zero]

/-- An idempotent real square matrix has rank equal to its trace. -/
private lemma rank_eq_trace_of_idem {P : Matrix (Fin n) (Fin n) ℝ} (h : P * P = P) :
    (P.rank : ℝ) = P.trace := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ he).trace, Matrix.rank,
    Matrix.toLin'_apply']

/-! ### Entries of `P = 1 - (d/n) G` -/

/-- The diagonal of `P` is `1 - d/n`, since the poles are unit vectors. -/
private lemma tightComplement_diag {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) (i : Fin n) :
    tightComplement u i i = 1 - (poleRank u : ℝ) / n := by
  simp [tightComplement, gram, hu]

/-- Off the diagonal, `P i j = -(d/n) ⟪u i, u j⟫`. -/
private lemma tightComplement_ne (u : Fin n → Vec D) {i j : Fin n} (hij : i ≠ j) :
    tightComplement u i j = -((poleRank u : ℝ) / n * ⟪u i, u j⟫) := by
  simp [tightComplement, gram, Matrix.one_apply_ne hij]

theorem tight_complement_projection_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 1 ≤ n) :
    tightComplement u * tightComplement u = tightComplement u ∧
      (tightComplement u).transpose = tightComplement u ∧
      Matrix.rank (tightComplement u) = n - poleRank u ∧
      ∀ i, tightComplement u i i = ((n : ℝ) - poleRank u) / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (poleRank u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (poleRank_pos hu hn).ne'
  -- `Q = (d/n) G` is idempotent, hence so is `P = 1 - Q`
  have hPP : tightComplement u * tightComplement u = tightComplement u :=
    one_sub_smul_idem (gram_mul_gram htf) (by field_simp)
  -- `P` is symmetric because `G` is
  have hT : (tightComplement u).transpose = tightComplement u := by
    rw [tightComplement, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      gram_transpose]
  have hdiag : ∀ i, tightComplement u i i = ((n : ℝ) - poleRank u) / n := fun i => by
    rw [tightComplement_diag hu]
    field_simp
  -- `trace P = n (1 - d/n) = n - d`, and the rank of an idempotent is its trace
  have htr : (tightComplement u).trace = (n : ℝ) - poleRank u := by
    simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hrank : Matrix.rank (tightComplement u) = n - poleRank u := by
    have h := rank_eq_trace_of_idem hPP
    rw [htr, ← Nat.cast_sub (poleRank_le u)] at h
    exact_mod_cast h
  exact ⟨hPP, hT, hrank, hdiag⟩

theorem excess_one_simplex_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hq : n = poleRank u + 1) (hn : 2 ≤ n) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, i ≠ j → ε i * ε j * ⟪u i, u j⟫ = -1 / ((n : ℝ) - 1) := by
  obtain ⟨hPP, hT, -, hdiag⟩ := tight_complement_projection_proved u hu htf (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdR : (poleRank u : ℝ) = n - 1 := by
    have h : (n : ℝ) = poleRank u + 1 := by exact_mod_cast hq
    linarith
  set P := tightComplement u with hP
  have hsym : ∀ i j, P i j = P j i := fun i j => congrFun (congrFun hT j) i
  have hent : ∀ i j, P i j = ∑ k, P i k * P k j := fun i j => by
    rw [← Matrix.mul_apply, hPP]
  have hdg : ∀ i, P i i = 1 / n := fun i => by rw [hdiag i, hdR]; ring
  -- (a) each column has squared norm `P i i = 1/n`; by Cauchy-Schwarz `P i j ^ 2 ≤ 1/n²`
  have hcol : ∀ i, ∑ k, P k i ^ 2 = 1 / n := fun i => by
    rw [← hdg i, hent i i]
    exact Finset.sum_congr rfl fun k _ => by rw [sq, hsym i k]
  have hle : ∀ i j, P i j ^ 2 ≤ 1 / n ^ 2 := fun i j => by
    rw [hent i j]
    calc (∑ k, P i k * P k j) ^ 2 = (∑ k, P k i * P k j) ^ 2 := by
          simp only [hsym i]
      _ ≤ (∑ k, P k i ^ 2) * ∑ k, P k j ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = 1 / n ^ 2 := by rw [hcol, hcol]; ring
  -- the `n` values `P i j ^ 2 ≤ 1/n²` sum to `1/n`, so all are equal to `1/n²`
  have hsq : ∀ i j, P i j ^ 2 = 1 / n ^ 2 := fun i j => by
    have hr : ∑ j, P i j ^ 2 = 1 / n := by
      rw [← hcol i]
      simp only [hsym i]
    have hrow : ∑ j, (1 / (n : ℝ) ^ 2 - P i j ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hr]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hle i j)).mp hrow j
      (Finset.mem_univ _)
    linarith
  -- (b) the signs `s i j = n P i j` satisfy `s i j ^ 2 = 1` and `n s = s * s`
  obtain ⟨s, hs⟩ : ∃ s : Fin n → Fin n → ℝ, ∀ i j, s i j = n * P i j := ⟨_, fun _ _ => rfl⟩
  have hs2 : ∀ i j, s i j ^ 2 = 1 := fun i j => by
    rw [hs, mul_pow, hsq]
    field_simp
  have hsrow : ∀ i j, (n : ℝ) * s i j = ∑ k, s i k * s k j := fun i j => by
    simp only [hs]
    rw [hent i j, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- the `n` terms `s i k * s k j * s i j ≤ 1` sum to `n`, so each is `1`
  have htriple : ∀ i j k, s i k * s k j = s i j := fun i j k => by
    have hle1 : ∀ k, s i k * s k j * s i j ≤ 1 := fun k => by
      have h2 : (s i k * s k j * s i j) ^ 2 = 1 := by rw [mul_pow, mul_pow, hs2, hs2, hs2]; ring
      nlinarith
    have hsum : ∑ k, (1 - s i k * s k j * s i j) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hsrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linear_combination -(n : ℝ) * hs2 i j
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.mpr (hle1 k)).mp hsum k
      (Finset.mem_univ _)
    calc s i k * s k j = s i k * s k j * s i j * s i j := by
          rw [mul_assoc (s i k * s k j), ← sq, hs2, mul_one]
      _ = s i j := by rw [show s i k * s k j * s i j = 1 by linarith, one_mul]
  -- (c) fix `i0`; `ε i = s i i0` gives `s i j = ε i ε j`, and `s i j = -(n-1) ⟪u i, u j⟫`
  have hi0 : 0 < n := by omega
  refine ⟨fun i => s i ⟨0, hi0⟩, fun i => ?_, fun i j hij => ?_⟩
  · exact mul_self_eq_one_iff.mp (by rw [← sq]; exact hs2 i _)
  · have hss : s i ⟨0, hi0⟩ * s j ⟨0, hi0⟩ = s i j := by
      rw [show s j ⟨0, hi0⟩ = s ⟨0, hi0⟩ j by rw [hs, hs, hsym]]
      exact htriple i j _
    have hsij : s i j = -((n : ℝ) - 1) * ⟪u i, u j⟫ := by
      rw [hs, hP, tightComplement_ne u hij, hdR]
      field_simp
    have hd1 : (n : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact (by linarith : (0 : ℝ) < n - 1).ne'
    show s i ⟨0, hi0⟩ * s j ⟨0, hi0⟩ * ⟪u i, u j⟫ = -1 / ((n : ℝ) - 1)
    rw [hss, eq_div_iff hd1]
    linear_combination s i j * hsij - hs2 i j

end TightFrameZones
