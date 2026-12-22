/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Frame
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Block

/-! # The charge bound

`sin²` is superadditive on nonnegative angles of total at most `π/2`, so a partial matching of
angles `β i + r s` carries total `sin²` charge at most `sin² Φ`. A column stochastic array with
row sums at most one pads to a doubly stochastic square matrix; Birkhoff's theorem writes it as
a convex combination of permutation matrices, each of which induces a partial matching. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped BigOperators

theorem sin_sq_superadditive_proved (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ L) :
    sin (a + b) ^ 2 - sin a ^ 2 - sin b ^ 2 = 2 * sin a * sin b * cos (a + b) ∧
      0 ≤ 2 * sin a * sin b * cos (a + b) := by
  have hpi : a + b ≤ π / 2 := by unfold L at hab; exact hab
  refine ⟨?_, ?_⟩
  · rw [sin_add, cos_add]
    linear_combination (sin a ^ 2) * sin_sq_add_cos_sq b + (sin b ^ 2) * sin_sq_add_cos_sq a
  · have hsa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
    have hsb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb (by linarith [pi_pos])
    have hc : 0 ≤ cos (a + b) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hpi⟩
    positivity

/-- `sin²` is monotone on `[0, π/2]`. -/
private theorem charge_sin_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    sin x ^ 2 ≤ sin y ^ 2 := by
  have h1 : sin x ≤ sin y :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy hxy
  have h0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  exact pow_le_pow_left₀ h0 h1 2

/-- Finite superadditivity: `∑ sin² x_t ≤ sin² (∑ x_t)` for nonnegative angles of total at
most `π/2`. -/
private theorem charge_sum_sin_sq_le {α : Type*} [DecidableEq α] (T : Finset α) (x : α → ℝ) :
    (∀ t ∈ T, 0 ≤ x t) → ∑ t ∈ T, x t ≤ π / 2 →
      ∑ t ∈ T, sin (x t) ^ 2 ≤ sin (∑ t ∈ T, x t) ^ 2 := by
  refine Finset.induction_on T ?_ ?_
  · intro _ _
    simp
  · intro a T ha ih hx hT
    simp only [Finset.sum_insert ha] at hT ⊢
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a T)
    have hx' : ∀ t ∈ T, 0 ≤ x t := fun t ht => hx t (Finset.mem_insert_of_mem ht)
    have hrest : 0 ≤ ∑ t ∈ T, x t := Finset.sum_nonneg hx'
    have ih' := ih hx' (by linarith)
    have hsup := sin_sq_superadditive_proved (x a) (∑ t ∈ T, x t) hxa hrest
      (by unfold L; exact hT)
    linarith [hsup.1, hsup.2]

/-- A partial matching `T ⊆ ι × κ` (injective in each coordinate) carries total charge at most
`sin² Φ`. -/
private theorem charge_matching_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (β : κ → ℝ) (r : ι → ℝ) (hβ : ∀ i, 0 ≤ β i) (hr : ∀ s, 0 ≤ r s) (Φ : ℝ)
    (hsum : ∑ i, β i + ∑ s, r s ≤ Φ) (hΦ : Φ ≤ L) (T : Finset (ι × κ))
    (hfst : Set.InjOn Prod.fst (T : Set (ι × κ)))
    (hsnd : Set.InjOn Prod.snd (T : Set (ι × κ))) :
    ∑ p ∈ T, sin (β p.2 + r p.1) ^ 2 ≤ sin Φ ^ 2 := by
  have hβT : ∑ p ∈ T, β p.2 ≤ ∑ i, β i :=
    calc ∑ p ∈ T, β p.2 = ∑ i ∈ T.image Prod.snd, β i := (Finset.sum_image hsnd).symm
      _ ≤ ∑ i, β i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hβ i)
  have hrT : ∑ p ∈ T, r p.1 ≤ ∑ s, r s :=
    calc ∑ p ∈ T, r p.1 = ∑ s ∈ T.image Prod.fst, r s := (Finset.sum_image hfst).symm
      _ ≤ ∑ s, r s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hr s)
  have hnn : ∀ p ∈ T, 0 ≤ β p.2 + r p.1 := fun p _ => add_nonneg (hβ _) (hr _)
  have hΦ' : Φ ≤ π / 2 := by unfold L at hΦ; exact hΦ
  have htot : ∑ p ∈ T, (β p.2 + r p.1) ≤ Φ := by
    rw [Finset.sum_add_distrib]
    linarith
  have h0 : 0 ≤ ∑ p ∈ T, (β p.2 + r p.1) := Finset.sum_nonneg hnn
  calc ∑ p ∈ T, sin (β p.2 + r p.1) ^ 2 ≤ sin (∑ p ∈ T, (β p.2 + r p.1)) ^ 2 :=
        charge_sum_sin_sq_le T (fun p => β p.2 + r p.1) hnn (by linarith)
    _ ≤ sin Φ ^ 2 := charge_sin_sq_mono h0 htot hΦ'

/-- The square padding `[[diag (1 - row sums), A], [Aᵀ, 0]]` of the array `A`. -/
private def chargePad {ι κ : Type*} [Fintype κ] [DecidableEq ι] (A : ι → κ → ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun s => 1 - ∑ i, A s i) (Matrix.of A)
    (Matrix.of A).transpose 0

/-- The charge functional, read off the upper right block. -/
private def chargeFun {ι κ : Type*} [Fintype ι] [Fintype κ] (β : κ → ℝ) (r : ι → ℝ)
    (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ :=
  ∑ s, ∑ i, P (Sum.inl s) (Sum.inr i) * sin (β i + r s) ^ 2

private theorem charge_fun_isLinearMap {ι κ : Type*} [Fintype ι] [Fintype κ] (β : κ → ℝ)
    (r : ι → ℝ) : IsLinearMap ℝ (chargeFun β r) := by
  refine ⟨fun P Q => ?_, fun c P => ?_⟩
  · simp only [chargeFun, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  · simp only [chargeFun, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem charge_fun_pad {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → κ → ℝ) (β : κ → ℝ) (r : ι → ℝ) :
    chargeFun β r (chargePad A) = ∑ s, ∑ i, A s i * sin (β i + r s) ^ 2 := by
  simp only [chargeFun, chargePad, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]

private theorem charge_pad_mem {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ]
    (A : ι → κ → ℝ) (hA : ∀ s i, 0 ≤ A s i) (hcol : ∀ i, ∑ s, A s i = 1)
    (hrow : ∀ s, ∑ i, A s i ≤ 1) : chargePad A ∈ doublyStochastic ℝ (ι ⊕ κ) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · rintro (s | i) (s' | i')
    · simp only [chargePad, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      split_ifs <;> linarith [hrow s]
    · simpa [chargePad] using hA s i'
    · simpa [chargePad] using hA s' i
    · simp [chargePad]
  · rintro (s | i)
    · simp [chargePad, Fintype.sum_sum_type, Matrix.diagonal_apply]
    · simp [chargePad, Fintype.sum_sum_type, hcol]
  · rintro (s | i)
    · simp [chargePad, Fintype.sum_sum_type, Matrix.diagonal_apply]
    · simp [chargePad, Fintype.sum_sum_type, hcol]

private theorem charge_permMatrix_apply {N : Type*} [DecidableEq N] (σ : Equiv.Perm N) (a b : N) :
    σ.permMatrix ℝ a b = if σ a = b then 1 else 0 := by
  show (Equiv.toPEquiv σ).toMatrix a b = _
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  by_cases h : σ a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- On a permutation matrix the charge functional is the charge of a partial matching. -/
private theorem charge_perm_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ]
    (β : κ → ℝ) (r : ι → ℝ) (hβ : ∀ i, 0 ≤ β i) (hr : ∀ s, 0 ≤ r s) (Φ : ℝ)
    (hsum : ∑ i, β i + ∑ s, r s ≤ Φ) (hΦ : Φ ≤ L) (σ : Equiv.Perm (ι ⊕ κ)) :
    chargeFun β r (σ.permMatrix ℝ) ≤ sin Φ ^ 2 := by
  have hval : chargeFun β r (σ.permMatrix ℝ) =
      ∑ p ∈ Finset.univ.filter (fun p : ι × κ => σ (Sum.inl p.1) = Sum.inr p.2),
        sin (β p.2 + r p.1) ^ 2 := by
    simp only [chargeFun, charge_permMatrix_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_filter, Fintype.sum_prod_type]
  rw [hval]
  refine charge_matching_le β r hβ hr Φ hsum hΦ _ ?_ ?_
  · rintro ⟨s, i⟩ hp ⟨s', i'⟩ hq (h : s = s')
    have hp' : σ (Sum.inl s) = Sum.inr i := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have hq' : σ (Sum.inl s') = Sum.inr i' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    subst h
    have hii : i = i' := Sum.inr_injective (hp'.symm.trans hq')
    rw [hii]
  · rintro ⟨s, i⟩ hp ⟨s', i'⟩ hq (h : i = i')
    have hp' : σ (Sum.inl s) = Sum.inr i := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have hq' : σ (Sum.inl s') = Sum.inr i' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    subst h
    have hss : s = s' := Sum.inl_injective (σ.injective (hp'.trans hq'.symm))
    rw [hss]

theorem charge_bound_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ]
    (A : ι → κ → ℝ) (hA : ∀ s i, 0 ≤ A s i) (hcol : ∀ i, ∑ s, A s i = 1)
    (hrow : ∀ s, ∑ i, A s i ≤ 1) (β : κ → ℝ) (r : ι → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hr : ∀ s, 0 ≤ r s) (Φ : ℝ) (hsum : ∑ i, β i + ∑ s, r s ≤ Φ) (hΦ : Φ ≤ L) :
    ∑ s, ∑ i, A s i * sin (β i + r s) ^ 2 ≤ sin Φ ^ 2 := by
  have hM := charge_pad_mem A hA hcol hrow
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
  have hsub : {P | ∃ σ : Equiv.Perm (ι ⊕ κ), σ.permMatrix ℝ = P} ⊆
      {P | chargeFun β r P ≤ sin Φ ^ 2} := by
    rintro P ⟨σ, rfl⟩
    exact charge_perm_le β r hβ hr Φ hsum hΦ σ
  have hle := convexHull_min hsub (convex_halfSpace_le (charge_fun_isLinearMap β r) _) hM
  rw [← charge_fun_pad A β r]
  exact hle

end TightFrameZones
