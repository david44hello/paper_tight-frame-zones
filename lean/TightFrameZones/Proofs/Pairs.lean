/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Sections 5.2-5.3: moments, a pair's inverse Gram form, the block bound -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### Matchings: edges that meet are equal; flipping the block of one index -/

/-- Two edges of a matching that share an endpoint are equal. -/
private lemma edge_eq_of_meet {d : ℕ} (M : Matching d) {e f : Fin d × Fin d}
    (he : e ∈ M.edges) (hf : f ∈ M.edges)
    (h : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) : e = f := by
  by_contra hne
  have := M.disjoint e he f hf hne
  tauto

/-- The block of `i`: the index `i` and its partner, if `i` is matched. -/
private def InBlock {d : ℕ} (M : Matching d) (i k : Fin d) : Prop :=
  k = i ∨ (i, k) ∈ M.edges ∨ (k, i) ∈ M.edges

private instance {d : ℕ} (M : Matching d) (i k : Fin d) : Decidable (InBlock M i k) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The two ends of an edge lie in the same blocks. -/
private lemma inBlock_iff {d : ℕ} (M : Matching d) (i : Fin d) {a b : Fin d}
    (hab : (a, b) ∈ M.edges) : InBlock M i a ↔ InBlock M i b := by
  have hlt : a < b := M.lt _ hab
  unfold InBlock
  constructor
  · rintro (rfl | h | h)
    · exact Or.inr (Or.inl hab)
    · obtain ⟨-, h2⟩ := Prod.mk.inj (edge_eq_of_meet M h hab (by simp))
      subst h2
      exact absurd hlt (lt_irrefl _)
    · obtain ⟨-, h2⟩ := Prod.mk.inj (edge_eq_of_meet M h hab (by simp))
      exact Or.inl h2.symm
  · rintro (rfl | h | h)
    · exact Or.inr (Or.inr hab)
    · obtain ⟨h1, -⟩ := Prod.mk.inj (edge_eq_of_meet M h hab (by simp))
      exact Or.inl h1.symm
    · obtain ⟨h1, -⟩ := Prod.mk.inj (edge_eq_of_meet M h hab (by simp))
      subst h1
      exact absurd hlt (lt_irrefl _)

/-- Flip the signs on the block of `i`. -/
private def flipAt {d : ℕ} (M : Matching d) (i : Fin d) (s : Signs d) : Signs d :=
  fun k => if InBlock M i k then !s k else s k

private lemma flipAt_flipAt {d : ℕ} (M : Matching d) (i : Fin d) (s : Signs d) :
    flipAt M i (flipAt M i s) = s := by
  funext k
  unfold flipAt
  by_cases h : InBlock M i k <;> simp [h]

private lemma signVec_flipAt_of {d : ℕ} (M : Matching d) {i k : Fin d} (s : Signs d)
    (h : InBlock M i k) : signVec (flipAt M i s) k = -signVec s k := by
  unfold signVec flipAt
  rw [ite_eq_left h]
  cases s k <;> simp

private lemma signVec_flipAt_of_not {d : ℕ} (M : Matching d) {i k : Fin d} (s : Signs d)
    (h : ¬InBlock M i k) : signVec (flipAt M i s) k = signVec s k := by
  unfold signVec flipAt
  rw [ite_eq_right h]

/-! ### The sign patterns consistent with `τ` -/

/-- The sign patterns with `s_i s_j = τ_ij` on every edge. -/
private def consistent {d : ℕ} (M : Matching d) (τ : M.edges → Bool) : Finset (Signs d) :=
  Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
    signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1)

/-- Flipping a block keeps the products on the edges. -/
private lemma flipAt_mem {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (i : Fin d)
    {s : Signs d} (hs : s ∈ consistent M τ) : flipAt M i s ∈ consistent M τ := by
  simp only [consistent, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  intro e
  have hiff := inBlock_iff M i (a := e.1.1) (b := e.1.2) e.2
  by_cases h : InBlock M i e.1.1
  · rw [signVec_flipAt_of M s h, signVec_flipAt_of M s (hiff.mp h), neg_mul_neg]
    exact hs e
  · rw [signVec_flipAt_of_not M s h, signVec_flipAt_of_not M s (fun h' => h (hiff.mpr h'))]
    exact hs e

/-- A consistent pattern: `+` everywhere except the second end of each edge with `τ = -1`. -/
private def base {d : ℕ} (M : Matching d) (τ : M.edges → Bool) : Signs d :=
  fun k => !(decide (∃ e : M.edges, e.1.2 = k ∧ τ e = false))

private lemma base_mem {d : ℕ} (M : Matching d) (τ : M.edges → Bool) :
    base M τ ∈ consistent M τ := by
  simp only [consistent, Finset.mem_filter, Finset.mem_univ, true_and]
  intro e
  have hlt : e.1.1 < e.1.2 := M.lt e.1 e.2
  -- the first end of an edge is never a second end
  have h1 : base M τ e.1.1 = true := by
    simp only [base, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
    intro f hf _
    have := edge_eq_of_meet M f.2 e.2 (Or.inr (Or.inr (Or.inl hf)))
    rw [this] at hf
    exact absurd hf (ne_of_gt hlt)
  -- the second end carries `τ`
  have h2 : base M τ e.1.2 = τ e := by
    cases hτ : τ e
    · simp only [base, Bool.not_eq_false', decide_eq_true_eq]
      exact ⟨e, rfl, hτ⟩
    · simp only [base, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
      intro f hf hfτ
      have hfe : f = e := Subtype.ext (edge_eq_of_meet M f.2 e.2 (Or.inr (Or.inr (Or.inr hf))))
      rw [hfe, hτ] at hfτ
      exact Bool.noConfusion hfτ
  unfold signVec
  rw [h1, h2]
  cases τ e <;> simp

/-! ### The mean of `s_i s_j` over the consistent patterns -/

/-- `τ` extended by zero to all ordered pairs. -/
private def tauExt {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (p : Fin d × Fin d) : ℝ :=
  if h : p ∈ M.edges then (if τ ⟨p, h⟩ then 1 else -1) else 0

private lemma tauExt_of_not {d : ℕ} (M : Matching d) (τ : M.edges → Bool) {p : Fin d × Fin d}
    (h : p ∉ M.edges) : tauExt M τ p = 0 := by
  unfold tauExt
  rw [dite_eq_right h]

private lemma signVec_mul_self {d : ℕ} (s : Signs d) (i : Fin d) :
    signVec s i * signVec s i = 1 := by
  unfold signVec
  cases s i <;> simp

/-- An unmatched pair: flipping the block of `i` changes the sign of `s_i s_j`. -/
private lemma sum_sign_mul_eq_zero {d : ℕ} (M : Matching d) (τ : M.edges → Bool) {i j : Fin d}
    (hij : ¬InBlock M i j) : ∑ s ∈ consistent M τ, signVec s i * signVec s j = 0 := by
  have hii : InBlock M i i := Or.inl rfl
  refine Finset.sum_involution (fun s _ => flipAt M i s) ?_ ?_ ?_ ?_
  · intro s _
    rw [signVec_flipAt_of M s hii, signVec_flipAt_of_not M s hij]
    ring
  · intro s _ _ heq
    have h := congrFun heq i
    unfold flipAt at h
    rw [ite_eq_left hii] at h
    cases hs : s i <;> simp [hs] at h
  · exact fun s hs => flipAt_mem M τ i hs
  · exact fun s _ => flipAt_flipAt M i s

/-- The sum of `s_i s_j` over the consistent patterns, for every pair `(i, j)`. -/
private lemma sum_sign_mul {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (i j : Fin d) :
    ∑ s ∈ consistent M τ, signVec s i * signVec s j =
      (consistent M τ).card *
        ((if i = j then 1 else 0) + tauExt M τ (i, j) + tauExt M τ (j, i)) := by
  have hnot : ∀ k : Fin d, (k, k) ∉ M.edges := fun k hk => lt_irrefl k (M.lt _ hk)
  by_cases hij : i = j
  · subst hij
    rw [tauExt_of_not M τ (hnot i), ite_eq_left rfl]
    simp [signVec_mul_self]
  by_cases h1 : (i, j) ∈ M.edges
  · have h2 : (j, i) ∉ M.edges := fun h2 => lt_asymm (M.lt _ h1) (M.lt _ h2)
    have hs : ∀ s ∈ consistent M τ,
        signVec s i * signVec s j = if τ ⟨(i, j), h1⟩ then 1 else -1 := fun s hs =>
      (Finset.mem_filter.mp hs).2 ⟨(i, j), h1⟩
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, tauExt_of_not M τ h2,
      ite_eq_right hij]
    unfold tauExt
    rw [dite_eq_left h1]
    ring
  by_cases h2 : (j, i) ∈ M.edges
  · have hs : ∀ s ∈ consistent M τ,
        signVec s i * signVec s j = if τ ⟨(j, i), h2⟩ then 1 else -1 := fun s hs => by
      rw [mul_comm]
      exact (Finset.mem_filter.mp hs).2 ⟨(j, i), h2⟩
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, tauExt_of_not M τ h1,
      ite_eq_right hij]
    unfold tauExt
    rw [dite_eq_left h2]
    ring
  have hblk : ¬InBlock M i j := by
    unfold InBlock
    rintro (h | h | h)
    · exact hij h.symm
    · exact h1 h
    · exact h2 h
  rw [sum_sign_mul_eq_zero M τ hblk, tauExt_of_not M τ h1, tauExt_of_not M τ h2,
    ite_eq_right hij]
  ring

/-- The off-diagonal coefficients reassemble the sum over the edges. -/
private lemma sum_tauExt {d : ℕ} (M : Matching d) (τ : M.edges → Bool)
    (K : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    ∑ i, ∑ j, K i j * w i * w j * tauExt M τ (i, j) =
      ∑ e : M.edges, (if τ e then (1 : ℝ) else -1) * K e.1.1 e.1.2 * w e.1.1 * w e.1.2 := by
  let G : Fin d × Fin d → ℝ := fun p => K p.1 p.2 * w p.1 * w p.2 * tauExt M τ p
  calc ∑ i, ∑ j, K i j * w i * w j * tauExt M τ (i, j) = ∑ p : Fin d × Fin d, G p :=
        (Fintype.sum_prod_type' (fun i j => G (i, j))).symm
    _ = ∑ p ∈ M.edges, G p :=
        (Finset.sum_subset (Finset.subset_univ _)
          (fun p _ hp => by simp only [G, tauExt_of_not M τ hp, mul_zero])).symm
    _ = ∑ e : M.edges, G e.1 := (Finset.sum_coe_sort M.edges G).symm
    _ = _ := Finset.sum_congr rfl fun e _ => by
        simp only [G, tauExt, dite_eq_left e.2]
        ring

theorem moment_mean_proved {d : ℕ} (M : Matching d) (τ : M.edges → Bool)
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.transpose = K) (w : Fin d → ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
        signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1),
      ∑ i, ∑ j, K i j * (w i * signVec s i) * (w j * signVec s j)) /
      (Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
        signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1)).card =
      moment M τ K w := by
  change (∑ s ∈ consistent M τ, ∑ i, ∑ j, K i j * (w i * signVec s i) * (w j * signVec s j)) /
    ((consistent M τ).card : ℝ) = _
  have hKs : ∀ a b, K a b = K b a := fun a b => by
    rw [← Matrix.transpose_apply K a b, hK]
  have hcard : ((consistent M τ).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨base M τ, base_mem M τ⟩).ne'
  -- move the sum over signs inside, then use the mean of `s_i s_j`
  have hswap : ∑ s ∈ consistent M τ, ∑ i, ∑ j, K i j * (w i * signVec s i) * (w j * signVec s j)
      = (consistent M τ).card * ∑ i, ∑ j, K i j * w i * w j *
          ((if i = j then 1 else 0) + tauExt M τ (i, j) + tauExt M τ (j, i)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := sum_sign_mul M τ i j
    calc ∑ s ∈ consistent M τ, K i j * (w i * signVec s i) * (w j * signVec s j)
        = K i j * w i * w j * ∑ s ∈ consistent M τ, signVec s i * signVec s j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by rw [h]; ring
  rw [hswap, mul_div_cancel_left₀ _ hcard]
  -- split the coefficient: diagonal, edges `(i, j)`, edges `(j, i)`
  have hexp : ∀ i j, K i j * w i * w j *
      ((if i = j then 1 else 0) + tauExt M τ (i, j) + tauExt M τ (j, i)) =
      ((if i = j then K i j * w i * w j else 0) + K i j * w i * w j * tauExt M τ (i, j)) +
        K i j * w i * w j * tauExt M τ (j, i) := by
    intro i j
    split_ifs <;> ring
  have hsym : ∑ i, ∑ j, K i j * w i * w j * tauExt M τ (j, i) =
      ∑ i, ∑ j, K i j * w i * w j * tauExt M τ (i, j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hKs j i]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsym, sum_tauExt, moment]
  have hdiag : ∑ i, K i i * w i * w i = ∑ i, K i i * w i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hdiag]
  ring

/-! ### A pair: the explicit inverse of `[[1, c], [c, 1]]` -/

private lemma pair_inv (c : ℝ) (hc : 1 - c ^ 2 ≠ 0) :
    (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![1 / (1 - c ^ 2), -c / (1 - c ^ 2); -c / (1 - c ^ 2), 1 / (1 - c ^ 2)] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem pair_quadratic_proved (c : ℝ) (hc : |c| < 1) :
    min (![1, 1] ⬝ᵥ (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec ![1, 1])
        (![1, -1] ⬝ᵥ (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec ![1, -1]) =
      2 * (1 - |c|) / (1 - c ^ 2) ∧ 2 * (1 - |c|) / (1 - c ^ 2) = 2 / (1 + |c|) := by
  have habs := abs_lt.mp hc
  have hpos : 0 < 1 - c ^ 2 := by nlinarith
  have hpp : ![1, 1] ⬝ᵥ (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec ![1, 1] =
      2 * (1 - c) / (1 - c ^ 2) := by
    rw [pair_inv c hpos.ne']
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    field_simp
    ring
  have hpm : ![1, -1] ⬝ᵥ (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec ![1, -1] =
      2 * (1 + c) / (1 - c ^ 2) := by
    rw [pair_inv c hpos.ne']
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    field_simp
    ring
  rw [hpp, hpm]
  refine ⟨?_, ?_⟩
  · rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h, min_eq_left]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · rw [abs_of_nonpos h, min_eq_right, sub_neg_eq_add]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · have h1 : 0 < 1 + |c| := by positivity
    rw [div_eq_div_iff hpos.ne' h1.ne', ← sq_abs c]
    ring

/-! ### The block bound: the point `z_w = ∑ (G⁻¹ w)_i v_i` -/

/-- `z_w = ∑ (G⁻¹ w)_i v_i`. -/
private def zvec {d : ℕ} (v : Fin d → Vec D) (w : Fin d → ℝ) : Vec D :=
  ∑ i, ((gram v)⁻¹.mulVec w) i • v i

/-- Pairing a combination of the `v i` with `v j` applies the Gram matrix. -/
private lemma inner_sum_smul {d : ℕ} (v : Fin d → Vec D) (c : Fin d → ℝ) (j : Fin d) :
    ⟪v j, ∑ i, c i • v i⟫ = (gram v).mulVec c j := by
  simp only [inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, gram, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Gram matrix of independent vectors is invertible. -/
private lemma gram_det_isUnit {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v) :
    IsUnit (gram v).det := by
  have h : (Matrix.gram ℝ v).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hind
  exact isUnit_iff_ne_zero.mpr h

/-- `⟪v_j, z_w⟫ = w_j`. -/
private lemma inner_zvec {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) (j : Fin d) : ⟪v j, zvec v w⟫ = w j := by
  rw [zvec, inner_sum_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (gram_det_isUnit hind), Matrix.one_mulVec]

/-- `‖z_w‖² = w ⬝ G⁻¹ w`. -/
private lemma norm_zvec_sq {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) : ‖zvec v w‖ ^ 2 = w ⬝ᵥ (gram v)⁻¹.mulVec w := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪zvec v w, zvec v w⟫ = ∑ i, ((gram v)⁻¹.mulVec w) i * ⟪v i, zvec v w⟫ := by
    show ⟪∑ i, ((gram v)⁻¹.mulVec w) i • v i, zvec v w⟫ = _
    simp only [sum_inner, real_inner_smul_left]
  rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_zvec hind, mul_comm]

/-- `G⁻¹` is symmetric. -/
private lemma gram_inv_symm {d : ℕ} (v : Fin d → Vec D) (i j : Fin d) :
    (gram v)⁻¹ i j = (gram v)⁻¹ j i := by
  have hG : (gram v).transpose = gram v := by
    ext a b
    simp only [Matrix.transpose_apply, gram, Matrix.of_apply, real_inner_comm]
  rw [← Matrix.transpose_apply (gram v)⁻¹ j i, Matrix.transpose_nonsing_inv, hG]

/-! ### The block bound: geometry of two pairs -/

/-- The defining property of `cos γ`: `|⟪x, y⟫| ≤ cos γ ‖x‖ ‖y‖` across the two spans. -/
private lemma abs_inner_le_of_ub {V1 V2 : Submodule ℝ (Vec D)} {C : ℝ}
    (hC : C ∈ upperBounds {t | ∃ x ∈ V1, ∃ y ∈ V2, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫})
    {x y : Vec D} (hx : x ∈ V1) (hy : y ∈ V2) : |⟪x, y⟫| ≤ C * (‖x‖ * ‖y‖) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hunit : ∀ z : Vec D, 0 < ‖z‖ → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hz.ne']
  have key : ∀ y' ∈ V2, ‖y'‖ = ‖y‖ → ⟪x, y'⟫ ≤ C * (‖x‖ * ‖y‖) := by
    intro y' hy' hn
    have h := hC ⟨‖x‖⁻¹ • x, V1.smul_mem _ hx, ‖y'‖⁻¹ • y', V2.smul_mem _ hy', hunit x hxn,
      hunit y' (hn ▸ hyn), rfl⟩
    rw [real_inner_smul_left, real_inner_smul_right, hn, ← mul_assoc, ← mul_inv,
      inv_mul_le_iff₀ (by positivity)] at h
    linarith
  refine abs_le.mpr ⟨?_, key y hy rfl⟩
  have h := key (-y) (V2.neg_mem hy) (norm_neg y)
  rw [inner_neg_right] at h
  linarith

/-- `w = x + y` with `w ⟂ y`, `⟪w, x⟫² ≤ q ‖x‖²` and angle `cos γ = C` between `x` and `y`:
then `‖w‖² ≤ q / (1 - C²)`. Indeed `‖w‖² = ‖x‖² - ‖y‖² ≥ (1 - C²) ‖x‖²` and
`‖w‖⁴ = ⟪w, x⟫² ≤ q ‖x‖²`. -/
private lemma norm_sq_le_of_orth {x y : Vec D} {C q : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hq : 0 ≤ q) (hang : |⟪x, y⟫| ≤ C * (‖x‖ * ‖y‖)) (horth : ⟪x + y, y⟫ = 0)
    (hcs : ⟪x + y, x⟫ ^ 2 ≤ q * ‖x‖ ^ 2) : ‖x + y‖ ^ 2 ≤ q / (1 - C ^ 2) := by
  have hX := norm_nonneg x
  have hY := norm_nonneg y
  rw [inner_add_left, real_inner_self_eq_norm_sq] at horth
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm] at hcs
  rw [norm_add_sq_real]
  have hP : ⟪x, y⟫ = -‖y‖ ^ 2 := by linarith
  rw [hP] at hcs hang ⊢
  rw [abs_neg, abs_of_nonneg (sq_nonneg _)] at hang
  -- `‖y‖ ≤ C ‖x‖`
  have hYX : ‖y‖ ≤ C * ‖x‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have hYpos : 0 < ‖y‖ := lt_of_le_of_lt (mul_nonneg hC0 hX) hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hYpos]
  have hYX2 : ‖y‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hY hYX 2
  have hden : 0 < 1 - C ^ 2 := by nlinarith
  have hW : (1 - C ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by nlinarith
  rw [le_div_iff₀ hden]
  rcases eq_or_lt_of_le (sq_nonneg ‖x‖) with h0 | hpos
  · rw [← h0] at hW ⊢
    nlinarith
  · have hWnn : 0 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := le_trans (by positivity) hW
    have h1 : ‖x‖ ^ 2 * ((‖x‖ ^ 2 + 2 * -‖y‖ ^ 2 + ‖y‖ ^ 2) * (1 - C ^ 2)) ≤ ‖x‖ ^ 2 * q := by
      nlinarith [mul_le_mul_of_nonneg_left hW hWnn]
    exact le_of_mul_le_mul_left h1 hpos

/-- Cauchy-Schwarz for a unit pair with the sign `t` matching `c = ⟪p, p'⟫`:
`(a + t b)² ≤ 2 / (1 + |c|) ‖a p + b p'‖²`. -/
private lemma pair_cs {p p' : Vec D} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {t : ℝ} (ht : t ^ 2 = 1)
    (htc : t * ⟪p, p'⟫ = |⟪p, p'⟫|) (a b : ℝ) :
    (a + t * b) ^ 2 ≤ 2 / (1 + |⟪p, p'⟫|) * ‖a • p + b • p'‖ ^ 2 := by
  have hnorm : ‖a • p + b • p'‖ ^ 2 = a ^ 2 + 2 * a * b * ⟪p, p'⟫ + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hp, hp']
    ring
  have hle : |⟪p, p'⟫| ≤ 1 := by
    have := abs_real_inner_le_norm p p'
    rwa [hp, hp', one_mul] at this
  have hc : ⟪p, p'⟫ = t * |⟪p, p'⟫| := by
    rw [← htc, ← mul_assoc, ← sq, ht, one_mul]
  have key : 2 * (a ^ 2 + 2 * a * b * ⟪p, p'⟫ + b ^ 2) - (1 + |⟪p, p'⟫|) * (a + t * b) ^ 2 =
      (1 - |⟪p, p'⟫|) * (a - t * b) ^ 2 := by
    linear_combination (-2 * b ^ 2) * ht + (4 * a * b) * hc
  have hpos : 0 < 1 + |⟪p, p'⟫| := by positivity
  rw [hnorm, div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (a - t * b))]

/-- One block: `w = (a₀ p₀ + a₁ p₁) + (a₂ p₂ + a₃ p₃)` pairs to `(1, t, 0, 0)` with
`p₀, p₁, p₂, p₃`; then `‖w‖² ≤ (2 / (1 + |⟪p₀, p₁⟫|)) / (1 - C²)`. -/
private lemma block_core {p0 p1 p2 p3 w : Vec D} {C t a0 a1 a2 a3 : ℝ}
    (hp0 : ‖p0‖ = 1) (hp1 : ‖p1‖ = 1) (ht : t ^ 2 = 1) (htc : t * ⟪p0, p1⟫ = |⟪p0, p1⟫|)
    (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hang : |⟪a0 • p0 + a1 • p1, a2 • p2 + a3 • p3⟫| ≤
      C * (‖a0 • p0 + a1 • p1‖ * ‖a2 • p2 + a3 • p3‖))
    (hw : w = (a0 • p0 + a1 • p1) + (a2 • p2 + a3 • p3))
    (h0 : ⟪p0, w⟫ = 1) (h1 : ⟪p1, w⟫ = t) (h2 : ⟪p2, w⟫ = 0) (h3 : ⟪p3, w⟫ = 0) :
    ‖w‖ ^ 2 ≤ 2 / (1 + |⟪p0, p1⟫|) / (1 - C ^ 2) := by
  have hq : 0 ≤ 2 / (1 + |⟪p0, p1⟫|) := by positivity
  have horth : ⟪w, a2 • p2 + a3 • p3⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm p2 w,
      real_inner_comm p3 w, h2, h3]
    ring
  have hpair : ⟪w, a0 • p0 + a1 • p1⟫ = a0 + t * a1 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm p0 w,
      real_inner_comm p1 w, h0, h1]
    ring
  have hcs := pair_cs hp0 hp1 ht htc a0 a1
  rw [← hpair] at hcs
  rw [hw] at horth hcs ⊢
  exact norm_sq_le_of_orth hC0 hC1 hq hang horth hcs

/-- `0 ≤ cos γ < 1`: the spans of two disjoint pairs of independent vectors meet only at `0`. -/
private lemma cos_bounds {v : Fin 4 → Vec D} (hind : LinearIndependent ℝ v) {C : ℝ}
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} C) : 0 ≤ C ∧ C < 1 := by
  obtain ⟨x, hx, y, hy, hx1, hy1, hC⟩ := hγ.1
  have hneg := hγ.2 ⟨x, hx, -y, Submodule.neg_mem _ hy, hx1, by rw [norm_neg, hy1], rfl⟩
  rw [inner_neg_right, ← hC] at hneg
  refine ⟨by linarith, lt_of_le_of_ne ?_ ?_⟩
  · have := real_inner_le_norm x y
    rw [hx1, hy1, mul_one, ← hC] at this
    exact this
  · intro h1
    have hxy : x = y := by
      have h : ‖x - y‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hx1, hy1, ← hC, h1]
        norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h))
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨c, e, hce⟩ := Submodule.mem_span_pair.mp hy
    have hsum : ∑ i, ![a, b, -c, -e] i • v i = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_smul]
      calc a • v 0 + b • v 1 + -(c • v 2) + -(e • v 3)
          = (a • v 0 + b • v 1) - (c • v 2 + e • v 3) := by abel
        _ = 0 := by rw [hab, hce, hxy, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hsum
    have ha : a = 0 := h0 0
    have hb : b = 0 := h0 1
    rw [ha, hb, zero_smul, zero_smul, add_zero] at hab
    rw [← hab, norm_zero] at hx1
    exact zero_ne_one hx1

/-- `‖p - ⟪p, q⟫ q‖² = 1 - ⟪p, q⟫²` for unit vectors. -/
private lemma norm_sub_smul_sq {p q : Vec D} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - ⟪p, q⟫ • q‖ ^ 2 = 1 - ⟪p, q⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hp,
    hq]
  ring

/-- Two independent unit vectors have `⟪v₀, v₁⟫² < 1`. -/
private lemma one_sub_sq_pos {v : Fin 4 → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) : 0 < 1 - ⟪v 0, v 1⟫ ^ 2 := by
  rw [← norm_sub_smul_sq (hv 0) (hv 1)]
  refine pow_pos (norm_pos_iff.mpr fun h => ?_) 2
  have hsum : ∑ i, ![1, -⟪v 0, v 1⟫, 0, 0] i • v i = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_smul, one_smul, zero_smul,
      add_zero]
    rw [← sub_eq_add_neg, h]
  have h0 := Fintype.linearIndependent_iff.mp hind _ hsum 0
  exact one_ne_zero h0

/-- A vector pairing to `1` with `p` and `0` with `q` has `‖w‖² ≥ 1 / (1 - ⟪p, q⟫²)`. -/
private lemma norm_sq_ge {p q w : Vec D} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpos : 0 < 1 - ⟪p, q⟫ ^ 2) (h1 : ⟪p, w⟫ = 1) (h0 : ⟪q, w⟫ = 0) :
    1 / (1 - ⟪p, q⟫ ^ 2) ≤ ‖w‖ ^ 2 := by
  have hu : ⟪p - ⟪p, q⟫ • q, w⟫ = 1 := by
    rw [inner_sub_left, real_inner_smul_left, h1, h0]
    ring
  have hcs := real_inner_mul_inner_self_le (p - ⟪p, q⟫ • q) w
  rw [hu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_smul_sq hp hq] at hcs
  rw [div_le_iff₀ hpos]
  linarith

/-- `(G⁻¹)_ii = ‖z_{e_i}‖²`. -/
private lemma diag_eq_norm_sq {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (i : Fin d) : (gram v)⁻¹ i i = ‖zvec v (Pi.single i 1)‖ ^ 2 := by
  rw [norm_zvec_sq hind]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- The sign `t = ±1` with `t c = |c|`. -/
private def sgn (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1

private lemma sgn_sq (c : ℝ) : sgn c ^ 2 = 1 := by
  unfold sgn
  split_ifs <;> norm_num

private lemma sgn_mul (c : ℝ) : sgn c * c = |c| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]
    ring

theorem block_bound_proved (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1) (hind : LinearIndependent ℝ v)
    (M : Matching 4) (hM : M.edges = {(0, 1), (2, 3)}) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) :
    (∃ τ : M.edges → Bool, moment M τ (gram v)⁻¹ 1 ≤
      (2 / (1 + |⟪v 0, v 1⟫|) + 2 / (1 + |⟪v 2, v 3⟫|)) / (1 - cosγ ^ 2)) ∧
      (2 / (1 + |⟪v 0, v 1⟫|) + 2 / (1 + |⟪v 2, v 3⟫|)) / (1 - cosγ ^ 2) ≤ 4 / (1 - cosγ ^ 2) ∧
      2 / (1 - ⟪v 0, v 1⟫ ^ 2) ≤ (gram v)⁻¹.trace := by
  obtain ⟨hC0, hC1⟩ := cos_bounds hind hγ
  have hden : 0 < 1 - cosγ ^ 2 := by nlinarith
  set K := (gram v)⁻¹ with hKdef
  refine ⟨?_, ?_, ?_⟩
  · -- the signs `τ_01 = sgn c₁`, `τ_23 = sgn c₂`
    refine ⟨fun e => decide (0 ≤ ⟪v e.1.1, v e.1.2⟫), ?_⟩
    set t1 := sgn ⟪v 0, v 1⟫ with ht1
    set t2 := sgn ⟪v 2, v 3⟫ with ht2
    let G : Fin 4 × Fin 4 → ℝ := fun p =>
      (if decide (0 ≤ ⟪v p.1, v p.2⟫) = true then (1 : ℝ) else -1) * K p.1 p.2 *
        (1 : Fin 4 → ℝ) p.1 * (1 : Fin 4 → ℝ) p.2
    have hE : ∑ e : M.edges, G e.1 = t1 * K 0 1 + t2 * K 2 3 := by
      rw [Finset.sum_coe_sort M.edges G, hM, Finset.sum_pair (by decide)]
      simp [G, t1, t2, sgn]
    have hmom : moment M (fun e => decide (0 ≤ ⟪v e.1.1, v e.1.2⟫)) K 1 =
        (K 0 0 + K 1 1 + 2 * t1 * K 0 1) + (K 2 2 + K 3 3 + 2 * t2 * K 2 3) := by
      unfold moment
      rw [show ∑ e : M.edges, (if decide (0 ≤ ⟪v e.1.1, v e.1.2⟫) = true then (1 : ℝ) else -1) *
          K e.1.1 e.1.2 * (1 : Fin 4 → ℝ) e.1.1 * (1 : Fin 4 → ℝ) e.1.2 =
          ∑ e : M.edges, G e.1 from rfl, hE, Fin.sum_univ_four]
      simp only [Pi.one_apply]
      ring
    -- the two blocks
    have hQ1 : K 0 0 + K 1 1 + 2 * t1 * K 0 1 = ‖zvec v ![1, t1, 0, 0]‖ ^ 2 := by
      rw [norm_zvec_sq hind, ← hKdef]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      have hK : K 1 0 = K 0 1 := gram_inv_symm v 1 0
      have hs : t1 ^ 2 = 1 := sgn_sq _
      rw [hK]
      linear_combination (-K 1 1) * hs
    have hQ2 : K 2 2 + K 3 3 + 2 * t2 * K 2 3 = ‖zvec v ![0, 0, 1, t2]‖ ^ 2 := by
      rw [norm_zvec_sq hind, ← hKdef]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      have hK : K 3 2 = K 2 3 := gram_inv_symm v 3 2
      have hs : t2 ^ 2 = 1 := sgn_sq _
      rw [hK]
      linear_combination (-K 3 3) * hs
    have hsplit : ∀ z : Fin 4 → ℝ, zvec v z =
        ((K.mulVec z) 0 • v 0 + (K.mulVec z) 1 • v 1) +
          ((K.mulVec z) 2 • v 2 + (K.mulVec z) 3 • v 3) := fun z => by
      rw [zvec, Fin.sum_univ_four, ← hKdef]
      abel
    have hang : ∀ z : Fin 4 → ℝ,
        |⟪(K.mulVec z) 0 • v 0 + (K.mulVec z) 1 • v 1,
          (K.mulVec z) 2 • v 2 + (K.mulVec z) 3 • v 3⟫| ≤
        cosγ * (‖(K.mulVec z) 0 • v 0 + (K.mulVec z) 1 • v 1‖ *
          ‖(K.mulVec z) 2 • v 2 + (K.mulVec z) 3 • v 3‖) := fun z =>
      abs_inner_le_of_ub hγ.2 (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
        (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
    have hB1 : ‖zvec v ![1, t1, 0, 0]‖ ^ 2 ≤ 2 / (1 + |⟪v 0, v 1⟫|) / (1 - cosγ ^ 2) := by
      refine block_core (hv 0) (hv 1) (sgn_sq _) (sgn_mul _) hC0 hC1 (hang _) (hsplit _)
        ?_ ?_ ?_ ?_
      all_goals rw [inner_zvec hind]
      all_goals simp
      rfl
    have hB2 : ‖zvec v ![0, 0, 1, t2]‖ ^ 2 ≤ 2 / (1 + |⟪v 2, v 3⟫|) / (1 - cosγ ^ 2) := by
      refine block_core (p2 := v 0) (p3 := v 1) (a0 := (K.mulVec ![0, 0, 1, t2]) 2)
        (a1 := (K.mulVec ![0, 0, 1, t2]) 3) (a2 := (K.mulVec ![0, 0, 1, t2]) 0)
        (a3 := (K.mulVec ![0, 0, 1, t2]) 1) (hv 2) (hv 3) (sgn_sq _) (sgn_mul _) hC0 hC1
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [real_inner_comm, mul_comm (‖_‖)]
        exact hang _
      · rw [hsplit, add_comm]
      all_goals rw [inner_zvec hind]
      all_goals simp
      rfl
    rw [hmom, hQ1, hQ2, add_div]
    exact add_le_add hB1 hB2
  · -- `2 / (1 + |c|) ≤ 2`
    refine div_le_div_of_nonneg_right ?_ hden.le
    have h1 : 2 / (1 + |⟪v 0, v 1⟫|) ≤ 2 :=
      div_le_self (by norm_num) (by linarith [abs_nonneg ⟪v 0, v 1⟫])
    have h2 : 2 / (1 + |⟪v 2, v 3⟫|) ≤ 2 :=
      div_le_self (by norm_num) (by linarith [abs_nonneg ⟪v 2, v 3⟫])
    linarith
  · -- the trace: the first block alone gives `2 / (1 - c₁²)`
    have hpos := one_sub_sq_pos hv hind
    have hpos' : 0 < 1 - ⟪v 1, v 0⟫ ^ 2 := by rwa [real_inner_comm]
    have hz : ∀ i j : Fin 4, ⟪v j, zvec v (Pi.single i 1)⟫ = if j = i then 1 else 0 := by
      intro i j
      rw [inner_zvec hind, Pi.single_apply]
    have h00 : 1 / (1 - ⟪v 0, v 1⟫ ^ 2) ≤ K 0 0 := by
      rw [hKdef, diag_eq_norm_sq hind]
      exact norm_sq_ge (hv 0) (hv 1) hpos (by rw [hz]; simp) (by rw [hz]; simp)
    have h11 : 1 / (1 - ⟪v 0, v 1⟫ ^ 2) ≤ K 1 1 := by
      rw [hKdef, diag_eq_norm_sq hind, real_inner_comm]
      exact norm_sq_ge (hv 1) (hv 0) hpos' (by rw [hz]; simp) (by rw [hz]; simp)
    have h22 : 0 ≤ K 2 2 := by rw [hKdef, diag_eq_norm_sq hind]; positivity
    have h33 : 0 ≤ K 3 3 := by rw [hKdef, diag_eq_norm_sq hind]; positivity
    rw [Matrix.trace, Fin.sum_univ_four]
    simp only [Matrix.diag_apply]
    have : 2 / (1 - ⟪v 0, v 1⟫ ^ 2) = 1 / (1 - ⟪v 0, v 1⟫ ^ 2) + 1 / (1 - ⟪v 0, v 1⟫ ^ 2) := by
      ring
    linarith

end TightFrameZones
