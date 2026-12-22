/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.BasisBound
public import TightFrameZones.Defs.Matching
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Averages for Sections 5.2 and 6

* `f(t) = arcsin(t^{-1/2})` is convex on `[1, ∞)` and decreasing.
* The Jensen and Cauchy–Schwarz steps of Theorem 5.1, for any finite law.
* Fibers of the edge products of a matching, and of restrictions of signs to a sublist, all have the
  same size, so averaging over the fibers gives the uniform average. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped BigOperators

variable {D n : ℕ}

/-! ## The function `f` -/

/-- `arcsin` is convex on `[0, 1]`, since its derivative `1/√(1 - x²)` increases there. -/
theorem convexOn_arcsin_unit : ConvexOn ℝ (Icc 0 1) arcsin := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) continuous_arcsin.continuousOn
  · rw [interior_Icc]
    refine differentiableOn_arcsin.mono fun x hx => ?_
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(show (-1 : ℝ) < x by linarith [hx.1]).ne', hx.2.ne⟩
  · rw [interior_Icc, deriv_arcsin]
    intro x hx y hy hxy
    dsimp only
    apply one_div_le_one_div_of_le
    · apply Real.sqrt_pos.mpr
      nlinarith [hy.1, hy.2]
    · apply Real.sqrt_le_sqrt
      nlinarith [hx.1, hxy]

theorem rpow_neg_half_eq {t : ℝ} (ht : 0 < t) : t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹ := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]

/-- `t ↦ t^{-1/2}` is convex on `(0, ∞)`: it is `1/x` after the concave `√`. -/
theorem convexOn_rpow_neg_half : ConvexOn ℝ (Ioi 0) fun t : ℝ => t ^ (-(1 / 2 : ℝ)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hm : (0 : ℝ) < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  rw [rpow_neg_half_eq hm, rpow_neg_half_eq hx', rpow_neg_half_eq hy']
  have hc := strictConcaveOn_sqrt.concaveOn.2 (mem_Ici.mpr hx'.le) (mem_Ici.mpr hy'.le) ha hb hab
  simp only [smul_eq_mul] at hc
  have hsx := Real.sqrt_pos.mpr hx'
  have hsy := Real.sqrt_pos.mpr hy'
  have hpos : 0 < a * √x + b * √y := by
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hsx) (mul_nonneg hb hsy.le)
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hsy
  calc (√(a * x + b * y))⁻¹ ≤ (a * √x + b * √y)⁻¹ := inv_anti₀ hpos hc
    _ ≤ a * (√x)⁻¹ + b * (√y)⁻¹ := by
      have hinv := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (show √x ∈ Ioi (0 : ℝ) from hsx)
        (show √y ∈ Ioi (0 : ℝ) from hsy) ha hb hab
      simpa only [smul_eq_mul, zpow_neg_one] using hinv

theorem rpow_neg_half_mem {t : ℝ} (ht : 1 ≤ t) : t ^ (-(1 / 2 : ℝ)) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)⟩

/-- `f` is convex on `[1, ∞)`. -/
theorem convexOn_farc : ConvexOn ℝ (Ici 1) farc := by
  refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (1 : ℝ) ≤ x := hx
  have hy' : (1 : ℝ) ≤ y := hy
  have hx0 : x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have hy0 : y ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have h1 := convexOn_rpow_neg_half.2 hx0 hy0 ha hb hab
  have h2 := convexOn_arcsin_unit.2 (rpow_neg_half_mem hx') (rpow_neg_half_mem hy') ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold farc
  exact (arcsin_le_arcsin h1).trans h2

/-- `f` is decreasing. -/
theorem farc_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : farc y ≤ farc x :=
  arcsin_le_arcsin (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num))

/-- `f(t) = arcsin (1/√t)` for `t > 0`. -/
theorem farc_eq {t : ℝ} (ht : 0 < t) : farc t = arcsin (1 / √t) := by
  rw [farc, rpow_neg_half_eq ht, one_div]

/-! ## The Jensen and Cauchy–Schwarz steps for a finite law -/

/-- Jensen's step: if `r ≥ f(q) - b` with `q ≥ 1` on a law whose mean `q` is at most `X`, then the
mean of `[r - e]_+` is at least `[f(X) - E b - E e]_+`. -/
theorem avg_pos_farc {ι : Type*} (I : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ I, 0 ≤ w k)
    (hw1 : ∑ k ∈ I, w k = 1) (r q b e : ι → ℝ) (X : ℝ) (hq : ∀ k ∈ I, 1 ≤ q k)
    (hr : ∀ k ∈ I, farc (q k) - b k ≤ r k) (hX : ∑ k ∈ I, w k * q k ≤ X) :
    pos (farc X - ∑ k ∈ I, w k * b k - ∑ k ∈ I, w k * e k) ≤
      ∑ k ∈ I, w k * pos (r k - e k) := by
  have hmean : 1 ≤ ∑ k ∈ I, w k * q k := by
    calc (1 : ℝ) = ∑ k ∈ I, w k * 1 := by simp [hw1]
      _ ≤ ∑ k ∈ I, w k * q k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hq k hk) (hw k hk)
  have hJ : farc (∑ k ∈ I, w k * q k) ≤ ∑ k ∈ I, w k * farc (q k) := by
    simpa only [smul_eq_mul] using
      convexOn_farc.map_sum_le hw hw1 (fun k hk => mem_Ici.mpr (hq k hk))
  have hX' := farc_anti (by linarith) hX
  have hlin : ∑ k ∈ I, w k * (farc (q k) - b k - e k) ≤ ∑ k ∈ I, w k * pos (r k - e k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (hr k hk) (e k)).trans (le_max_left _ _)) (hw k hk)
  have hsplit : ∑ k ∈ I, w k * (farc (q k) - b k - e k) =
      ∑ k ∈ I, w k * farc (q k) - ∑ k ∈ I, w k * b k - ∑ k ∈ I, w k * e k := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hnn : 0 ≤ ∑ k ∈ I, w k * pos (r k - e k) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (le_max_right _ _)
  exact max_le (by linarith) hnn

/-- The Cauchy–Schwarz step: with `0 ≤ A ≤ 1`, `A ≥ 1 - √y`, `0 < C ≤ √z` and `r ≥ A/C` on a law
whose means of `y, z` are at most `Y, Z`, the mean of `[r - e]_+` is at least
`[[1 - √Y]_+² / √Z - E e]_+`. -/
theorem avg_pos_ratio {ι : Type*} (I : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ I, 0 ≤ w k)
    (hw1 : ∑ k ∈ I, w k = 1) (r A C y z e : ι → ℝ) (Y Z : ℝ)
    (hA0 : ∀ k ∈ I, 0 ≤ A k) (hA1 : ∀ k ∈ I, A k ≤ 1) (hAy : ∀ k ∈ I, 1 - √(y k) ≤ A k)
    (hC : ∀ k ∈ I, 0 < C k) (hCz : ∀ k ∈ I, C k ≤ √(z k))
    (hy : ∀ k ∈ I, 0 ≤ y k) (hz : ∀ k ∈ I, 0 ≤ z k) (hr : ∀ k ∈ I, A k / C k ≤ r k)
    (hY : ∑ k ∈ I, w k * y k ≤ Y) (hZ : ∑ k ∈ I, w k * z k ≤ Z) :
    pos (pos (1 - √Y) ^ 2 / √Z - ∑ k ∈ I, w k * e k) ≤ ∑ k ∈ I, w k * pos (r k - e k) := by
  -- The mean of `A` is at least `[1 - √Y]_+`.
  have hsqrtJ : ∑ k ∈ I, w k * √(y k) ≤ √(∑ k ∈ I, w k * y k) := by
    simpa only [smul_eq_mul] using
      strictConcaveOn_sqrt.concaveOn.le_map_sum hw hw1 (fun k hk => mem_Ici.mpr (hy k hk))
  have hEA : pos (1 - √Y) ≤ ∑ k ∈ I, w k * A k := by
    apply max_le
    · have h1 : ∑ k ∈ I, w k * (1 - √(y k)) ≤ ∑ k ∈ I, w k * A k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hAy k hk) (hw k hk)
      have h2 : ∑ k ∈ I, w k * (1 - √(y k)) = 1 - ∑ k ∈ I, w k * √(y k) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
      have h3 : √(∑ k ∈ I, w k * y k) ≤ √Y := Real.sqrt_le_sqrt hY
      linarith
    · exact Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (hA0 k hk)
  -- The mean of `A C` is at most `√Z`.
  have hEAC : ∑ k ∈ I, w k * (A k * C k) ≤ √Z := by
    have h1 : ∑ k ∈ I, w k * (A k * C k) ≤ ∑ k ∈ I, w k * √(z k) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (hC k hk).le (hA1 k hk)).trans (hCz k hk)) (hw k hk)
    have h2 : ∑ k ∈ I, w k * √(z k) ≤ √(∑ k ∈ I, w k * z k) := by
      simpa only [smul_eq_mul] using
        strictConcaveOn_sqrt.concaveOn.le_map_sum hw hw1 (fun k hk => mem_Ici.mpr (hz k hk))
    exact h1.trans (h2.trans (Real.sqrt_le_sqrt hZ))
  -- Cauchy–Schwarz: `(E A)² ≤ E(A/C) E(AC)`.
  have hCS : (∑ k ∈ I, w k * A k) ^ 2 ≤
      (∑ k ∈ I, w k * (A k / C k)) * ∑ k ∈ I, w k * (A k * C k) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq I (fun k => √(w k * (A k / C k)))
      (fun k => √(w k * (A k * C k)))
    have e1 : ∀ k ∈ I, √(w k * (A k / C k)) * √(w k * (A k * C k)) = w k * A k := by
      intro k hk
      have hC0 := (hC k hk).ne'
      rw [← Real.sqrt_mul (mul_nonneg (hw k hk) (div_nonneg (hA0 k hk) (hC k hk).le))]
      rw [show w k * (A k / C k) * (w k * (A k * C k)) = (w k * A k) ^ 2 by
        field_simp]
      exact Real.sqrt_sq (mul_nonneg (hw k hk) (hA0 k hk))
    have e2 : ∀ k ∈ I, √(w k * (A k / C k)) ^ 2 = w k * (A k / C k) := fun k hk =>
      Real.sq_sqrt (mul_nonneg (hw k hk) (div_nonneg (hA0 k hk) (hC k hk).le))
    have e3 : ∀ k ∈ I, √(w k * (A k * C k)) ^ 2 = w k * (A k * C k) := fun k hk =>
      Real.sq_sqrt (mul_nonneg (hw k hk) (mul_nonneg (hA0 k hk) (hC k hk).le))
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    exact h
  -- Hence the mean of `A/C` is at least `[1 - √Y]_+² / √Z`.
  have hR0 : 0 ≤ ∑ k ∈ I, w k * (A k / C k) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (div_nonneg (hA0 k hk) (hC k hk).le)
  have hratio : pos (1 - √Y) ^ 2 / √Z ≤ ∑ k ∈ I, w k * (A k / C k) := by
    rcases (Real.sqrt_nonneg Z).lt_or_eq with hZ0 | hZ0
    · rw [div_le_iff₀ hZ0]
      have hP0 : 0 ≤ pos (1 - √Y) := le_max_right _ _
      calc pos (1 - √Y) ^ 2 ≤ (∑ k ∈ I, w k * A k) ^ 2 := pow_le_pow_left₀ hP0 hEA 2
        _ ≤ (∑ k ∈ I, w k * (A k / C k)) * ∑ k ∈ I, w k * (A k * C k) := hCS
        _ ≤ (∑ k ∈ I, w k * (A k / C k)) * √Z := mul_le_mul_of_nonneg_left hEAC hR0
    · rw [← hZ0, div_zero]
      exact hR0
  have hlin : ∑ k ∈ I, w k * (A k / C k - e k) ≤ ∑ k ∈ I, w k * pos (r k - e k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (hr k hk) (e k)).trans (le_max_left _ _)) (hw k hk)
  have hsplit : ∑ k ∈ I, w k * (A k / C k - e k) =
      ∑ k ∈ I, w k * (A k / C k) - ∑ k ∈ I, w k * e k := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hnn : 0 ≤ ∑ k ∈ I, w k * pos (r k - e k) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (le_max_right _ _)
  exact max_le (by linarith) hnn

/-! ## Equal fibers -/

/-- Fibers of a map are equinumerous when for each value a permutation carries one fixed fiber
onto its fiber; then each fiber has `|α| / |β|` elements. -/
theorem card_fiber_mul_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β)
    (y₀ : β) (hφ : ∀ y, ∃ g : α ≃ α, ∀ s, φ (g s) = y ↔ φ s = y₀) (y : β) :
    (Finset.univ.filter (fun s => φ s = y)).card * Fintype.card β = Fintype.card α := by
  have hfib : ∀ y, (Finset.univ.filter (fun s => φ s = y)).card =
      (Finset.univ.filter (fun s => φ s = y₀)).card := by
    intro y
    obtain ⟨g, hg⟩ := hφ y
    have h : Finset.univ.filter (fun s => φ s = y) =
        (Finset.univ.filter (fun s => φ s = y₀)).map g.toEmbedding := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hs
        refine ⟨g.symm s, ?_, g.apply_symm_apply s⟩
        rw [← hg, g.apply_symm_apply]
        exact hs
      · rintro ⟨t, ht, rfl⟩
        exact (hg t).mpr ht
    rw [h, Finset.card_map]
  have htot : Fintype.card α = ∑ y : β, (Finset.univ.filter (fun s => φ s = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  rw [htot, Finset.sum_congr rfl fun y _ => hfib y, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hfib y, mul_comm]

/-- XOR with a fixed pattern: an involution of the sign patterns. -/
def xorPerm {d : ℕ} (a : Signs d) : Signs d ≃ Signs d :=
  Function.Involutive.toPerm (fun s i => Bool.xor (s i) (a i)) fun s => by
    funext i
    simp

theorem xorPerm_apply {d : ℕ} (a s : Signs d) (i : Fin d) :
    xorPerm a s i = Bool.xor (s i) (a i) := rfl

/-- The products `s_i s_j` on the edges of a matching, `true` for agreeing signs. -/
def edgeProducts {d : ℕ} (M : Matching d) (s : Signs d) : M.edges → Bool :=
  fun e => s e.1.1 == s e.1.2

theorem signVec_mul_eq_iff {d : ℕ} (s : Signs d) (i j : Fin d) (b : Bool) :
    signVec s i * signVec s j = (if b then 1 else -1) ↔ (s i == s j) = b := by
  unfold signVec
  generalize s i = x
  generalize s j = y
  cases x <;> cases y <;> cases b <;> norm_num

/-- The classes of `moment_mean` are the fibers of the edge products. -/
theorem class_filter_eq {d : ℕ} (M : Matching d) (τ : M.edges → Bool) :
    Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
      signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1) =
    Finset.univ.filter (fun s => edgeProducts M s = τ) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, signVec_mul_eq_iff, funext_iff,
    edgeProducts]

/-- Flip the first endpoint of every edge whose prescribed product is `false`. -/
def edgeFlip {d : ℕ} (M : Matching d) (y : M.edges → Bool) (i : Fin d) : Bool :=
  decide (∃ e : M.edges, e.1.1 = i ∧ y e = false)

theorem edgeFlip_fst {d : ℕ} (M : Matching d) (y : M.edges → Bool) (e : M.edges) :
    edgeFlip M y e.1.1 = !(y e) := by
  unfold edgeFlip
  cases hy : y e
  · simp only [Bool.not_false, decide_eq_true_eq]
    exact ⟨e, rfl, hy⟩
  · simp only [Bool.not_true, decide_eq_false_iff_not, not_exists, not_and]
    intro f hf
    have hfe : f = e := by
      by_contra hne
      exact (M.disjoint f.1 f.2 e.1 e.2 (fun h => hne (Subtype.ext h))).1 hf
    rw [hfe, hy]
    simp

theorem edgeFlip_snd {d : ℕ} (M : Matching d) (y : M.edges → Bool) (e : M.edges) :
    edgeFlip M y e.1.2 = false := by
  unfold edgeFlip
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro f hf
  by_cases hfe : f = e
  · subst hfe
    exact absurd hf (M.lt f.1 f.2).ne
  · exact absurd hf (M.disjoint f.1 f.2 e.1 e.2 (fun h => hfe (Subtype.ext h))).2.1

theorem edgeProducts_xor {d : ℕ} (M : Matching d) (y : M.edges → Bool) (s : Signs d) :
    edgeProducts M (xorPerm (edgeFlip M y) s) = y ↔ edgeProducts M s = fun _ => true := by
  simp only [funext_iff]
  refine forall_congr' fun e => ?_
  simp only [edgeProducts, xorPerm_apply, edgeFlip_fst, edgeFlip_snd, Bool.xor_false]
  generalize s e.1.1 = x
  generalize s e.1.2 = z
  generalize y e = c
  cases x <;> cases z <;> cases c <;> decide

/-- Each class of prescribed edge products has `2^d / 2^{|M|}` sign patterns. -/
theorem class_card {d : ℕ} (M : Matching d) (τ : M.edges → Bool) :
    ((Finset.univ.filter (fun s => edgeProducts M s = τ)).card : ℝ) =
      2 ^ d / 2 ^ M.edges.card := by
  have h := card_fiber_mul_card (edgeProducts M) (fun _ => true)
    (fun y => ⟨xorPerm (edgeFlip M y), edgeProducts_xor M y⟩) τ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at h
  rw [eq_div_iff (by positivity)]
  exact_mod_cast h

theorem restrict_xor {d m : ℕ} {κ : Fin d → Fin m} (hκ : Function.Injective κ) (y : Signs d)
    (s : Signs m) :
    (fun k => xorPerm (listSigns κ y) s (κ k)) = y ↔ (fun k => s (κ k)) = fun _ => false := by
  simp only [funext_iff]
  refine forall_congr' fun k => ?_
  simp only [xorPerm_apply, listSigns_apply hκ]
  generalize s (κ k) = x
  generalize y k = c
  cases x <;> cases c <;> decide

/-- Restricting uniform signs to an injective sublist gives uniform signs:
`∑_t H(t) = 2^d / 2^m ∑_s H(s ∘ κ)`. -/
theorem sum_restrict {d m : ℕ} {κ : Fin d → Fin m} (hκ : Function.Injective κ)
    (H : Signs d → ℝ) :
    ∑ t : Signs d, H t = 2 ^ d / 2 ^ m * ∑ s : Signs m, H (fun k => s (κ k)) := by
  have hN : ∀ t : Signs d,
      ((Finset.univ.filter (fun s : Signs m => (fun k => s (κ k)) = t)).card : ℝ) =
        2 ^ m / 2 ^ d := by
    intro t
    have h := card_fiber_mul_card (fun s : Signs m => fun k => s (κ k)) (fun _ => false)
      (fun y => ⟨xorPerm (listSigns κ y), restrict_xor hκ y⟩) t
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h
  have hfib : ∑ s : Signs m, H (fun k => s (κ k)) = ∑ t : Signs d, (2 ^ m / 2 ^ d) * H t := by
    rw [← Finset.sum_fiberwise Finset.univ (fun s : Signs m => fun k => s (κ k))
      (fun s => H (fun k => s (κ k)))]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hc : ∀ s ∈ Finset.univ.filter (fun s : Signs m => (fun k => s (κ k)) = t),
        H (fun k => s (κ k)) = H t := fun s hs => by rw [(Finset.mem_filter.mp hs).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hN]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Averaging over the classes of a matching: if each class mean of `G` is at least `P τ`, then
`2^{d-1} E_τ P ≤ (∑_s G s) / 2`. -/
theorem avgTau_le_half_sum {d : ℕ} (hd : 1 ≤ d) (M : Matching d) (G : Signs d → ℝ)
    (P : (M.edges → Bool) → ℝ)
    (hP : ∀ τ, P τ * (2 ^ d / 2 ^ M.edges.card) ≤
      ∑ s ∈ Finset.univ.filter (fun s => edgeProducts M s = τ), G s) :
    2 ^ (d - 1) * avgTau M P ≤ (∑ s, G s) / 2 := by
  have hsum : ∑ s, G s = ∑ τ, ∑ s ∈ Finset.univ.filter (fun s => edgeProducts M s = τ), G s :=
    (Finset.sum_fiberwise Finset.univ (edgeProducts M) G).symm
  have hle : (∑ τ, P τ) * (2 ^ d / 2 ^ M.edges.card) ≤ ∑ s, G s := by
    rw [hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun τ _ => hP τ
  have h2 : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hc : (0 : ℝ) < 2 ^ M.edges.card := by positivity
  have hid : 2 ^ (d - 1) * avgTau M P = (∑ τ, P τ) * (2 ^ d / 2 ^ M.edges.card) / 2 := by
    unfold avgTau
    rw [h2]
    field_simp
  rw [hid]
  linarith

end TightFrameZones
