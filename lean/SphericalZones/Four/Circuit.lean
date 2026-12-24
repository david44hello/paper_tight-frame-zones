/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact shifts and the signs of the four triangular ghosts -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

structure Circuit (v : Fin 4 → Vec d) (b p : Fin 4 → ℝ) : Prop extends Selected v b where
  weights : ∀ i, 0 < p i
  relation : ∑ i, p i • v i = 0

variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {e : Signs 4}
    {x : Vec d} {r : ℝ} {k : Fin 4}

theorem Circuit.missing (h : Circuit v b p) : ¬Feasible v b allPlus :=
  infeasible_of_sum h.toSelected (fun i => (h.weights i).le) ⟨0, h.weights 0⟩
    (by simpa only [oriented, allPlus, ite_true] using h.relation)

theorem Circuit.feasible (h : Circuit v b p) (h₁ : e ≠ allPlus)
    (h₂ : e ≠ reverseSigns allPlus) : Feasible v b e :=
  feasible_except h.toSelected h.missing h₁ h₂

/-- When all inequalities are equalities, the null direction can be added
until some negative wall disappears from the radial representation. -/
theorem Circuit.shift (h : Circuit v b p) (hf : Contact v b e x r a)
    (ht : ∀ i, ⟪oriented v e i, x⟫ = sin (b i + r)) (hne : ∃ i, e i = false) :
    ∃ a' : Fin 4 → ℝ, Contact v b e x r a' ∧ ∃ i, e i = false ∧ a' i = 0 := by
  let N := Finset.univ.filter (fun i => e i = false)
  have hN : N.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := N.exists_min_image (fun i => a i / p i) hN
  have hj' := (Finset.mem_filter.mp hj).2
  let t := a j / p j
  have ht0 : 0 ≤ t := div_nonneg (hf.nonneg j) (h.weights j).le
  let a' := fun i => a i + t * coeff e p i
  have hnon (i) : 0 ≤ a' i := by
    cases hei : e i with
    | true =>
      simp only [a', coeff, hei, ite_true]
      exact add_nonneg (hf.nonneg i) (mul_nonneg ht0 (h.weights i).le)
    | false =>
      have hle : t ≤ a i / p i := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩)
      simp only [a', coeff, hei, Bool.false_eq_true, ite_false, mul_neg]
      linarith [(le_div_iff₀ (h.weights i)).mp hle]
  have hr : ∑ i, a' i • oriented v e i = x := by
    have hterm (i) : coeff e p i • oriented v e i = p i • v i := by
      unfold coeff oriented
      split <;> simp
    simp_rw [a', add_smul, mul_smul, hterm, Finset.sum_add_distrib,
      ← Finset.smul_sum, h.relation, hf.radial, smul_zero, add_zero]
  have hs : ∑ i, a' i * sin (b i + r) = 1 := by
    simp_rw [← ht, ← real_inner_smul_left, ← sum_inner, hr, real_inner_self_eq_norm_sq, hf.fit.1]
    norm_num
  refine ⟨a', ⟨hf.fit, hnon, hs, hr⟩, j, hj', ?_⟩
  simp [a', coeff, hj', t, div_mul_cancel₀ _ (h.weights j).ne']

theorem Circuit.ghost_omission (h : Circuit v b p) (hg : Ghost v b e) :
    ∃ x a, Contact v b e x 0 a ∧ ∃ i, a i = 0 := by
  obtain ⟨x, a, ha⟩ := contact_at_radius (by decide) h.unit h.pos hg.1
  rw [hg.2] at ha
  by_cases ha0 : ∃ i, a i = 0
  · exact ⟨x, a, ha, ha0⟩
  have ht (i) := ha.tight h.unit (fun j => (h.pos j).le) le_rfl
    (i := i) fun h => ha0 ⟨_, h⟩
  have hn : ∃ i, e i = false := by
    by_contra! he
    have heq : e = allPlus := by funext i; simpa [allPlus] using he i
    exact h.missing (heq ▸ hg.1)
  obtain ⟨c, hc, i, _, hi⟩ := h.shift ha ht hn
  exact ⟨x, c, hc, i, hi⟩

/-- The opposite orientation at an omitted wall is infeasible because the
other supported inequalities already determine the unit center. -/
theorem Circuit.omit_shape (h : Circuit v b p) (ha : Contact v b e x 0 a) (hk : a k = 0) :
    e = singleMinus k ∨ e = reverseSigns (singleMinus k) := by
  let f := Function.update e k (!(e k))
  have hno : ¬Feasible v b f := by
    rintro ⟨y, hy⟩
    have hxy : x = y := by
      apply ha.determine hy.1.le
      intro i hi
      have hik : i ≠ k := by rintro rfl; exact hi hk
      have hi' := fit_inner h.unit (fun j => (h.pos j).le) le_rfl hy i
      simpa only [oriented, f, Function.update_of_ne hik] using hi'
    subst y
    have h₁ := signed_positive h.toSelected ha.fit k
    have h₂ := signed_positive h.toSelected hy k
    have heq : oriented v f k = -oriented v e k := by
      simp only [oriented, f, Function.update_self]
      cases he : e k <;> simp
    rw [heq, inner_neg_left] at h₂
    linarith
  have hm : f = allPlus ∨ f = reverseSigns allPlus := by
    by_contra! hne
    exact hno (h.feasible hne.1 hne.2)
  rcases hm with h₁ | h₂
  · left
    funext i
    have hh := congrFun h₁ i
    by_cases hi : i = k
    · subst i
      simpa [f, singleMinus, allPlus] using hh
    · simpa [f, hi, singleMinus, allPlus] using hh
  · right
    funext i
    have hh := congrFun h₂ i
    by_cases hi : i = k
    · subst i
      simpa [f, singleMinus, reverseSigns, allPlus] using hh
    · simpa [f, hi, singleMinus, reverseSigns, allPlus] using hh

theorem Circuit.ghost_shape (h : Circuit v b p) (he : Ghost v b e) :
    ∃ i, e = singleMinus i ∨ e = reverseSigns (singleMinus i) := by
  obtain ⟨x, a, ha, i, hi⟩ := h.ghost_omission he
  exact ⟨i, h.omit_shape ha hi⟩

def chooseSign (e : Signs 4) : Signs 4 := if e 0 then e else reverseSigns e

theorem Circuit.all_ghosts (h : Circuit v b p) (k : Fin 4) : Ghost v b (singleMinus k) := by
  let S := Finset.univ.image (fun i => chooseSign (singleMinus i))
  have hsub : ghostPairs v b ⊆ S := by
    intro f hf
    obtain ⟨hf₀, hg⟩ := mem_ghostPairs.mp hf
    obtain ⟨j, he⟩ := h.ghost_shape hg
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rcases he with rfl | rfl
    · simp [chooseSign, hf₀]
    · have hn : singleMinus j 0 = false := by simpa [reverseSigns] using hf₀
      simp [chooseSign, hn]
  have hs : S.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have heq := Finset.eq_of_subset_of_card_le hsub (hs.trans h.four_ghost_pairs)
  have hk : chooseSign (singleMinus k) ∈ ghostPairs v b := by
    rw [heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hg := (mem_ghostPairs.mp hk).2
  unfold chooseSign at hg
  split at hg
  · exact hg
  · simpa only [reverseSigns_reverseSigns] using hg.reverse

end SphericalZones.Four
