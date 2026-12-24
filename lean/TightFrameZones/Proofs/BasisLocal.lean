/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.BasisBound
import Mathlib.Tactic.Linarith

/-! # Equation (12) with named maximal balls

If the maximal ball used in each live cell of the basis meets at most three omitted zones, Lemma 4.1
applies to it (case (i) of the lemma) whatever the number of omitted zones, and the packing bound
of Section 4.2 adds the pieces as in `basis_core`. The balls are given, so no approximation is
needed. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- §5, after (12): the bound with named maximal balls. -/
theorem basis_bound_local_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (_hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (_hind : LinearIndependent ℝ (sub u S))
    (hballs : ∀ s : Signs S.card, 0 < radius (sub u S) (sub β S) s →
      ∃ (p : Vec D) (e : Signs n), ‖p‖ = 1 ∧ (∀ k, e (S.orderEmbOfFin rfl k) = s k) ∧
        openCap p (radius (sub u S) (sub β S) s) ⊆ parentCell u β S e ∧
        (hits u β S p (radius (sub u S) (sub β S) s)).card ≤ 3) :
    PhiAtLeast u β ((∑ i, β i) +
      (∑ s : Signs S.card, pos (radius (sub u S) (sub β S) s - omitted β S)) / 2) := by
  set v : Fin S.card → Vec D := sub u S with hvdef
  set γ : Fin S.card → ℝ := sub β S with hγdef
  set F : Signs S.card → ℝ := fun s => pos (radius v γ s - omitted β S) with hFdef
  have hS2 : 2 ≤ S.card := by omega
  let k0 : Fin S.card := ⟨0, by omega⟩
  have hn : 1 ≤ n := (S.orderEmbOfFin rfl k0).pos
  have hE0 : 0 ≤ omitted β S := Finset.sum_nonneg fun i _ => (hb i).le
  have hγpos : ∀ k, 0 < γ k := fun k => hb _
  have hγL : ∀ k, γ k < L := fun k => hL _
  have hmem : ∀ k, S.orderEmbOfFin rfl k ∈ S := fun k => S.orderEmbOfFin_mem rfl k
  -- Each sign pair is counted twice in the full sum.
  have hrev : ∀ s, F (reverseSigns s) = F s := fun s => by
    show pos (radius v γ (reverseSigns s) - omitted β S) = pos (radius v γ s - omitted β S)
    rw [radius_neg_sign]
  have hsplit : ∑ s, F s =
      2 * ∑ s ∈ Finset.univ.filter (fun s : Signs S.card => s k0 = true), F s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Signs S.card => s k0 = true), two_mul]
    congr 1
    refine Finset.sum_nbij' reverseSigns reverseSigns ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simp [reverseSigns, hs]
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simp [reverseSigns, hs]
    · intro s _
      exact reverseSigns_reverseSigns s
    · intro s _
      exact reverseSigns_reverseSigns s
    · intro s _
      exact (hrev s).symm
  -- Only live representatives contribute.
  set T := Finset.univ.filter (fun s : Signs S.card => s k0 = true ∧ 0 < radius v γ s)
    with hTdef
  have hTsum : ∑ s ∈ T, F s =
      ∑ s ∈ Finset.univ.filter (fun s : Signs S.card => s k0 = true), F s := by
    apply Finset.sum_subset
    · intro s hs
      simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.1
    · intro s hs hsT
      simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hs hsT
      have hr : ¬ 0 < radius v γ s := fun h => hsT ⟨hs, h⟩
      have h0 : radius v γ s = 0 := le_antisymm (not_lt.mp hr) (radius_nonneg v γ s)
      show max (radius v γ s - omitted β S) 0 = 0
      rw [h0]
      exact max_eq_right (by linarith)
  have htarget : (∑ i, β i) + (∑ s, F s) / 2 = (∑ i, β i) + ∑ s ∈ T, F s := by
    rw [hsplit, hTsum]
    ring
  rw [htarget]
  -- The named balls of the live representatives.
  choose p e hp he hcap hhits using
    fun s : T => hballs s (Finset.mem_filter.mp s.2).2.2
  have hrpos : ∀ s : T, 0 < radius v γ s := fun s => (Finset.mem_filter.mp s.2).2.2
  have hrL : ∀ s : T, radius v γ s < L := by
    intro s
    have hle : radius v γ s ≤ L - γ k0 := by
      refine radius_le_of_forall (by linarith [hγL k0]) ?_
      intro x r _ hfit
      have h := hfit.2 k0
      linarith [angle_nonneg x (oriented v s k0)]
    linarith [hγpos k0]
  have hhits_out : ∀ (q : Vec D) (r : ℝ), hits u β S q r ⊆ Finset.univ.filter (· ∉ S) := by
    intro q r i hi
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have hloss : ∀ s : T, F s ≤
      pieceSum u β (hits u β S (p s) (radius v γ s)) (p s) (radius v γ s) := by
    intro s
    have h := lemma_4_1_loss_proved hD u hu β hb (fun i => (hL i).le) S hS2 (e s) (p s) (hp s)
      (radius v γ s) (hrpos s) (hrL s) (hcap s) (Or.inl (hhits s))
    refine le_trans ?_ h
    have hW : ∑ i ∈ hits u β S (p s) (radius v γ s), β i ≤ omitted β S :=
      Finset.sum_le_sum_of_subset_of_nonneg (hhits_out _ _) fun i _ _ => (hb i).le
    exact max_le_max (by linarith) le_rfl
  -- The packing bound over the representatives.
  let eqv := (Fintype.equivFin T).symm
  have hdist : ∀ j k : Fin (Fintype.card T), j ≠ k →
      ¬ (∀ i ∈ S, e (eqv j) i = e (eqv k) i) ∧ ¬ (∀ i ∈ S, e (eqv j) i = !(e (eqv k) i)) := by
    intro j k hjk
    constructor
    · intro h
      apply hjk
      apply eqv.injective
      apply Subtype.ext
      funext a
      have h' := h _ (hmem a)
      rwa [he, he] at h'
    · intro h
      have h' := h _ (hmem k0)
      rw [he, he] at h'
      have hj := (Finset.mem_filter.mp (eqv j).2).2.1
      have hk := (Finset.mem_filter.mp (eqv k).2).2.1
      rw [hj, hk] at h'
      exact Bool.noConfusion h'
  have hpack := packing_proved hD hn u hu β (fun i => (hb i).le) (fun i => (hL i).le) S
    (Finset.card_pos.mp (by omega)) (fun j => e (eqv j)) (fun j => p (eqv j))
    (fun j => radius v γ (eqv j)) (fun j => hp _) (fun j => ⟨hrpos _, hrL _⟩)
    (fun j => hcap _) hdist
  refine hpack.weaken ?_
  have h1 : ∑ j, F (eqv j) ≤ ∑ j, pieceSum u β (hits u β S (p (eqv j)) (radius v γ (eqv j)))
      (p (eqv j)) (radius v γ (eqv j)) := Finset.sum_le_sum fun j _ => hloss _
  have h2 : ∑ j, F (eqv j) = ∑ s : T, F s := Equiv.sum_comp eqv (fun s : T => F s)
  have h3 : ∑ s : T, F s = ∑ s ∈ T, F s := Finset.sum_coe_sort T F
  linarith

end TightFrameZones
