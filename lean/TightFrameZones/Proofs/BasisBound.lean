/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Packing
import Mathlib.Tactic.Linarith

/-! # Equation (12): the bound from a basis of poles

List `d = rank U` poles injectively by `σ`. For each sign pair on the listed zones take a nearly
maximal ball of its cell, one ball per pair. Lemma 4.1 bounds the pieces of each ball from below
and the packing bound of Section 4.2 adds them up. This gives `Φ ≥ B + ∑_s [r_s - E]_+ / 2` for
any `E` at least the total width of the unlisted zones. The listed poles need not be independent:
only their number enters, through hypothesis (i). -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- `PhiAtLeast` is monotone in the bound. -/
theorem PhiAtLeast.weaken {u : Fin n → Vec D} {β : Fin n → ℝ} {c c' : ℝ}
    (h : PhiAtLeast u β c) (hc : c' ≤ c) : PhiAtLeast u β c' :=
  ⟨h.1, fun C hC => hc.trans (h.2 C hC)⟩

/-- A bound that holds up to every positive multiple `κ ε` holds. -/
theorem PhiAtLeast.of_forall_sub {u : Fin n → Vec D} {β : Fin n → ℝ} {c κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ ε : ℝ, 0 < ε → PhiAtLeast u β (c - κ * ε)) : PhiAtLeast u β c := by
  refine ⟨(h 1 one_pos).1, fun C hC => ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → c - κ * ε ≤ (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 :=
    fun ε hε => (h ε hε).2 C hC
  generalize (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 = Φ at key ⊢
  by_contra hlt
  push Not at hlt
  have h1 := key ((c - Φ) / (κ + 1)) (div_pos (by linarith) (by linarith))
  have h2 : κ * ((c - Φ) / (κ + 1)) < c - Φ := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The sign pattern on all poles that reads `s` on the listed poles and `false` elsewhere. -/
def listSigns {d : ℕ} (σ : Fin d → Fin n) (s : Signs d) : Signs n :=
  Function.extend σ s fun _ => false

theorem listSigns_apply {d : ℕ} {σ : Fin d → Fin n} (hσ : Function.Injective σ) (s : Signs d)
    (k : Fin d) : listSigns σ s (σ k) = s k :=
  hσ.extend_apply s _ k

theorem oriented_listSigns {d : ℕ} (u : Fin n → Vec D) {σ : Fin d → Fin n}
    (hσ : Function.Injective σ) (s : Signs d) (k : Fin d) :
    oriented u (listSigns σ s) (σ k) = oriented (fun k => u (σ k)) s k := by
  simp only [oriented, listSigns_apply hσ]

/-- A cell of the listed zones lies in the parent cell of the listed indices. -/
theorem cell_subset_parentCell (u : Fin n → Vec D) (β : Fin n → ℝ) {d : ℕ} {σ : Fin d → Fin n}
    (hσ : Function.Injective σ) (s : Signs d) :
    cell (fun k => u (σ k)) (fun k => β (σ k)) s ⊆
      parentCell u β (Finset.univ.image σ) (listSigns σ s) := by
  intro y hy
  refine ⟨hy.1, fun i hi => ?_⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
  rw [oriented_listSigns u hσ]
  exact hy.2 k

/-- A live sign pattern has fitting balls of radius as close to its radius as we like. -/
theorem exists_fits_near {d : ℕ} (v : Fin d → Vec D) (γ : Fin d → ℝ) (s : Signs d)
    (hr : 0 < radius v γ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ x t, 0 < t ∧ radius v γ s - ε < t ∧ Fits v γ s x t := by
  have hlt : max 0 (radius v γ s - ε) <
      sSup {r : ℝ | r = 0 ∨ (0 < r ∧ ∃ x : Vec D, Fits v γ s x r)} :=
    max_lt hr (by show radius v γ s - ε < radius v γ s; linarith)
  obtain ⟨t, ht, hbt⟩ := exists_lt_of_lt_csSup (by exact ⟨0, Or.inl rfl⟩) hlt
  rcases ht with rfl | ⟨htpos, x, hx⟩
  · exact (lt_irrefl _ ((le_max_left _ _).trans_lt hbt)).elim
  · exact ⟨x, t, htpos, lt_of_le_of_lt (le_max_right _ _) hbt, hx⟩

/-- Equation (12) for an injective list `σ` of `d` poles and any `E` at least the total width of
the unlisted zones. -/
theorem basis_core (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) {d : ℕ} (σ : Fin d → Fin n)
    (hσ : Function.Injective σ) (hd : 2 ≤ d) (hcase : n - d ≤ 3 ∨ FirstFailure u β) (E : ℝ)
    (hE : ∑ i ∈ Finset.univ.filter (· ∉ Finset.univ.image σ), β i ≤ E) :
    PhiAtLeast u β ((∑ i, β i) +
      (∑ s : Signs d, pos (radius (fun k => u (σ k)) (fun k => β (σ k)) s - E)) / 2) := by
  set S : Finset (Fin n) := Finset.univ.image σ with hSdef
  set v : Fin d → Vec D := fun k => u (σ k) with hvdef
  set γ : Fin d → ℝ := fun k => β (σ k) with hγdef
  set F : Signs d → ℝ := fun s => pos (radius v γ s - E) with hFdef
  let k0 : Fin d := ⟨0, by omega⟩
  have hn : 1 ≤ n := (σ k0).pos
  have hScard : S.card = d := by
    rw [hSdef, Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin]
  have hS2 : 2 ≤ S.card := by omega
  have hE0 : 0 ≤ E := le_trans (Finset.sum_nonneg fun i _ => (hb i).le) hE
  -- Each sign pair is counted twice in the full sum.
  have hrev : ∀ s, F (reverseSigns s) = F s := fun s => by
    show pos (radius v γ (reverseSigns s) - E) = pos (radius v γ s - E)
    rw [radius_neg_sign]
  have hsplit : ∑ s, F s = 2 * ∑ s ∈ Finset.univ.filter (fun s : Signs d => s k0 = true), F s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Signs d => s k0 = true),
      two_mul]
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
  set T := Finset.univ.filter (fun s : Signs d => s k0 = true ∧ 0 < radius v γ s) with hTdef
  have hTsum : ∑ s ∈ T, F s =
      ∑ s ∈ Finset.univ.filter (fun s : Signs d => s k0 = true), F s := by
    apply Finset.sum_subset
    · intro s hs
      simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.1
    · intro s hs hsT
      simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hs hsT
      have hr : ¬ 0 < radius v γ s := fun h => hsT ⟨hs, h⟩
      have h0 : radius v γ s = 0 := le_antisymm (not_lt.mp hr) (radius_nonneg v γ s)
      show max (radius v γ s - E) 0 = 0
      rw [h0]
      exact max_eq_right (by linarith)
  have htarget : (∑ i, β i) + (∑ s, F s) / 2 = (∑ i, β i) + ∑ s ∈ T, F s := by
    rw [hsplit, hTsum]
    ring
  rw [htarget]
  refine PhiAtLeast.of_forall_sub (κ := (T.card : ℝ)) (Nat.cast_nonneg _) fun ε hε => ?_
  -- Nearly maximal balls, one for each live representative.
  have hball : ∀ s : T, ∃ x t, 0 < t ∧ radius v γ s - ε < t ∧ Fits v γ s x t :=
    fun s => exists_fits_near v γ s (Finset.mem_filter.mp s.2).2.2 hε
  choose x t htpos htlt hfit using hball
  have hvu : ∀ k, ‖v k‖ = 1 := fun k => hu (σ k)
  have hγ0 : ∀ k, 0 ≤ γ k := fun k => (hb (σ k)).le
  have hγL : ∀ k, γ k ≤ L := fun k => (hL (σ k)).le
  have hγpos : ∀ k, 0 < γ k := fun k => hb (σ k)
  have hcap : ∀ s : T, openCap (x s) (t s) ⊆ parentCell u β S (listSigns σ s) := fun s =>
    ((cap_fits_iff hD hvu hγ0 hγL (hfit s).1 (htpos s)).mpr (hfit s)).trans
      (cell_subset_parentCell u β hσ s)
  have htL : ∀ s : T, t s < L := fun s => by
    have h := (hfit s).2 k0
    linarith [angle_nonneg (x s) (oriented v s k0), hγpos k0]
  -- Lemma 4.1 for each ball; the hitting zones are unlisted.
  have hhits_out : ∀ (p : Vec D) (r : ℝ), hits u β S p r ⊆ Finset.univ.filter (· ∉ S) := by
    intro p r i hi
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have hcase' : ∀ (p : Vec D) (r : ℝ), (hits u β S p r).card ≤ 3 ∨ FirstFailure u β := by
    intro p r
    rcases hcase with h | h
    · left
      refine (Finset.card_le_card (hhits_out p r)).trans ?_
      have h1 : Finset.univ.filter (· ∉ S) = Sᶜ := by
        ext i
        simp
      rw [h1, Finset.card_compl, Fintype.card_fin, hScard]
      exact h
    · exact Or.inr h
  have hloss : ∀ s : T, pos (t s - E) ≤ pieceSum u β (hits u β S (x s) (t s)) (x s) (t s) := by
    intro s
    have h := lemma_4_1_loss_proved hD u hu β hb (fun i => (hL i).le) S hS2 (listSigns σ s)
      (x s) (hfit s).1 (t s) (htpos s) (htL s) (hcap s) (hcase' _ _)
    refine le_trans ?_ h
    have hW : ∑ i ∈ hits u β S (x s) (t s), β i ≤ E :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hhits_out _ _) fun i _ _ => (hb i).le).trans hE
    exact max_le_max (by linarith) le_rfl
  -- The packing bound over the representatives.
  let eqv := (Fintype.equivFin T).symm
  have hdist : ∀ j k : Fin (Fintype.card T), j ≠ k →
      ¬ (∀ i ∈ S, listSigns σ (eqv j : Signs d) i = listSigns σ (eqv k : Signs d) i) ∧
      ¬ (∀ i ∈ S, listSigns σ (eqv j : Signs d) i = !(listSigns σ (eqv k : Signs d) i)) := by
    intro j k hjk
    constructor
    · intro h
      apply hjk
      apply eqv.injective
      apply Subtype.ext
      funext a
      have h' := h (σ a) (Finset.mem_image_of_mem σ (Finset.mem_univ a))
      rwa [listSigns_apply hσ, listSigns_apply hσ] at h'
    · intro h
      have h' := h (σ k0) (Finset.mem_image_of_mem σ (Finset.mem_univ k0))
      rw [listSigns_apply hσ, listSigns_apply hσ] at h'
      have hj := (Finset.mem_filter.mp (eqv j).2).2.1
      have hk := (Finset.mem_filter.mp (eqv k).2).2.1
      rw [hj, hk] at h'
      exact Bool.noConfusion h'
  have hpack := packing_proved hD hn u hu β (fun i => (hb i).le) (fun i => (hL i).le) S
    (Finset.card_pos.mp (by omega)) (fun j => listSigns σ (eqv j : Signs d))
    (fun j => x (eqv j)) (fun j => t (eqv j)) (fun j => (hfit (eqv j)).1)
    (fun j => ⟨htpos _, htL _⟩) (fun j => hcap _) hdist
  refine hpack.weaken ?_
  have h1 : ∑ j, pos (t (eqv j) - E) ≤ ∑ j, pieceSum u β (hits u β S (x (eqv j)) (t (eqv j)))
      (x (eqv j)) (t (eqv j)) := Finset.sum_le_sum fun j _ => hloss _
  have h2 : ∑ j, pos (t (eqv j) - E) = ∑ s : T, pos (t s - E) :=
    Equiv.sum_comp eqv (fun s => pos (t s - E))
  have h3 : ∀ s : T, F s - ε ≤ pos (t s - E) := by
    intro s
    have := htlt s
    show max (radius v γ s - E) 0 - ε ≤ max (t s - E) 0
    rcases le_total (radius v γ s - E) 0 with h | h
    · rw [max_eq_right h]
      linarith [le_max_right (t s - E) 0]
    · rw [max_eq_left h]
      linarith [le_max_left (t s - E) 0]
  have h4 : ∑ s : T, (F s - ε) = ∑ s ∈ T, F s - T.card * ε := by
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort T F, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  have h5 := Finset.sum_le_sum fun (s : T) (_ : s ∈ Finset.univ) => h3 s
  linarith

/-- Equation (12). -/
theorem basis_bound_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (_hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (_hind : LinearIndependent ℝ (sub u S))
    (hcase : n - poleRank u ≤ 3 ∨ FirstFailure u β) :
    PhiAtLeast u β ((∑ i, β i) +
      (∑ s : Signs S.card, pos (radius (sub u S) (sub β S) s - omitted β S)) / 2) :=
  basis_core hD u hu β hb hL (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl).injective
    (by rw [hS]; exact hd) (by rw [hS]; exact hcase) (omitted β S)
    (by rw [Finset.image_orderEmbOfFin_univ]; exact le_rfl)

end TightFrameZones
