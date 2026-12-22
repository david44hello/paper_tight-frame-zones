/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TightFrameZones.Defs.Matching
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TightFrameZones.Proofs.Cuts
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.Linarith

/-! # Freeze 5 proofs (StepsH3), helper h5geom -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Signs, caps and components -/

/-- Two oriented sides that both clear a zone of half-width in `[0, L]` carry the same sign. -/
private lemma sign_eq_of_side {u : Fin n → Vec D} {β : Fin n → ℝ} (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) {e f : Signs n} {i : Fin n} {x : Vec D}
    (he : sin (β i) < ⟪oriented u e i, x⟫) (hf : sin (β i) < ⟪oriented u f i, x⟫) :
    e i = f i := by
  by_contra hne
  have hopp : oriented u f i = -oriented u e i := by
    unfold oriented
    cases hfi : f i <;> cases hei : e i <;> simp [hfi, hei] at hne ⊢
  rw [hopp, inner_neg_left] at hf
  linarith [wall_sin_nonneg hb hL i]

/-- Parent cells sharing a point carry the same signs on `S`. -/
private lemma parent_signs_eq {u : Fin n → Vec D} {β : Fin n → ℝ} (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) {S : Finset (Fin n)} {e f : Signs n} {x : Vec D}
    (he : x ∈ parentCell u β S e) (hf : x ∈ parentCell u β S f) : ∀ i ∈ S, e i = f i :=
  fun i hi => sign_eq_of_side hb hL (he.2 i hi) (hf.2 i hi)

/-- Every component is the cell of some sign pattern. -/
private lemma component_cell {u : Fin n → Vec D} {β : Fin n → ℝ} (hn : 1 ≤ n)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {K : Set (Vec D)} (hK : K ∈ components u β) :
    ∃ f, K = cell u β f := by
  obtain ⟨x, hx, rfl⟩ := hK
  obtain ⟨f, hf⟩ := exists_cell_of_uncovered hx
  exact ⟨f, component_eq_cell hn hb hL hf⟩

/-- For unit vectors the open side `sin (L - r) < ⟪q, x⟫` is the open cap `A(q, r)`. -/
private lemma side_iff_cap {q x : Vec D} {r : ℝ} (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hr : 0 < r)
    (hrL : r < L) : sin (L - r) < ⟪q, x⟫ ↔ x ∈ openCap q r := by
  rw [angle_side_iff hx hq (by linarith) (by linarith), angle_comm]
  exact ⟨fun h => ⟨hx, by linarith⟩, fun h => by linarith [h.2]⟩

/-- A cap `A(x, ρ)` inside `A(p, r)` has `angle p x + ρ ≤ r`. -/
private lemma angle_add_le_of_cap_cap (hD : 2 ≤ D) {p x : Vec D} {r ρ : ℝ} (hp : ‖p‖ = 1)
    (hx : ‖x‖ = 1) (hr : 0 < r) (hrL : r < L) (hρ : 0 < ρ) (h : openCap x ρ ⊆ openCap p r) :
    angle p x + ρ ≤ r := by
  have hside : openCap x ρ ⊆ {y | sin (L - r) < ⟪p, y⟫} := fun y hy =>
    (side_iff_cap hp (h hy).1 hr hrL).mpr (h hy)
  have := angle_add_le_of_cap_subset hD hx hp (by linarith) (by linarith) hρ hside
  rw [angle_comm]
  linarith

/-! ## Proposition 3.2: the touching balls of a lune -/

theorem lune_touching_balls_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (a b : Fin n)
    (hsep : β a + β b < angle (u a) (u b) ∧ β a + β b < angle (u a) (-u b)) :
    (L - β a - (angle (u a) (-u b) - β a - β b) / 2) +
        (L - β b - (angle (u a) (-u b) - β a - β b) / 2) = π - angle (u a) (-u b) ∧
      (∃ x : Vec D, ‖x‖ = 1 ∧
        angle (u a) x = L - β a - (angle (u a) (-u b) - β a - β b) / 2 ∧
        angle (u b) x = L - β b - (angle (u a) (-u b) - β a - β b) / 2) ∧
      openCap (u a) (L - β a - (angle (u a) (-u b) - β a - β b) / 2) ∩
        openCap (u b) (L - β b - (angle (u a) (-u b) - β a - β b) / 2) = ∅ ∧
      2 * (β a + β b + (angle (u a) (-u b) - β a - β b) / 2) < π := by
  obtain ⟨hs1, -⟩ := hsep
  -- `D = angle (u a) (-u b) = π - θ` with `θ = angle (u a) (u b)`
  have hneg : angle (u a) (-u b) = π - angle (u a) (u b) := angle_neg_right (u a) (u b)
  have hLπ : L = π / 2 := rfl
  have hba := hb a
  have hbb := hb b
  have hLa := hL a
  have hθπ := angle_le_pi (u a) (u b)
  have hsum : (L - β a - (angle (u a) (-u b) - β a - β b) / 2) +
      (L - β b - (angle (u a) (-u b) - β a - β b) / 2) = π - angle (u a) (-u b) := by
    rw [hLπ]
    ring
  refine ⟨hsum, ?_, ?_, by linarith⟩
  · -- the touching point: walk from `u a` away from `-u b` to distance `π - ρ_b` from `-u b`
    set ρb := L - β b - (angle (u a) (-u b) - β a - β b) / 2 with hρb
    have hρb0 : 0 ≤ ρb := by rw [hρb, hLπ]; linarith
    have hρbπ : ρb ≤ π := by rw [hρb, hLπ]; linarith
    have hnb : ‖-u b‖ = 1 := by rw [norm_neg, hu b]
    obtain ⟨z, hz, hvz, hang⟩ := extend_meridian hD (hu a) hnb
      (a := π - ρb) (by rw [hρb, hLπ]; linarith) (by linarith)
    refine ⟨z, hz, by rw [hang]; linarith, ?_⟩
    have hin : ⟪u b, z⟫ = cos ρb := by
      rw [inner_neg_left, Real.cos_pi_sub] at hvz
      linarith
    have harc : angle (u b) z = arccos ⟪u b, z⟫ := by
      simp [InnerProductGeometry.angle, hu b, hz]
    rw [harc, hin, Real.arccos_cos hρb0 hρbπ]
  · -- the open balls are disjoint by the triangle inequality
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨-, hya⟩, ⟨-, hyb⟩⟩
    have htri := angle_le_angle_add_angle (u a) y (u b)
    rw [angle_comm y (u b)] at htri
    linarith

/-! ## Lemma 4.1: pieces and final cells -/

theorem pieces_distinct_cells_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : S.Nonempty) (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r)
    (hrL : r < L) (hA : openCap p r ⊆ parentCell u β S e) (W : Finset (Fin n)) :
    (∀ s : Signs n, pieceRadius u β W p r s =
      inradius {x | x ∈ openCap p r ∧ ∀ i ∈ W, sin (β i) < ⟪oriented u s i, x⟫}) ∧
    ∀ (s s' : Signs n) (K K' : Set (Vec D)), K ∈ components u β → K' ∈ components u β →
      ({x | x ∈ openCap p r ∧ ∀ i ∈ W, sin (β i) < ⟪oriented u s i, x⟫} ∩ K).Nonempty →
      ({x | x ∈ openCap p r ∧ ∀ i ∈ W, sin (β i) < ⟪oriented u s' i, x⟫} ∩ K').Nonempty →
      (K = K' → ∀ i ∈ W, s i = s' i) ∧ K' ≠ (fun x => -x) '' K := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hn : 1 ≤ n := Nat.succ_le_of_lt i₀.pos
  refine ⟨fun s => ?_, fun s s' K K' hK _ hsK hsK' => ?_⟩
  · -- the defining sets of the two suprema agree
    unfold pieceRadius inradius
    congr 1
    ext ρ
    constructor
    · rintro (h0 | ⟨hρ, x, hx, h1, h2⟩)
      · exact Or.inl h0
      · refine Or.inr ⟨hρ, x, hx.1, fun y hy => ⟨cap_subset_cap h1 hy, fun i hi => ?_⟩⟩
        have hv := oriented_unit hu s i
        rw [angle_side_iff hy.1 hv (hb i) (hL i)]
        have h3 := angle_eq_L_sub_arcsin hx.1 hv
        have htri := angle_le_angle_add_angle y x (oriented u s i)
        rw [angle_comm y x] at htri
        linarith [h2 i hi, hy.2]
    · rintro (h0 | ⟨hρ, x, hx, hsub⟩)
      · exact Or.inl h0
      · have h1 := angle_add_le_of_cap_cap hD hp hx hr hrL hρ fun y hy => (hsub hy).1
        refine Or.inr ⟨hρ, x, ⟨hx, by linarith⟩, by linarith, fun i hi => ?_⟩
        have hv := oriented_unit hu s i
        have h2 := angle_add_le_of_cap_subset hD hx hv (hb i) (hL i) hρ
          fun y hy => (hsub hy).2 i hi
        have h3 := angle_eq_L_sub_arcsin hx hv
        linarith
  · obtain ⟨x, ⟨hxA, hxW⟩, hxK⟩ := hsK
    obtain ⟨y, ⟨hyA, hyW⟩, hyK⟩ := hsK'
    obtain ⟨f, rfl⟩ := component_cell hn hb hL hK
    refine ⟨fun hKK i hi => ?_, fun hanti => ?_⟩
    · -- one final cell fixes the signs of all its points on `W`
      subst hKK
      exact (sign_eq_of_side hb hL (hxW i hi) (hxK.2 i)).trans
        (sign_eq_of_side hb hL (hyK.2 i) (hyW i hi))
    · -- the antipodal cell has the opposite sign on `i₀ ∈ S`
      rw [hanti] at hyK
      obtain ⟨z, hz, rfl⟩ := hyK
      have hxe := (hA hxA).2 i₀ hi₀
      have hye : sin (β i₀) < ⟪oriented u e i₀, -z⟫ := (hA hyA).2 i₀ hi₀
      rw [inner_neg_right, ← inner_neg_left, ← oriented_reverse] at hye
      have h1 := sign_eq_of_side hb hL hxe (hxK.2 i₀)
      have h2 := sign_eq_of_side hb hL hye (hz.2 i₀)
      rw [← h1] at h2
      simp [reverseSigns] at h2

/-! ## Lemma 4.1: the auxiliary zone -/

/-- Summing over the ordered enumeration of `W`. -/
private lemma sum_sub_eq (f : Fin n → ℝ) (W : Finset (Fin n)) :
    ∑ k, sub f W k = ∑ i ∈ W, f i := by
  rw [← Finset.sum_coe_sort W]
  exact (W.orderIsoOfFin rfl).toEquiv.sum_comp (fun i : W => f i)

/-- The sides `extendW` read through the ordered enumeration of `W`. -/
private lemma oriented_extendW (u : Fin n → Vec D) (W : Finset (Fin n)) (t : Signs W.card)
    (k : Fin W.card) :
    oriented u (extendW W fun i => t ((W.orderIsoOfFin rfl).symm i)) (W.orderEmbOfFin rfl k) =
      oriented (sub u W) t k := by
  have hmem := W.orderEmbOfFin_mem rfl k
  have hk : (W.orderIsoOfFin rfl).symm ⟨W.orderEmbOfFin rfl k, hmem⟩ = k :=
    (W.orderIsoOfFin rfl).symm_apply_eq.mpr (Subtype.ext (W.coe_orderIsoOfFin_apply rfl k).symm)
  simp only [oriented, extendW, sub, hmem, dite_true, hk]

/-- Fitting in the positive auxiliary cell, read wall by wall. -/
private lemma aux_fits_iff {u : Fin n → Vec D} {β : Fin n → ℝ} {W : Finset (Fin n)}
    {p x : Vec D} {r ρ : ℝ} (t : Signs W.card) :
    Fits (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
        (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) (Fin.cons true t) x ρ ↔
      ‖x‖ = 1 ∧ angle x p + (L - r) + ρ ≤ L ∧
        ∀ k, angle x (oriented (sub u W) t k) + sub β W k + ρ ≤ L := by
  simp [Fits, Fin.forall_fin_succ, oriented]

/-- A positive-side radius of the auxiliary arrangement is a piece radius. -/
private lemma aux_radius_eq {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (W : Finset (Fin n)) (p : Vec D) (r : ℝ) (t : Signs W.card) :
    radius (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
        (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) (Fin.cons true t) =
      pieceRadius u β W p r (extendW W fun i => t ((W.orderIsoOfFin rfl).symm i)) := by
  have hunit (i : Fin n) :=
    oriented_unit hu (extendW W fun i => t ((W.orderIsoOfFin rfl).symm i)) i
  apply le_antisymm
  · apply radius_le_of_forall (pieceRadius_nonneg _ _ _ _ _ _)
    intro x ρ hρ hfit
    obtain ⟨hx, h0, hk⟩ := (aux_fits_iff t).mp hfit
    have hxp : ρ ≤ r - angle p x := by rw [angle_comm]; linarith
    refine le_pieceRadius hρ ⟨hx, by linarith⟩ hxp ?_
    intro i hi
    have hrange : i ∈ Set.range (W.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨k, rfl⟩ := hrange
    have h1 := hk k
    rw [← oriented_extendW u W t k] at h1
    have h2 := angle_eq_L_sub_arcsin hx (hunit (W.orderEmbOfFin rfl k))
    simp only [sub] at h1
    linarith
  · apply pieceRadius_le (radius_nonneg _ _ _)
    intro ρ x hρ hx h1 h2
    refine le_radius_of_fits (x := x) (by omega) ?_
    refine (aux_fits_iff t).mpr ⟨hx.1, by rw [angle_comm] at h1; linarith, fun k => ?_⟩
    rw [← oriented_extendW u W t k]
    have h3 := h2 _ (W.orderEmbOfFin_mem rfl k)
    have h4 := angle_eq_L_sub_arcsin hx.1 (hunit (W.orderEmbOfFin rfl k))
    simp only [sub]
    linarith

theorem auxiliary_zone_total_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (W : Finset (Fin n)) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L) :
    (∀ x : Vec D, ‖x‖ = 1 → (sin (L - r) < ⟪p, x⟫ ↔ x ∈ openCap p r)) ∧
      (∀ x : Vec D, ‖x‖ = 1 → (sin (L - r) < ⟪-p, x⟫ ↔ x ∈ openCap (-p) r)) ∧
      total (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
          (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) =
        (∑ i ∈ W, β i) + (L - r) + pieceSum u β W p r := by
  have hnp : ‖-p‖ = 1 := by rw [norm_neg, hp]
  refine ⟨fun x hx => side_iff_cap hp hx hr hrL, fun x hx => side_iff_cap hnp hx hr hrL, ?_⟩
  -- the half-widths: the auxiliary one and those of `W`
  have hwidth : ∑ k, (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) k =
      (L - r) + ∑ i ∈ W, β i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [sum_sub_eq]
  -- each antipodal pair counted once, by its cell on the side of `p`
  have hsigns : (∑ e, radius (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
      (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) e) / 2 = pieceSum u β W p r := by
    rw [Four.positive_sum_zero]
    simp only [Four.extendSign, Fin.insertNth_zero']
    exact Fintype.sum_equiv ((W.orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl Bool)) _ _
      fun t => aux_radius_eq hu β W p r t
  unfold total
  rw [hwidth, hsigns]
  ring

theorem auxiliary_cells_are_pieces_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (hD : 2 ≤ D) (W : Finset (Fin n)) (p : Vec D)
    (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L) (t : Signs W.card) :
    cell (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
        (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) (Fin.cons true t) =
      {x | x ∈ openCap p r ∧ ∀ k, sin (sub β W k) < ⟪oriented (sub u W) t k, x⟫} ∧
    radius (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
        (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) (Fin.cons true t) =
      inradius {x | x ∈ openCap p r ∧ ∀ k, sin (sub β W k) < ⟪oriented (sub u W) t k, x⟫} := by
  -- the auxiliary wall is the cap, the other walls are those of `W`
  have hcell : cell (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
      (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) (Fin.cons true t) =
      {x | x ∈ openCap p r ∧ ∀ k, sin (sub β W k) < ⟪oriented (sub u W) t k, x⟫} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨(side_iff_cap hp hx hr hrL).mp (by simpa [oriented] using h 0), fun k => ?_⟩
      simpa [oriented] using h k.succ
    · rintro ⟨hx, h⟩
      refine ⟨hx.1, Fin.forall_fin_succ.mpr ⟨?_, fun k => ?_⟩⟩
      · simpa [oriented] using (side_iff_cap hp hx.1 hr hrL).mpr hx
      · simpa [oriented] using h k
  refine ⟨hcell, ?_⟩
  -- the radius of a cell is its inradius
  have hv : ∀ k, ‖(Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D) k‖ = 1 :=
    Fin.forall_fin_succ.mpr ⟨by simpa using hp, fun k => by simpa [sub] using hu _⟩
  have hb' : ∀ k, 0 ≤ (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) k :=
    Fin.forall_fin_succ.mpr
      ⟨by simp only [Fin.cons_zero]; linarith, fun k => by simpa [sub] using hb _⟩
  have hL' : ∀ k, (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) k ≤ L :=
    Fin.forall_fin_succ.mpr
      ⟨by simp only [Fin.cons_zero]; linarith, fun k => by simpa [sub] using hL _⟩
  rw [← hcell, inradius_eq_radius hD hv hb' hL']

/-! ## Section 4.1: three orthogonal cuts -/

theorem three_cuts_intermediate_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hr6 : r ≤ π / 6)
    (hA : openCap p r ⊆ parentCell u β S e) (hk : (hits u β S p r).card = 3)
    (hperp : ∀ i ∈ hits u β S p r, ⟪u i, p⟫ = 0)
    (horth : ∀ i ∈ hits u β S p r, ∀ j ∈ hits u β S p r, i ≠ j → ⟪u i, u j⟫ = 0)
    (hβ : ∀ i ∈ hits u β S p r, β i ≤ r / 5) :
    8 * ((0.55 - 0.2) * r / 1.55) ≤ pieceSum u β (hits u β S p r) p r ∧
      1.8 * r < 8 * ((0.55 - 0.2) * r / 1.55) := by
  -- `t = (sin r / r) √(1/3) > 0.55`
  obtain ⟨h1, h2, -⟩ :=
    three_orthogonal_cuts_proved hD u hu β hb hL S e p hp r hr hr6 hA hk hperp horth hβ
  have hrL : r < L := by unfold L; linarith [pi_pos]
  have hW : (hits u β S p r).Nonempty := Finset.card_pos.mp (by rw [hk]; norm_num)
  -- the Gram matrix of the three poles is the identity
  have hH : (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) = 1 := by
    ext j k
    rw [Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, hu, one_pow]
    · rw [Matrix.one_apply_ne hjk]
      exact horth j j.2 k k.2 fun h => hjk (Subtype.ext h)
  have hind : LinearIndependent ℝ (fun i : hits u β S p r => u i) := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    change (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫).det ≠ 0
    rw [hH, Matrix.det_one]
    exact one_ne_zero
  have hlam : lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) = 1 := by
    rw [hH]
    have := hW.to_subtype
    exact lamMin_one
  -- each of the eight pieces is at least `(t r - r/5)/(1 + t)`
  have hmain := proposition_4_2_equators_proved hD u hu β hb hL S e p hp r hr hrL hA hW hperp
    hind (r / 5) hβ
  have hk3 : ((hits u β S p r).card : ℝ) = 3 := by rw [hk]; norm_num
  rw [hlam, hk3, hk] at hmain
  set t := sin r / r * Real.sqrt (1 / 3) with htdef
  have ht : (0.55 : ℝ) < t := lt_of_lt_of_le h2 h1
  have hprod := mul_lt_mul_of_pos_left ht hr
  have hpos : pos (t * r - r / 5) = t * r - r / 5 := max_eq_left (by linarith)
  rw [hpos] at hmain
  -- `(t r - b)/(1 + t)` increases in `t`
  have hfrac : (0.55 * r - r / 5) / (1 + 0.55) ≤ (t * r - r / 5) / (1 + t) :=
    frac_le (by norm_num) ht.le (by linarith) le_rfl
  constructor
  · calc 8 * ((0.55 - 0.2) * r / 1.55) = 2 ^ 3 * ((0.55 * r - r / 5) / (1 + 0.55)) := by
          ring
      _ ≤ 2 ^ 3 * ((t * r - r / 5) / (1 + t)) := mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ = 2 ^ 3 * (t * r - r / 5) / (1 + t) := by ring
      _ ≤ pieceSum u β (hits u β S p r) p r := hmain
  · norm_num
    linarith

/-! ## Section 4.2: packing several parent cells -/

theorem packing_disjoint_proved (u : Fin n → Vec D) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    {m : ℕ} (e : Fin m → Signs n)
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (j k : Fin m) (hjk : j ≠ k) :
    Disjoint {K ∈ components u β | K ⊆ parentCell u β S (e j) ∨
        K ⊆ parentCell u β S (reverseSigns (e j))}
      {K ∈ components u β | K ⊆ parentCell u β S (e k) ∨
        K ⊆ parentCell u β S (reverseSigns (e k))} := by
  rw [Set.disjoint_left]
  rintro K ⟨⟨x, hx, rfl⟩, hKj⟩ ⟨-, hKk⟩
  -- a component is nonempty, and its point fixes the signs on `S`
  have hxK := mem_connectedComponentIn hx
  have key : ∀ f g : Signs n, connectedComponentIn (uncovered u β) x ⊆ parentCell u β S f →
      connectedComponentIn (uncovered u β) x ⊆ parentCell u β S g → ∀ i ∈ S, f i = g i :=
    fun f g hf hg => parent_signs_eq hb hL (hf hxK) (hg hxK)
  obtain ⟨hne, hrev⟩ := hdist j k hjk
  rcases hKj with hj | hj <;> rcases hKk with hk | hk
  · exact hne (key _ _ hj hk)
  · exact hrev (key _ _ hj hk)
  · refine hrev fun i hi => ?_
    have h := key _ _ hj hk i hi
    simp only [reverseSigns] at h
    rw [← h, Bool.not_not]
  · refine hne fun i hi => ?_
    have h := key _ _ hj hk i hi
    simpa [reverseSigns] using h

end TightFrameZones
