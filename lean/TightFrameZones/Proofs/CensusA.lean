/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.DefsForm
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TightFrameZones.Proofs.Pieces
import SphericalZones.Antipodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Census rows: one zone, pairs, tight-frame forms, empty cuts, latitude cap -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## One zone: the two caps -/

/-- For one zone, the cap of radius `L - β` about an oriented pole is the cell of that sign. -/
private theorem cap_eq_one_cell {u : Fin 1 → Vec D} {β : Fin 1 → ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hb : 0 ≤ β 0) (hL : β 0 ≤ L) (e : Signs 1) :
    openCap (oriented u e 0) (L - β 0) = cell u β e := by
  ext y
  constructor
  · rintro ⟨hy, ha⟩
    refine ⟨hy, fun i => ?_⟩
    rw [Subsingleton.elim i 0, angle_side_iff hy (oriented_unit hu e 0) hb hL, angle_comm]
    linarith
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    have ha := (angle_side_iff hy (oriented_unit hu e 0) hb hL).mp (h 0)
    rw [angle_comm]
    linarith

theorem one_zone_caps_proved (hD : 2 ≤ D) (u : Fin 1 → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin 1 → ℝ) (hb : 0 ≤ β 0) (hL : β 0 < L) :
    components u β = {openCap (u 0) (L - β 0), openCap (-(u 0)) (L - β 0)} ∧
      inradius (openCap (u 0) (L - β 0)) = L - β 0 ∧
      inradius (openCap (-(u 0)) (L - β 0)) = L - β 0 := by
  have hb' : ∀ i, 0 ≤ β i := fun i => by rw [Subsingleton.elim i 0]; exact hb
  have hL' : ∀ i, β i ≤ L := fun i => by rw [Subsingleton.elim i 0]; exact hL.le
  -- the two caps are the two sign cells
  have hT : openCap (u 0) (L - β 0) = cell u β (fun _ => true) :=
    cap_eq_one_cell hu hb hL.le (fun _ => true)
  have hF : openCap (-(u 0)) (L - β 0) = cell u β (fun _ => false) :=
    cap_eq_one_cell hu hb hL.le (fun _ => false)
  have hmT : u 0 ∈ cell u β (fun _ => true) := by
    rw [← hT]
    exact center_mem_cap (hu 0) (sub_pos.mpr hL)
  have hmF : -(u 0) ∈ cell u β (fun _ => false) := by
    rw [← hF]
    exact center_mem_cap (by rw [norm_neg, hu 0]) (sub_pos.mpr hL)
  -- every sign cell of one zone has inradius `L - β 0`
  have hrad : ∀ e : Signs 1, inradius (cell u β e) = L - β 0 := fun e => by
    rw [inradius_eq_radius hD hu hb' hL', one_radius u β hu hL']
  refine ⟨?_, by rw [hT, hrad], by rw [hF, hrad]⟩
  rw [hT, hF]
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := exists_cell_of_uncovered hx
    rw [component_eq_cell (by norm_num) hb' hL' he]
    cases h : e 0
    · have hfe : e = fun _ => false := funext fun i => by rw [Subsingleton.elim i 0, h]
      rw [hfe]
      exact Set.mem_insert_of_mem _ rfl
    · have hte : e = fun _ => true := funext fun i => by rw [Subsingleton.elim i 0, h]
      rw [hte]
      exact Set.mem_insert _ _
  · rintro (rfl | rfl)
    · exact ⟨u 0, cell_uncovered _ _ _ hmT, component_eq_cell (by norm_num) hb' hL' hmT⟩
    · exact ⟨-(u 0), cell_uncovered _ _ _ hmF, component_eq_cell (by norm_num) hb' hL' hmF⟩

/-! ## Pairs of antipodal components -/

theorem paired_form_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (components u β).Finite ∧
      ∀ C P : Finset (Set (Vec D)), (C : Set (Set (Vec D))) = components u β → P ⊆ C →
        (∀ K ∈ C, (K ∈ P ↔ (fun x => -x) '' K ∉ P)) →
        ∑ K ∈ P, inradius K = (∑ K ∈ C, inradius K) / 2 := by
  classical
  refine ⟨(component_sum_eq hD hn hu hb hL).1, ?_⟩
  intro C P hC hPC hpair
  have hcomp : ∀ K ∈ C, K ∈ components u β := fun K hK => by
    rw [← hC]
    exact hK
  -- the antipode of a component of `C` is in `C`, with the same inradius
  have hneg_mem : ∀ K ∈ C, (fun x : Vec D => -x) '' K ∈ C := fun K hK => by
    have h := (component_antipode hD hn hu hb hL (hcomp K hK)).1
    rw [← hC] at h
    exact h
  have hneg_rad : ∀ K ∈ C, inradius ((fun x : Vec D => -x) '' K) = inradius K := fun K hK =>
    (component_antipode hD hn hu hb hL (hcomp K hK)).2.2
  have hinv : ∀ K : Set (Vec D), (fun x : Vec D => -x) '' ((fun x : Vec D => -x) '' K) = K := by
    intro K
    simp
  -- negation is a bijection from `C \ P` onto `P`
  have hsplit : ∑ K ∈ C \ P, inradius K = ∑ K ∈ P, inradius K := by
    refine Finset.sum_nbij' (fun K => (fun x : Vec D => -x) '' K)
      (fun K => (fun x : Vec D => -x) '' K) ?_ ?_ (fun K _ => hinv K) (fun K _ => hinv K) ?_
    · intro K hK
      rw [Finset.mem_sdiff] at hK
      by_contra hnot
      exact hK.2 ((hpair K hK.1).mpr hnot)
    · intro K hK
      exact Finset.mem_sdiff.mpr ⟨hneg_mem K (hPC hK), (hpair K (hPC hK)).mp hK⟩
    · intro K hK
      exact (hneg_rad K (Finset.mem_sdiff.mp hK).1).symm
  have hsum := Finset.sum_sdiff hPC (f := inradius)
  linarith

/-! ## Tight frames: the unit form and the operator form -/

/-- `⟪∑ ⟪u i, x⟫ u i, y⟫ = ∑ ⟪u i, x⟫ ⟪u i, y⟫`. -/
private theorem frame_inner (u : Fin n → Vec D) (x y : Vec D) :
    ⟪∑ i, ⟪u i, x⟫ • u i, y⟫ = ∑ i, ⟪u i, x⟫ * ⟪u i, y⟫ := by
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _

/-- Polarization of the tight-frame identity on the span. -/
private theorem tight_polar {u : Fin n → Vec D} (h : TightFrame u) {x y : Vec D}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) (hy : y ∈ Submodule.span ℝ (Set.range u)) :
    ∑ i, ⟪u i, x⟫ * ⟪u i, y⟫ = (n : ℝ) / poleRank u * ⟪x, y⟫ := by
  have hxy := h.inner_sq (add_mem hx hy)
  have hsq : ∀ i, ⟪u i, x + y⟫ ^ 2 =
      ⟪u i, x⟫ ^ 2 + 2 * (⟪u i, x⟫ * ⟪u i, y⟫) + ⟪u i, y⟫ ^ 2 :=
    fun i => by rw [inner_add_right]; ring
  simp only [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, norm_add_sq_real] at hxy
  linear_combination (hxy - h.inner_sq hx - h.inner_sq hy) / 2

theorem tight_frame_iff_proved (u : Fin n → Vec D) :
    (TightFrame u ↔ ∀ x ∈ Submodule.span ℝ (Set.range u), ‖x‖ = 1 →
        ∑ i, ⟪u i, x⟫ ^ 2 = (n : ℝ) / poleRank u) ∧
      (TightFrame u ↔ ∀ x ∈ Submodule.span ℝ (Set.range u),
        ∑ i, ⟪u i, x⟫ • u i = ((n : ℝ) / poleRank u) • x) := by
  constructor
  · constructor
    · intro h x hx hx1
      rw [h.inner_sq hx, hx1, one_pow, mul_one]
    · intro h
      refine (tightFrame_iff_inner u).2 fun x hx => ?_
      by_cases hx0 : x = 0
      · subst hx0
        simp
      -- scale `x` to a unit vector
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hy := h (‖x‖⁻¹ • x) (Submodule.smul_mem _ _ hx)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne'])
      simp only [real_inner_smul_right, mul_pow, ← Finset.mul_sum] at hy
      have h2 : ‖x‖⁻¹ ^ 2 * ‖x‖ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hnx.ne', one_pow]
      linear_combination ‖x‖ ^ 2 * hy - (∑ i, ⟪u i, x⟫ ^ 2) * h2
  · constructor
    · intro h x hx
      have hV : ∀ i, u i ∈ Submodule.span ℝ (Set.range u) := fun i =>
        Submodule.subset_span ⟨i, rfl⟩
      have hF : ∑ i, ⟪u i, x⟫ • u i ∈ Submodule.span ℝ (Set.range u) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hV i)
      have hw := Submodule.sub_mem _ hF (Submodule.smul_mem _ ((n : ℝ) / poleRank u) hx)
      -- the defect lies in the span and is orthogonal to the span, so it vanishes
      have h0 : ⟪∑ i, ⟪u i, x⟫ • u i - ((n : ℝ) / poleRank u) • x,
          ∑ i, ⟪u i, x⟫ • u i - ((n : ℝ) / poleRank u) • x⟫ = 0 := by
        rw [inner_sub_left, frame_inner, tight_polar h hx hw, real_inner_smul_left, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    · intro h
      refine (tightFrame_iff_inner u).2 fun x hx => ?_
      have hx' := congrArg (fun z => ⟪z, x⟫) (h x hx)
      simp only [frame_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at hx'
      rw [← hx']
      exact Finset.sum_congr rfl fun i _ => by ring

/-! ## The empty cut -/

theorem pieceSum_empty_proved (u : Fin n → Vec D) (β : Fin n → ℝ) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ)
    (hr : 0 < r) :
    pieceSum u β ∅ p r = r := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  -- with no cutting zones, every piece radius is the radius `r`, attained at the center
  have hrad : ∀ s : Signs n, pieceRadius u β ∅ p r s = r := fun s =>
    le_antisymm
      (pieceRadius_le hr.le fun ρ x _ _ h1 _ => by linarith [angle_nonneg p x])
      (le_pieceRadius hr (center_mem_cap hp hr) (le_of_eq (by rw [angle_self hp0, sub_zero]))
        (fun i hi => absurd hi (Finset.notMem_empty i)))
  simp [pieceSum, hrad]

/-! ## The latitude of a hit zone -/

theorem latitude_cap_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (p : Vec D) (hp : ‖p‖ = 1) (t : ℝ) (ht : 0 < t) (i : Fin n)
    (hhit : (zone u β i ∩ openCap p t).Nonempty) :
    |⟪u i, p⟫| ≤ sin (min L (t + β i)) := by
  obtain ⟨x, ⟨hx, hxz⟩, -, hxc⟩ := hhit
  have hup : |⟪u i, p⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (u i) p
    rwa [hu i, hp, one_mul] at h
  rcases le_or_gt L (t + β i) with hcase | hcase
  · have hL1 : sin L = 1 := by
      unfold L
      exact sin_pi_div_two
    rw [min_eq_left hcase, hL1]
    exact hup
  rw [min_eq_right hcase.le]
  have hLpi : L = π / 2 := rfl
  -- the pole of zone `i` on the side of `p`
  obtain ⟨v, hv, hvp, hvx⟩ : ∃ v : Vec D, ‖v‖ = 1 ∧ ⟪v, p⟫ = |⟪u i, p⟫| ∧ ⟪v, x⟫ ≤ sin (β i) :=
    ⟨sidePole u p i, sidePole_unit hu i, inner_sidePole_center i,
      (le_abs_self _).trans ((abs_inner_sidePole i x).trans_le hxz)⟩
  -- angle triangle inequality, in latitudes: `arcsin ⟪v, p⟫ ≤ arcsin ⟪v, x⟫ + angle p x`
  have htri := angle_le_angle_add_angle x p v
  rw [angle_eq_L_sub_arcsin hx hv, angle_eq_L_sub_arcsin hp hv, angle_comm] at htri
  have harc : arcsin ⟪v, x⟫ ≤ β i :=
    calc arcsin ⟪v, x⟫ ≤ arcsin (sin (β i)) := arcsin_le_arcsin hvx
      _ = β i := arcsin_sin (by linarith [pi_pos, hb i]) (by linarith)
  have hle : arcsin ⟪v, p⟫ ≤ t + β i := by linarith
  calc |⟪u i, p⟫| = sin (arcsin ⟪v, p⟫) := by
        rw [sin_arcsin (by rw [hvp]; linarith [abs_nonneg ⟪u i, p⟫]) (by rw [hvp]; exact hup), hvp]
    _ ≤ sin (t + β i) :=
        sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin _) (by linarith) hle

end TightFrameZones
