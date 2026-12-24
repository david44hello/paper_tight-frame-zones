/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Cuts
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Proofs.Reversal
public import SphericalZones.Statements
public import SphericalZones.Four.Auxiliary
import Mathlib.Tactic.Linarith

/-! # Lemma 4.1: cutting an inscribed ball

A piece of the ball `A = A(p, r)` on given sides of the cutting zones lies, with its inscribed
ball, in the final cell whose signs are those of the parent cell on `S`, those of the piece on the
cuts `W`, and those of `p` on the zones that miss `A`. Hence the pieces count distinct final cells
inside the parent cell. Adding the auxiliary zone `(p, L - r)` makes the piece radii the radii of
one orientation of an arrangement of `|W| + 1` zones, to which the four-zone theorem or the
first-failure premise applies. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Angles and caps -/

theorem angle_eq_L_sub_arcsin {x v : Vec D} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    angle x v = L - arcsin ⟪v, x⟫ := by
  have h : angle x v = arccos ⟪v, x⟫ := by simp [angle, hx, hv, real_inner_comm]
  rw [h, arccos_eq_pi_div_two_sub_arcsin]
  rfl

theorem cap_subset_cap {p x : Vec D} {r ρ : ℝ} (h : ρ ≤ r - angle p x) :
    openCap x ρ ⊆ openCap p r := by
  intro y hy
  refine ⟨hy.1, ?_⟩
  have := angle_le_angle_add_angle p x y
  linarith [hy.2]

/-- A cap inside one open side of a zone leaves the clearance `angle + b + ρ ≤ L`. -/
theorem angle_add_le_of_cap_subset (hD : 2 ≤ D) {x v : Vec D} {b ρ : ℝ} (hx : ‖x‖ = 1)
    (hv : ‖v‖ = 1) (hb : 0 ≤ b) (hbL : b ≤ L) (hρ : 0 < ρ)
    (h : openCap x ρ ⊆ {y | sin b < ⟪v, y⟫}) : angle x v + b + ρ ≤ L := by
  have hcell : openCap x ρ ⊆ cell (fun _ : Fin 1 => v) (fun _ => b) (fun _ => true) := by
    intro y hy
    exact ⟨hy.1, fun _ => by simpa [oriented] using h hy⟩
  have hfit := (cap_fits_iff (u := fun _ : Fin 1 => v) (β := fun _ => b) (e := fun _ => true)
    hD (fun _ => hv) (fun _ => hb) (fun _ => hbL) hx hρ).mp hcell
  have h0 := hfit.2 0
  simpa [oriented] using h0

theorem cap_eq_cell {p : Vec D} {r : ℝ} (hp : ‖p‖ = 1) (hr : 0 ≤ r) (hrL : r ≤ L) :
    openCap p r = cell (fun _ : Fin 1 => p) (fun _ => L - r) (fun _ => true) := by
  have key : ∀ y : Vec D, ‖y‖ = 1 → (sin (L - r) < ⟪p, y⟫ ↔ angle p y < r) := by
    intro y hy
    rw [angle_side_iff hy hp (by linarith) (by linarith), angle_comm]
    constructor <;> intro h <;> linarith
  ext y
  constructor
  · rintro ⟨hy, ha⟩
    exact ⟨hy, fun _ => by simpa [oriented] using (key y hy).mpr ha⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, (key y hy).mp (by simpa [oriented] using h 0)⟩

theorem cap_preconnected {p : Vec D} {r : ℝ} (hp : ‖p‖ = 1) (hr : 0 ≤ r) (hrL : r ≤ L) :
    IsPreconnected (openCap p r) := by
  rw [cap_eq_cell hp hr hrL]
  exact cell_preconnected (by norm_num) (fun _ => by linarith) (fun _ => by linarith) _

theorem center_mem_cap {p : Vec D} {r : ℝ} (hp : ‖p‖ = 1) (hr : 0 < r) : p ∈ openCap p r := by
  refine ⟨hp, ?_⟩
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    exact zero_ne_one hp
  rw [angle_self hp0]
  exact hr

/-- A zone missing a cap leaves the whole cap on the side of its center. -/
theorem side_const {w p : Vec D} {r b : ℝ} (hb : 0 ≤ sin b) (hp : ‖p‖ = 1) (hr : 0 < r)
    (hrL : r ≤ L) (hmiss : ∀ y ∈ openCap p r, sin b < |⟪w, y⟫|) (hwp : 0 ≤ ⟪w, p⟫) :
    ∀ y ∈ openCap p r, sin b < ⟪w, y⟫ := by
  intro y hy
  by_contra hle
  push Not at hle
  have hy' := hmiss y hy
  have hneg : ⟪w, y⟫ ≤ 0 := by
    rcases le_or_gt 0 ⟪w, y⟫ with h | h
    · rw [abs_of_nonneg h] at hy'
      linarith
    · exact h.le
  have hcont : ContinuousOn (fun z : Vec D => ⟪w, z⟫) (openCap p r) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨z, hz, hz0⟩ := (cap_preconnected hp hr.le hrL).intermediate_value hy
    (center_mem_cap hp hr) hcont ⟨hneg, hwp⟩
  have := hmiss z hz
  simp only at hz0
  rw [hz0, abs_zero] at this
  linarith

/-! ## Pieces -/

variable {u : Fin n → Vec D} {β : Fin n → ℝ} {S W : Finset (Fin n)} {e s : Signs n}
  {p : Vec D} {r : ℝ}

theorem pieceRadius_nonneg (u : Fin n → Vec D) (β : Fin n → ℝ) (W : Finset (Fin n)) (p : Vec D)
    (r : ℝ) (s : Signs n) : 0 ≤ pieceRadius u β W p r s := by
  apply Real.sSup_nonneg
  rintro ρ (hρ | hρ)
  · exact hρ.ge
  · exact hρ.1.le

theorem pieceRadius_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ρ x, 0 < ρ → x ∈ openCap p r → ρ ≤ r - angle p x →
      (∀ i ∈ W, ρ ≤ arcsin ⟪oriented u s i, x⟫ - β i) → ρ ≤ c) :
    pieceRadius u β W p r s ≤ c := by
  unfold pieceRadius
  apply csSup_le
  · exact ⟨0, Or.inl rfl⟩
  · rintro ρ (rfl | ⟨hρ, x, hx, h1, h2⟩)
    · exact hc
    · exact h ρ x hρ hx h1 h2

theorem le_pieceRadius {ρ : ℝ} {x : Vec D} (hρ : 0 < ρ) (hx : x ∈ openCap p r)
    (h1 : ρ ≤ r - angle p x) (h2 : ∀ i ∈ W, ρ ≤ arcsin ⟪oriented u s i, x⟫ - β i) :
    ρ ≤ pieceRadius u β W p r s := by
  unfold pieceRadius
  refine le_csSup ?_ ?_
  swap
  · exact Or.inr ⟨hρ, x, hx, h1, h2⟩
  refine ⟨max r 0, ?_⟩
  rintro ρ' (rfl | ⟨_, y, _, h1', _⟩)
  · exact le_max_right _ _
  · exact le_max_of_le_left (by linarith [angle_nonneg p y])

theorem pieceSum_nonneg (u : Fin n → Vec D) (β : Fin n → ℝ) (W : Finset (Fin n)) (p : Vec D)
    (r : ℝ) : 0 ≤ pieceSum u β W p r :=
  Finset.sum_nonneg fun _ _ => pieceRadius_nonneg u β W p r _

theorem mem_hits {i : Fin n} :
    i ∈ hits u β S p r ↔ i ∉ S ∧ (zone u β i ∩ openCap p r).Nonempty := by
  simp [hits]

theorem not_hit_miss {i : Fin n} (hiS : i ∉ S) (hiW : i ∉ hits u β S p r) :
    ∀ y ∈ openCap p r, sin (β i) < |⟪u i, y⟫| := by
  intro y hy
  by_contra hle
  push Not at hle
  exact hiW (mem_hits.mpr ⟨hiS, y, ⟨hy.1, hle⟩, hy⟩)

/-- The pole of zone `i` on the side of `p`. -/
def sidePole (u : Fin n → Vec D) (p : Vec D) (i : Fin n) : Vec D :=
  if 0 ≤ ⟪u i, p⟫ then u i else -u i

theorem sidePole_unit (hu : ∀ i, ‖u i‖ = 1) (i : Fin n) : ‖sidePole u p i‖ = 1 := by
  unfold sidePole
  split <;> simp [hu]

theorem inner_sidePole_center (i : Fin n) : ⟪sidePole u p i, p⟫ = |⟪u i, p⟫| := by
  unfold sidePole
  split
  · rename_i h
    rw [abs_of_nonneg h]
  · rename_i h
    rw [inner_neg_left, abs_of_neg (not_le.mp h)]

theorem abs_inner_sidePole (i : Fin n) (y : Vec D) : |⟪sidePole u p i, y⟫| = |⟪u i, y⟫| := by
  unfold sidePole
  split <;> simp [inner_neg_left]

/-- The full sign pattern of a piece: `e` on `S`, `s` on `W`, the side of `p` elsewhere. -/
def pieceSigns (u : Fin n → Vec D) (S W : Finset (Fin n)) (e s : Signs n) (p : Vec D) :
    Signs n :=
  fun i => if i ∈ S then e i else if i ∈ W then s i else decide (0 ≤ ⟪u i, p⟫)

/-- The key step of Lemma 4.1: a piece radius is at most the radius of its full sign pattern. -/
theorem pieceRadius_le_radius (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (hp : ‖p‖ = 1) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) (s : Signs n) :
    pieceRadius u β (hits u β S p r) p r s ≤
      radius u β (pieceSigns u S (hits u β S p r) e s p) := by
  apply pieceRadius_le (radius_nonneg _ _ _)
  intro ρ x hρ hx hρx hW
  apply le_radius_of_fits hn
  refine ⟨hx.1, fun i => ?_⟩
  have hsub : openCap x ρ ⊆ openCap p r := cap_subset_cap hρx
  by_cases hiS : i ∈ S
  · have ho : oriented u (pieceSigns u S (hits u β S p r) e s p) i = oriented u e i := by
      simp [oriented, pieceSigns, hiS]
    rw [ho]
    apply angle_add_le_of_cap_subset hD hx.1 (oriented_unit hu e i) (hb i) (hL i) hρ
    intro y hy
    exact (hA (hsub hy)).2 i hiS
  · by_cases hiW : i ∈ hits u β S p r
    · have ho : oriented u (pieceSigns u S (hits u β S p r) e s p) i = oriented u s i := by
        simp [oriented, pieceSigns, hiS, hiW]
      rw [ho]
      have h1 := hW i hiW
      have h2 := angle_eq_L_sub_arcsin hx.1 (oriented_unit hu s i)
      linarith
    · have ho : oriented u (pieceSigns u S (hits u β S p r) e s p) i = sidePole u p i := by
        simp [oriented, pieceSigns, sidePole, hiS, hiW]
      rw [ho]
      apply angle_add_le_of_cap_subset hD hx.1 (sidePole_unit hu i) (hb i) (hL i) hρ
      intro y hy
      have hmiss : ∀ z ∈ openCap p r, sin (β i) < |⟪sidePole u p i, z⟫| := by
        intro z hz
        rw [abs_inner_sidePole]
        exact not_hit_miss hiS hiW z hz
      exact side_const (wall_sin_nonneg hb hL i) hp hr hrL.le hmiss
        (by rw [inner_sidePole_center]; exact abs_nonneg _) y (hsub hy)

/-- The sign patterns that agree with `e` on `S`. -/
def fiber (S : Finset (Fin n)) (e : Signs n) : Finset (Signs n) :=
  Finset.univ.filter fun f => ∀ i ∈ S, f i = e i

theorem pieceSum_le_fiber (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (hp : ‖p‖ = 1) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) :
    pieceSum u β (hits u β S p r) p r ≤ ∑ f ∈ fiber S e, radius u β f := by
  classical
  let G : (hits u β S p r → Bool) → Signs n :=
    fun t => pieceSigns u S (hits u β S p r) e (extendW (hits u β S p r) t) p
  have hG : Function.Injective G := by
    intro t₁ t₂ h
    funext x
    obtain ⟨i, hi⟩ := x
    have hiS : i ∉ S := (mem_hits.mp hi).1
    have := congrFun h i
    simpa [G, pieceSigns, extendW, hiS, hi] using this
  have hsub : Finset.univ.image G ⊆ fiber S e := by
    intro f hf
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hf
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    simp [G, pieceSigns, hi]
  calc pieceSum u β (hits u β S p r) p r
      = ∑ t : hits u β S p r → Bool,
          pieceRadius u β (hits u β S p r) p r (extendW (hits u β S p r) t) := rfl
    _ ≤ ∑ t : hits u β S p r → Bool, radius u β (G t) := Finset.sum_le_sum fun t _ =>
        pieceRadius_le_radius hD hn hu hb hL hp hr hrL hA _
    _ = ∑ f ∈ Finset.univ.image G, radius u β f :=
        (Finset.sum_image fun t₁ _ t₂ _ h => hG h).symm
    _ ≤ ∑ f ∈ fiber S e, radius u β f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => radius_nonneg u β f

/-- A cell meeting the parent cell carries the parent's signs on `S`. -/
theorem sign_agree (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {f : Signs n} {x : Vec D}
    (hf : x ∈ cell u β f) (he : x ∈ parentCell u β S e) {i : Fin n} (hi : i ∈ S) :
    f i = e i := by
  by_contra hne
  have hopp : oriented u f i = -oriented u e i := by
    unfold oriented
    cases hfi : f i <;> cases hei : e i <;> simp [hfi, hei] at hne ⊢
  have h1 := hf.2 i
  have h2 := he.2 i hi
  have hs := wall_sin_nonneg hb hL i
  rw [hopp, inner_neg_left] at h1
  linarith

/-- The inradii of the final cells inside the parent cell sum to the radii of its fiber. -/
theorem sum_inradius_parent (hD : 2 ≤ D) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (C : Finset (Set (Vec D)))
    (hC : (C : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ parentCell u β S e}) :
    ∑ K ∈ C, inradius K = ∑ f ∈ fiber S e, radius u β f := by
  classical
  have bij := components_image hn hu hb hL
  let L0 := (liveSigns u β).filter fun f => ∀ i ∈ S, f i = e i
  have hset : {K ∈ components u β | K ⊆ parentCell u β S e} = ↑(L0.image (cell u β)) := by
    ext K
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, L0,
      Finset.mem_filter]
    constructor
    · rintro ⟨hK, hsub⟩
      obtain ⟨f, hf, rfl⟩ := bij.surjOn hK
      refine ⟨f, ⟨hf, fun i hi => ?_⟩, rfl⟩
      obtain ⟨x, hx⟩ := (mem_live_iff hn hu hb hL).mp hf
      exact sign_agree hb hL hx (hsub hx) hi
    · rintro ⟨f, ⟨hf, hfe⟩, rfl⟩
      refine ⟨bij.mapsTo hf, fun x hx => ⟨hx.1, fun i hi => ?_⟩⟩
      have h := hx.2 i
      rwa [show oriented u f i = oriented u e i by simp [oriented, hfe i hi]] at h
  have hCeq : C = L0.image (cell u β) := Finset.coe_injective (hC.trans hset)
  rw [hCeq, Finset.sum_image fun f hf g hg h =>
    bij.injOn (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hg).1 h]
  rw [Finset.sum_congr rfl fun f _ => inradius_eq_radius hD hu hb hL f]
  apply Finset.sum_subset
  · intro f hf
    simp only [Finset.mem_filter] at hf
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf.2
  · intro f hf hnot
    have hnl : f ∉ liveSigns u β := fun hl =>
      hnot (Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hf).2⟩)
    have hnp : ¬ 0 < radius u β f := fun h =>
      hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact le_antisymm (not_lt.mp hnp) (radius_nonneg _ _ _)

/-- Lemma 4.1, first assertion. -/
theorem lemma_4_1_final_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) :
    (components u β).Finite ∧
      ∀ C : Finset (Set (Vec D)),
        (C : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ parentCell u β S e} →
        pieceSum u β (hits u β S p r) p r ≤ ∑ K ∈ C, inradius K := by
  refine ⟨(component_sum_eq hD hn hu hb hL).1, fun C hC => ?_⟩
  rw [sum_inradius_parent hD hn hu hb hL C hC]
  exact pieceSum_le_fiber hD hn hu hb hL hp hr hrL hA

/-! ## The auxiliary zone -/

/-- The auxiliary arrangement has the inequality: by the four-zone theorem for at most three cuts,
by the first-failure premise otherwise. -/
theorem aux_bound (hD : 2 ≤ D) {k : ℕ} {v : Fin (k + 1) → Vec D} {b : Fin (k + 1) → ℝ}
    (hv : ∀ j, ‖v j‖ = 1) (hb : ∀ j, 0 < b j) (hbL : ∀ j, b j ≤ L)
    (hcase : k ≤ 3 ∨ ∀ m < k + 2, ¬ Fails m) : L ≤ total v b := by
  rcases hcase with hk | hff
  · exact SphericalZones.four_sign_bound v b SphericalZones.two_pair_bound hD (by omega)
      (by omega) hv hb hbL
  · have hcb : componentBound v b := by
      by_contra hcb
      exact hff (k + 1) (by omega) ⟨by omega, D, v, b, hD, hv, fun j => ⟨hb j, hbL j⟩, hcb⟩
    exact (geometric_iff_signed hD (by omega) hv (fun j => (hb j).le) hbL).2.2.mp hcb

/-- Lemma 4.1, inequality (9). -/
theorem lemma_4_1_loss_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r)
    (hrL : r < L) (_hA : openCap p r ⊆ parentCell u β S e)
    (hcase : (hits u β S p r).card ≤ 3 ∨ FirstFailure u β) :
    pos (r - ∑ i ∈ hits u β S p r, β i) ≤ pieceSum u β (hits u β S p r) p r := by
  classical
  have hWS : (hits u β S p r).card + S.card ≤ n := by
    have hdisj : Disjoint (hits u β S p r) S :=
      Finset.disjoint_left.mpr fun i hi => (mem_hits.mp hi).1
    have := Finset.card_le_univ (hits u β S p r ∪ S)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
    exact this
  set k := (hits u β S p r).card with hk
  let w : Fin k ≃ hits u β S p r := (hits u β S p r).equivFin.symm
  let v : Fin (k + 1) → Vec D := Fin.cons p fun j => u (w j)
  let b : Fin (k + 1) → ℝ := Fin.cons (L - r) fun j => β (w j)
  have hv : ∀ j, ‖v j‖ = 1 := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [v] using hp
    · simpa [v] using hu _
  have hbpos : ∀ j, 0 < b j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [b, Fin.cons_zero]
      linarith
    · simpa [b] using hb _
  have hbL : ∀ j, b j ≤ L := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [b, Fin.cons_zero]
      linarith
    · simpa [b] using hL _
  have haux : L ≤ total v b := by
    apply aux_bound hD hv hbpos hbL
    rcases hcase with h3 | hff
    · exact Or.inl h3
    · exact Or.inr fun m hm => hff.2.2.2.2.2 m (by omega)
  -- the auxiliary total
  have hwidth : ∑ j, b j = (L - r) + ∑ i ∈ hits u β S p r, β i := by
    rw [Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ]
    rw [Equiv.sum_comp w (fun i : hits u β S p r => β i), Finset.sum_coe_sort]
  have htot : total v b = (L - r) + ∑ i ∈ hits u β S p r, β i +
      ∑ t : Signs k, radius v b (Four.extendSign 0 t true) := by
    unfold total
    rw [hwidth, Four.positive_sum_zero]
  -- each positive-side radius is a piece radius
  have hrad : ∀ t : Signs k, radius v b (Four.extendSign 0 t true) ≤
      pieceRadius u β (hits u β S p r) p r
        (extendW (hits u β S p r) fun i => t (w.symm i)) := by
    intro t
    apply radius_le_of_forall (pieceRadius_nonneg _ _ _ _ _ _)
    intro x ρ hρ hfit
    have h0 := hfit.2 0
    have hE0 : oriented v (Four.extendSign 0 t true) 0 = p := by
      simp [oriented, Four.extendSign, v]
    rw [hE0] at h0
    simp only [b, Fin.cons_zero] at h0
    have hxp : angle p x + ρ ≤ r := by rw [angle_comm]; linarith
    have hx : x ∈ openCap p r := ⟨hfit.1, by linarith⟩
    apply le_pieceRadius hρ hx (by linarith)
    intro i hi
    have hj := hfit.2 (w.symm ⟨i, hi⟩).succ
    have hEs : oriented v (Four.extendSign 0 t true) (w.symm ⟨i, hi⟩).succ =
        oriented u (extendW (hits u β S p r) fun i => t (w.symm i)) i := by
      simp [oriented, Four.extendSign, Fin.insertNth_zero', v, extendW, hi]
    have hbs : b (w.symm ⟨i, hi⟩).succ = β i := by simp [b]
    rw [hEs, hbs] at hj
    have h2 := angle_eq_L_sub_arcsin hfit.1
      (oriented_unit hu (extendW (hits u β S p r) fun i => t (w.symm i)) i)
    linarith
  have hsum : ∑ t : Signs k, pieceRadius u β (hits u β S p r) p r
      (extendW (hits u β S p r) fun i => t (w.symm i)) = pieceSum u β (hits u β S p r) p r :=
    Fintype.sum_equiv (w.arrowCongr (Equiv.refl Bool)) _ _ fun t => rfl
  have hle := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hrad t
  unfold pos
  apply max_le _ (pieceSum_nonneg _ _ _ _ _)
  linarith

end TightFrameZones
