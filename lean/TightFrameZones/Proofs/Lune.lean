/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import SphericalZones.Merge
import Mathlib.Tactic.Linarith

/-! # Section 3: separation in a first failure, the lune, Proposition 3.2 -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

theorem cut_one_proved {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → Vec D) (β : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) (hu : ‖u k‖ = 1) (hb : ∀ i, 0 ≤ β i) (e : Signs m) :
    radius (u ∘ k.succAbove) (β ∘ k.succAbove) e ≤
      β k + (radius u β (Four.extendSign k e true) + radius u β (Four.extendSign k e false)) :=
  Four.cut hm hu hb e

/-! ## Consequences of a first failure -/

/-- In a first failure the signed objective `total` (that is, `Φ`) is below `L`. -/
private theorem total_lt_of_ff {u : Fin n → Vec D} {β : Fin n → ℝ} (hff : FirstFailure u β) :
    total u β < L := by
  obtain ⟨hn, hD, hu, hb, hbad, -⟩ := hff
  have h := (geometric_iff_signed hD hn hu (fun i => (hb i).1.le) (fun i => (hb i).2)).2.2
  exact lt_of_not_ge fun hle => hbad (h.mpr hle)

/-- Every admissible arrangement with fewer zones than a first failure satisfies the bound. -/
private theorem le_total_of_ff {u : Fin n → Vec D} {β : Fin n → ℝ} (hff : FirstFailure u β)
    {m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (v : Fin m → Vec D) (c : Fin m → ℝ)
    (hv : ∀ k, ‖v k‖ = 1) (hc : ∀ k, 0 < c k ∧ c k ≤ L) : L ≤ total v c := by
  have hD := hff.2.1
  have h := (geometric_iff_signed hD hm hv (fun k => (hc k).1.le) (fun k => (hc k).2)).2.2
  by_contra hlt
  exact hff.2.2.2.2.2 m hmn ⟨hm, D, v, c, hD, hv, hc, fun hcb => hlt (h.mp hcb)⟩

theorem first_failure_separated_proved (u : Fin n → Vec D) (β : Fin n → ℝ) (hff : FirstFailure u β)
    (a b : Fin n) (hab : a ≠ b) :
    β a + β b < angle (u a) (u b) ∧ β a + β b < angle (u a) (-u b) := by
  have hu := hff.2.2.1
  have hb : ∀ i, 0 < β i := fun i => (hff.2.2.2.1 i).1
  have hlt := total_lt_of_ff hff
  have hB : ∑ i, β i < L := (width_sum_le_total u β).trans_lt hlt
  -- Merging two close zones gives a violation with fewer zones.
  have key : ∀ e : Signs n, e a = true → angle (u a) (oriented u e b) ≤ β a + β b → False := by
    intro e hea hang
    have ha' : angle (oriented u e a) (oriented u e b) ≤ β a + β b := by
      simpa [oriented, hea] using hang
    obtain ⟨m, v, c, hm, hmn, hv, hc, hsum, -, htot⟩ := merge_pair (e := e) hu hb hB hab ha'
    have hcL : ∀ k, c k ≤ L := fun k =>
      (Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ k)).trans
        (hsum.le.trans hB.le)
    have hge := le_total_of_ff hff hm hmn v c hv fun k => ⟨hc k, hcL k⟩
    linarith
  constructor
  · by_contra! h
    exact key (fun _ => true) rfl (by simpa [oriented] using h)
  · by_contra! h
    exact key (fun i => decide (i ≠ b)) (by simp [hab]) (by simpa [oriented] using h)

/-! ## The lune -/

/-- The lune is the all-positive cell of the two zones `a` and `b`. -/
private theorem lune_eq_cell (u : Fin n → Vec D) (β : Fin n → ℝ) (a b : Fin n) :
    lune u β a b = cell ![u a, u b] ![β a, β b] (fun _ => true) := by
  ext x
  simp [lune, cell, oriented, Fin.forall_fin_two]

theorem lune_inradius_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (a b : Fin n)
    (hsep : β a + β b < angle (u a) (u b) ∧ β a + β b < angle (u a) (-u b)) :
    inradius (lune u β a b) = (angle (u a) (-u b) - β a - β b) / 2 := by
  have hneg := angle_neg_right (u a) (u b)
  have hLπ : L = π / 2 := rfl
  have hv : ∀ i, ‖(![u a, u b] : Fin 2 → Vec D) i‖ = 1 := by simp [Fin.forall_fin_two, hu]
  have hc : ∀ i, 0 ≤ (![β a, β b] : Fin 2 → ℝ) i := by simp [Fin.forall_fin_two, hb]
  have hcL : ∀ i, (![β a, β b] : Fin 2 → ℝ) i ≤ L := by simp [Fin.forall_fin_two, hL]
  rw [lune_eq_cell, inradius_eq_radius hD hv hc hcL]
  have fits_iff : ∀ x r, Fits ![u a, u b] ![β a, β b] (fun _ => true) x r ↔
      ‖x‖ = 1 ∧ angle x (u a) + β a + r ≤ L ∧ angle x (u b) + β b + r ≤ L := by
    intro x r
    simp [Fits, oriented, Fin.forall_fin_two]
  apply le_antisymm
  · -- Upper bound: the two walls and the triangle inequality at the center.
    apply radius_le_of_forall (by linarith [hsep.2])
    intro x r _ hf
    obtain ⟨-, h1, h2⟩ := (fits_iff x r).mp hf
    have htri := angle_le_angle_add_angle (u a) x (u b)
    rw [angle_comm (u a) x] at htri
    linarith
  · -- Lower bound: the point of the arc from `u a` to `u b` at the right distances.
    obtain ⟨z, hz, hza, hzb, -⟩ := Four.joining_arc (hu a) (hu b)
      (A := L - β a - (angle (u a) (-u b) - β a - β b) / 2)
      (B := L - β b - (angle (u a) (-u b) - β a - β b) / 2)
      (by linarith [hsep.1, hb b]) (by linarith [hsep.1, hb a]) (by linarith)
      (by linarith [hsep.1, hb a, hb b])
    apply le_radius_of_fits (by norm_num) (x := z)
    rw [fits_iff]
    exact ⟨hz, by linarith, by linarith⟩

/-! ## Proposition 3.2: replacing the pair by one wider zone -/

/-- `mergeLift_fits` with an arbitrary half-width `w` for the new zone. -/
private theorem fits_lift {J : Finset (Fin n)} {m : ℕ} (E : MergeIndex J ≃ Fin m)
    {u : Fin n → Vec D} {β : Fin n → ℝ} {e : Signs n} {z x : Vec D} {w r : ℝ} (s : Signs m)
    (hang : ∀ i ∈ J, angle z (oriented u e i) ≤ w - β i)
    (hf : Fits (mergeData E u z) (mergeData E β w) s x r) :
    Fits u β (mergeLift E e s) x r := by
  refine ⟨hf.1, fun i => ?_⟩
  by_cases hi : i ∈ J
  · have h := hf.2 (E none)
    have ho : oriented u (mergeLift E e s) i =
        if s (E none) then oriented u e i else -oriented u e i := by
      unfold oriented
      cases h₀ : s (E none) <;> cases h₁ : e i <;> simp [mergeLift, hi, h₀, h₁]
    rw [ho]
    cases hs : s (E none) <;> simp [oriented, mergeData, hs] at h ⊢
    · have ha := angle_le_angle_add_angle x (-z) (-(oriented u e i))
      rw [angle_neg_neg] at ha
      have hh := hang i hi
      simp [oriented] at ha hh
      linarith
    · have ha := angle_le_angle_add_angle x z (oriented u e i)
      have hh := hang i hi
      simp [oriented] at ha hh
      linarith
  · simpa [oriented, mergeData, mergeLift, hi] using
      hf.2 (E (some ⟨i, Finset.mem_compl.mpr hi⟩))

/-- The half-widths of the merged arrangement, for an arbitrary new half-width `w`. -/
private theorem mergeData_sum_gen {J : Finset (Fin n)} {m : ℕ} (E : MergeIndex J ≃ Fin m)
    (β : Fin n → ℝ) (w : ℝ) : ∑ k, mergeData E β w k = w + ∑ i ∈ Jᶜ, β i := by
  rw [← E.sum_comp, Fintype.sum_option]
  simp only [mergeData, Equiv.symm_apply_apply, Option.elim_none, Option.elim_some,
    Finset.sum_coe_sort]

/-- Replace the zones of `J` by one zone `(z, w)`. Distinct new signs lift to distinct old signs
with larger radii; old signs `T` missed by the lift are lost from the new objective. -/
private theorem merged_total_le {u : Fin n → Vec D} {β : Fin n → ℝ} {J : Finset (Fin n)}
    {m : ℕ} (E : MergeIndex J ≃ Fin m) (hn : 1 ≤ n) (hJ : J.Nonempty) {e₀ : Signs n}
    {z : Vec D} {w : ℝ} (hang : ∀ i ∈ J, angle z (oriented u e₀ i) ≤ w - β i)
    (T : Finset (Signs n)) (hT : Disjoint (Finset.univ.image (mergeLift E e₀)) T) :
    total (mergeData E u z) (mergeData E β w) + (∑ e ∈ T, radius u β e) / 2 ≤
      total u β + (w - ∑ i ∈ J, β i) := by
  classical
  have hinj := mergeLift_inj E hJ e₀
  have hrad (s : Signs m) :
      radius (mergeData E u z) (mergeData E β w) s ≤ radius u β (mergeLift E e₀ s) :=
    radius_le_of_forall (radius_nonneg _ _ _) fun x r _ hf =>
      le_radius_of_fits hn (fits_lift E s hang hf)
  have hsum : ∑ s, radius (mergeData E u z) (mergeData E β w) s ≤
      ∑ e ∈ Finset.univ.image (mergeLift E e₀), radius u β e := by
    rw [Finset.sum_image hinj.injOn]
    exact Finset.sum_le_sum fun s _ => hrad s
  have hall : ∑ e ∈ Finset.univ.image (mergeLift E e₀), radius u β e +
      ∑ e ∈ T, radius u β e ≤ ∑ e, radius u β e := by
    rw [← Finset.sum_union hT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun e _ _ => radius_nonneg u β e
  have hw := mergeData_sum_gen E β w
  have hβ := Finset.sum_add_sum_compl J β
  unfold total
  rw [hw]
  linarith

/-- The radii of the cells opposite to the lune equal those of the lune. -/
private theorem sum_neg_lune (u : Fin n → Vec D) (β : Fin n → ℝ) (a b : Fin n) :
    ∑ e ∈ Finset.univ.filter (fun e : Signs n => e a = false ∧ e b = false), radius u β e =
      ∑ e ∈ Finset.univ.filter (fun e : Signs n => e a = true ∧ e b = true), radius u β e := by
  apply Finset.sum_nbij' reverseSigns reverseSigns
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simp [reverseSigns, he.1, he.2]
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simp [reverseSigns, he.1, he.2]
  · exact fun e _ => reverseSigns_reverseSigns e
  · exact fun e _ => reverseSigns_reverseSigns e
  · exact fun e _ => (radius_neg_sign u β e).symm

/-- The lift into the pair `a, b` lands on signs with `e a ≠ e b`. -/
private theorem mergeLift_pair {a b : Fin n} (hab : a ≠ b) {m : ℕ}
    (E : MergeIndex ({a, b} : Finset (Fin n)) ≃ Fin m) (s : Signs m) :
    mergeLift E (fun i => decide (i ≠ b)) s b = !(mergeLift E (fun i => decide (i ≠ b)) s a) := by
  cases hs : s (E none) <;> simp [mergeLift, hab, hs]

/-- In a first failure, the replacement of `a, b` by the zone `(v, γ)` has fewer zones; its
objective is at least `L` and at most `Φ + t - ∑_{C ⊆ W} r(C)`. -/
private theorem replace_pair {u : Fin n → Vec D} {β : Fin n → ℝ} (hff : FirstFailure u β)
    {a b : Fin n} (hab : a ≠ b) :
    L + ∑ e ∈ Finset.univ.filter (fun e : Signs n => e a = true ∧ e b = true), radius u β e ≤
      total u β + (angle (u a) (-u b) - β a - β b) / 2 := by
  classical
  have hn := hff.1
  have hu := hff.2.2.1
  have hb : ∀ i, 0 < β i := fun i => (hff.2.2.2.1 i).1
  have hsep := first_failure_separated_proved u β hff a b hab
  have hneg := angle_neg_right (u a) (u b)
  have hLπ : L = π / 2 := rfl
  set t := (angle (u a) (-u b) - β a - β b) / 2 with ht
  set γ := β a + β b + t with hγ
  have hγpos : 0 < γ := by linarith [hb a, hb b]
  have hγL : γ ≤ L := by linarith [hsep.1]
  -- The new pole on the arc from `u a` to `-u b`.
  obtain ⟨v, hv, hva, hvb, -⟩ := Four.joining_arc (y := -u b) (hu a) (by rw [norm_neg]; exact hu b)
    (A := γ - β a) (B := γ - β b) (by linarith [hb b]) (by linarith [hb a])
    (by linarith) (by linarith [hsep.1, hb a, hb b])
  let J : Finset (Fin n) := {a, b}
  let E := Fintype.equivFin (MergeIndex J)
  let e₀ : Signs n := fun i => decide (i ≠ b)
  have hJcard : J.card = 2 := Finset.card_pair hab
  have hJn : J.card ≤ n := by simpa using J.card_le_univ
  have hsize : Fintype.card (MergeIndex J) = n - J.card + 1 := by simp [MergeIndex]
  have hang : ∀ i ∈ J, angle v (oriented u e₀ i) ≤ γ - β i := by
    intro i hi
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa [oriented, e₀, hab] using hva
    · simpa [oriented, e₀] using hvb
  -- The lift misses the lune signs and their opposites.
  let Ppos := Finset.univ.filter (fun e : Signs n => e a = true ∧ e b = true)
  let Pneg := Finset.univ.filter (fun e : Signs n => e a = false ∧ e b = false)
  have hPP : Disjoint Ppos Pneg := by
    rw [Finset.disjoint_left]
    intro e hp hq
    simp only [Ppos, Pneg, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rw [hp.1] at hq
    exact Bool.noConfusion hq.1
  have hdis : Disjoint (Finset.univ.image (mergeLift E e₀)) (Ppos ∪ Pneg) := by
    rw [Finset.disjoint_left]
    intro e he hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp he
    have hpair : mergeLift E e₀ s b = !(mergeLift E e₀ s a) := mergeLift_pair hab E s
    simp only [Ppos, Pneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hpair <;> simp at hpair
  have hmerge := merged_total_le E hn ⟨a, by simp [J]⟩ hang (Ppos ∪ Pneg) hdis
  rw [Finset.sum_union hPP, sum_neg_lune, Finset.sum_pair hab] at hmerge
  -- The new arrangement has fewer zones, so it satisfies the bound.
  have hge := le_total_of_ff hff (by omega) (by omega) (mergeData E u v) (mergeData E β γ)
    (mergeData_forall E (P := fun x : Vec D => ‖x‖ = 1) hu hv)
    (mergeData_forall E (P := fun x : ℝ => 0 < x ∧ x ≤ L) (hff.2.2.2.1) ⟨hγpos, hγL⟩)
  linarith

/-- The components inside the lune are cells with positive signs at `a` and `b`. -/
private theorem cell_sub_lune_iff {u : Fin n → Vec D} {β : Fin n → ℝ} (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) {e : Signs n} (he : (cell u β e).Nonempty) (a b : Fin n) :
    cell u β e ⊆ lune u β a b ↔ e a = true ∧ e b = true := by
  constructor
  · intro hsub
    obtain ⟨x, hx⟩ := he
    obtain ⟨-, hxa, hxb⟩ := hsub hx
    have ha := hx.2 a
    have hb' := hx.2 b
    have sa := wall_sin_nonneg hb hL a
    have sb := wall_sin_nonneg hb hL b
    constructor
    · cases hea : e a
      · simp [oriented, hea] at ha
        exfalso
        linarith
      · rfl
    · cases heb : e b
      · simp [oriented, heb] at hb'
        exfalso
        linarith
      · rfl
  · rintro ⟨hea, heb⟩ x hx
    exact ⟨hx.1, by simpa [oriented, hea] using hx.2 a, by simpa [oriented, heb] using hx.2 b⟩

/-- The inradii of the components inside the lune are at most the radii of the lune signs. -/
private theorem lune_sum_le {u : Fin n → Vec D} {β : Fin n → ℝ} (hD : 2 ≤ D) (hn : 1 ≤ n)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (a b : Fin n)
    (CW : Finset (Set (Vec D)))
    (hCW : (CW : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ lune u β a b}) :
    ∑ K ∈ CW, inradius K ≤
      ∑ e ∈ Finset.univ.filter (fun e : Signs n => e a = true ∧ e b = true), radius u β e := by
  classical
  have bij := components_image hn hu hb hL
  let P := (liveSigns u β).filter (fun e => e a = true ∧ e b = true)
  have hPsub : (P : Set (Signs n)) ⊆ liveSigns u β :=
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hP : CW = P.image (cell u β) := by
    apply Finset.coe_injective
    rw [hCW, Finset.coe_image]
    ext K
    constructor
    · rintro ⟨hK, hsub⟩
      obtain ⟨e, he, rfl⟩ := bij.surjOn hK
      have hne := (mem_live_iff hn hu hb hL).mp (Finset.mem_coe.mp he)
      exact ⟨e, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp he, (cell_sub_lune_iff hb hL hne a b).mp hsub⟩), rfl⟩
    · rintro ⟨e, he, rfl⟩
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have hne := (mem_live_iff hn hu hb hL).mp he'.1
      exact ⟨bij.mapsTo (Finset.mem_coe.mpr he'.1), (cell_sub_lune_iff hb hL hne a b).mpr he'.2⟩
  rw [hP, Finset.sum_image (bij.injOn.mono hPsub)]
  calc ∑ e ∈ P, inradius (cell u β e) = ∑ e ∈ P, radius u β e :=
        Finset.sum_congr rfl fun e _ => inradius_eq_radius hD hu hb hL e
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun e _ _ => radius_nonneg u β e

private theorem inradius_nonneg' (K : Set (Vec D)) : 0 ≤ inradius K := by
  apply Real.sSup_nonneg
  rintro r (hr | hr)
  · exact hr.ge
  · exact hr.1.le

theorem proposition_3_2_proved (u : Fin n → Vec D) (β : Fin n → ℝ) (hff : FirstFailure u β)
    (a b : Fin n) (hab : a ≠ b) :
    (components u β).Finite ∧
      ∀ (C CW : Finset (Set (Vec D))), (C : Set (Set (Vec D))) = components u β →
        (CW : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ lune u β a b} →
        0 < L - ((∑ i, β i) + (∑ K ∈ C, inradius K) / 2) + ∑ K ∈ CW, inradius K ∧
        L - ((∑ i, β i) + (∑ K ∈ C, inradius K) / 2) + ∑ K ∈ CW, inradius K ≤
          (angle (u a) (-u b) - β a - β b) / 2 := by
  have hn := hff.1
  have hD := hff.2.1
  have hu := hff.2.2.1
  have hb0 : ∀ i, 0 ≤ β i := fun i => (hff.2.2.2.1 i).1.le
  have hbL : ∀ i, β i ≤ L := fun i => (hff.2.2.2.1 i).2
  obtain ⟨hfin, hsum⟩ := component_sum_eq hD hn hu hb0 hbL
  refine ⟨hfin, fun C CW hC hCW => ?_⟩
  -- `Φ = total`; the lune part is nonnegative and bounded by the lune signs.
  have hΦ : (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 = total u β := by
    rw [hsum C hC]
    rfl
  have hS0 : 0 ≤ ∑ K ∈ CW, inradius K := Finset.sum_nonneg fun K _ => inradius_nonneg' K
  have hS := lune_sum_le hD hn hu hb0 hbL a b CW hCW
  have hlt := total_lt_of_ff hff
  have hrep := replace_pair hff hab
  rw [hΦ]
  constructor <;> linarith

end TightFrameZones
