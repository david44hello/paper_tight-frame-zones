/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TightFrameZones.Proofs.Chambers
import TightFrameZones.Proofs.Clearance
import SphericalZones.Enclosure
import SphericalZones.Compression
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Section 2.2: the empty cap and the regular simplex -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### The empty cap -/

/-- For unit vectors, the angle is `L - arcsin` of the inner product. -/
private lemma angle_eq_L_sub_arcsin {x v : Vec D} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    angle x v = L - arcsin ⟪v, x⟫ := by
  unfold SphericalZones.L
  rw [InnerProductGeometry.angle, hx, hv, mul_one, div_one, real_inner_comm,
    Real.arccos_eq_pi_div_two_sub_arcsin]

/-- At zero widths, a unit point with clearance at least `r` centers a fitting ball of
radius `r`. -/
private lemma fits_of_le_clearance (hn : 1 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    {e : Signs n} {x : Vec D} (hx : ‖x‖ = 1) {r : ℝ} (hr : r ≤ clearance u (fun _ => 0) e x) :
    Fits u (fun _ => 0) e x r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨hx, fun i => ?_⟩
  have hc : clearance u (fun _ => 0) e x = ⨅ j, (arcsin ⟪oriented u e j, x⟫ - (0 : ℝ)) := rfl
  have hi := ciInf_le (f := fun j => arcsin ⟪oriented u e j, x⟫ - (0 : ℝ))
    (Set.finite_range _).bddBelow i
  show angle x (oriented u e i) + 0 + r ≤ L
  rw [angle_eq_L_sub_arcsin hx (oriented_unit hu e i)]
  rw [hc] at hr
  linarith

/-- Some sign pattern has `H(s) ≥ L/n`: otherwise a common half-width `α < L/n` above every
`H(s)` leaves every cell empty, and the covering bound gives `π ≤ 2nα < π`. -/
private lemma exists_large_chamber (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) : ∃ e : Signs n, L / n ≤ chamberRadius u e := by
  by_contra! hsmall
  obtain ⟨e0, -, he0⟩ := Finset.exists_max_image Finset.univ (chamberRadius u)
    Finset.univ_nonempty
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := by unfold SphericalZones.L; positivity
  have hLn : 0 < L / n := div_pos hL hnpos
  have h0 : 0 ≤ chamberRadius u e0 := radius_nonneg _ _ _
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (chamberRadius u e0 + L / n) / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by linarith
  have hαn : α < L / n := by linarith [hsmall e0]
  have hαL : α ≤ L := hαn.le.trans (div_le_self hL.le (by exact_mod_cast hn))
  -- At common half-width `α` every radius `[H(s) - α]_+` vanishes, so nothing is uncovered.
  have hempty : uncovered u (common n α) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨e, he⟩ := exists_cell_of_uncovered hx
    have hpos := (radius_pos_iff_cell (β := common n α) (e := e) hn hu (fun _ => hα0.le)
      (fun _ => hαL)).mpr ⟨x, he⟩
    rw [common_width_radius_proved hn u α hα0.le e] at hpos
    have hneg : chamberRadius u e - α ≤ 0 := by linarith [he0 e (Finset.mem_univ _)]
    unfold pos at hpos
    rw [max_eq_right hneg] at hpos
    exact lt_irrefl _ hpos
  -- The covering bound: `π ≤ 2nα < 2n(L/n) = π`.
  have hcov := covering_width (β := common n α) hD hn hu (fun _ => hα0) (fun _ => hαL) hempty
  have hsum : ∑ i, common n α i = n * α := by simp [common]
  have hlt : (n : ℝ) * α < n * (L / n) := mul_lt_mul_of_pos_left hαn hnpos
  rw [mul_div_cancel₀ _ hnpos.ne'] at hlt
  unfold SphericalZones.L at hlt
  linarith

theorem empty_cap_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ (e : Signs n) (x : Vec D), ‖x‖ = 1 ∧ openCap x (L / n) ⊆ cell u (fun _ => 0) e ∧
      L / n ≤ chamberRadius u e := by
  obtain ⟨e, he⟩ := exists_large_chamber hD hn u hu
  have hb : ∀ _ : Fin n, (0 : ℝ) ≤ 0 := fun _ => le_rfl
  have hL : 0 < L := by unfold SphericalZones.L; positivity
  have hLn : 0 < L / n := div_pos hL (by exact_mod_cast hn)
  -- A maximizer `x` of the clearance: its clearance is `h_s`, and `[h_s]_+ = H(s) ≥ L/n`.
  obtain ⟨⟨x, hx, hcl⟩, -, hrad⟩ :=
    inradius_formula_proved hD hn u hu (fun _ => 0) hb (fun _ => hL.le) e
  have hpos : L / n ≤ pos (maxClearance u (fun _ => 0) e) := by
    rw [← hrad]
    exact he
  have hmax : L / n ≤ maxClearance u (fun _ => 0) e := by
    unfold pos at hpos
    rcases le_max_iff.mp hpos with h | h
    · exact h
    · linarith
  have hfit : Fits u (fun _ => 0) e x (L / n) :=
    fits_of_le_clearance hn hu hx (by rw [hcl]; exact hmax)
  exact ⟨e, x, hx, (cap_fits_iff hD hu hb (fun _ => hL.le) hx hLn).mpr hfit, he⟩

/-! ### The regular simplex -/

/-- Each pole of a regular simplex is orthogonal to the sum of the poles. -/
private lemma simplex_inner_sum (hn : 2 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (i : Fin n) : ⟪u i, ∑ j, u j⟫ = 0 := by
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => hs i j (Finset.ne_of_mem_erase hj).symm]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, real_inner_self_eq_norm_sq, hu, nsmul_eq_mul, Nat.cast_sub (by omega),
    Nat.cast_one]
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith : (0 : ℝ) < n - 1).ne'
  field_simp
  ring

theorem simplex_mixed_signs_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
    (hn : 2 ≤ n) (e : Signs n) (hne : (cell u (fun _ => 0) e).Nonempty) :
    (∃ i, e i = true) ∧ ∃ j, e j = false := by
  obtain ⟨x, -, hx⟩ := hne
  -- The poles sum to zero, so their inner products with `x` sum to zero.
  have hsum : ∑ j, u j = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), sum_inner]
    exact Finset.sum_eq_zero fun i _ => simplex_inner_sum hn hu hs i
  have hzero : ∑ i, ⟪u i, x⟫ = 0 := by rw [← sum_inner, hsum, inner_zero_left]
  -- On the cell every oriented inner product is positive.
  have hpos : 0 < ∑ i, ⟪oriented u e i, x⟫ :=
    Finset.sum_pos (fun i _ => by simpa using hx i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_⟩
  · by_contra! hall
    have hor : ∀ i, oriented u e i = -u i := fun i => by
      have : e i = false := by simpa using hall i
      simp [oriented, this]
    simp [hor, hzero] at hpos
  · by_contra! hall
    have hor : ∀ i, oriented u e i = u i := fun i => by
      have : e i = true := by simpa using hall i
      simp [oriented, this]
    simp [hor, hzero] at hpos

/-- The Gram matrix of a regular simplex is invariant under permutations of the poles. -/
private lemma simplex_gram_perm {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ⟪u (σ i), u (σ j)⟫ = ⟪u i, u j⟫ := by
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hu]
  · rw [hs _ _ (σ.injective.ne hij), hs _ _ hij]

/-- Two families with the same Gram matrix differ by a linear isometry of the whole space: the map
`∑ c_i v_i ↦ ∑ c_i w_i` is a well-defined isometry of the span, extended to the whole space. -/
private lemma exists_isometry_of_gram {v w : Fin n → Vec D}
    (h : ∀ i j, ⟪v i, v j⟫ = ⟪w i, w j⟫) :
    ∃ T : Vec D ≃ₗᵢ[ℝ] Vec D, ∀ i, T (v i) = w i := by
  let f := Fintype.linearCombination ℝ v
  let g := Fintype.linearCombination ℝ w
  -- `f` and `g` have the same inner products, hence the same kernel.
  have hfg : ∀ c c', ⟪f c, f c'⟫ = ⟪g c, g c'⟫ := by
    intro c c'
    simp only [f, g, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  have hker : LinearMap.ker f ≤ LinearMap.ker g := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← hfg, hc, inner_zero_left]
  -- The induced map on `range f`, the span of the family, sends `f c` to `g c`.
  let L0 : LinearMap.range f →ₗ[ℝ] Vec D :=
    ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hL0 : ∀ c, L0 ⟨f c, LinearMap.mem_range_self f c⟩ = g c := by
    intro c
    simp [L0]
  have hinner : ∀ x y, ⟪L0 x, L0 y⟫ = ⟪x, y⟫ := by
    rintro ⟨_, c, rfl⟩ ⟨_, c', rfl⟩
    rw [hL0, hL0, Submodule.coe_inner]
    exact (hfg c c').symm
  let L1 := (L0.isometryOfInner hinner).extend
  refine ⟨L1.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have hv : f (Pi.single i 1) = v i := by simp [f]
  have hw : g (Pi.single i 1) = w i := by simp [g]
  have hmem : v i ∈ LinearMap.range f := ⟨Pi.single i 1, hv⟩
  calc (L1.toLinearIsometryEquiv rfl) (v i)
      = L1 ((⟨v i, hmem⟩ : LinearMap.range f) : Vec D) := rfl
    _ = L0 ⟨v i, hmem⟩ := LinearIsometry.extend_apply _ _
    _ = L0 ⟨f (Pi.single i 1), LinearMap.mem_range_self f _⟩ := by congr 2; exact hv.symm
    _ = w i := by rw [hL0, hw]

theorem simplex_orthogonal_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
    (σ : Equiv.Perm (Fin n)) :
    ∃ T : Vec D ≃ₗᵢ[ℝ] Vec D, ∀ i, T (u i) = u (σ i) :=
  exists_isometry_of_gram fun i j => (simplex_gram_perm hu hs σ i j).symm

/-- Reindexing the poles by `σ` turns a ball for the pattern `e ∘ σ` into one for `e`. -/
private lemma fits_comp_perm (u : Fin n → Vec D) (σ : Equiv.Perm (Fin n)) (e : Signs n)
    (x : Vec D) (r : ℝ) :
    Fits u (fun _ => 0) (e ∘ σ) x r ↔ Fits (u ∘ σ.symm) (fun _ => 0) e x r := by
  have ho : ∀ i, oriented u (e ∘ σ) i = oriented (u ∘ σ.symm) e (σ i) := fun i => by
    simp [oriented]
  unfold Fits
  simp only [ho]
  constructor
  · rintro ⟨hx, hfit⟩
    refine ⟨hx, fun j => ?_⟩
    simpa using hfit (σ.symm j)
  · rintro ⟨hx, hfit⟩
    exact ⟨hx, fun i => hfit (σ i)⟩

private lemma chamberRadius_comp_perm (u : Fin n → Vec D) (σ : Equiv.Perm (Fin n))
    (e : Signs n) : chamberRadius u (e ∘ σ) = chamberRadius (u ∘ σ.symm) e := by
  unfold chamberRadius radius
  simp only [fits_comp_perm]

theorem simplex_permutation_proved (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (σ : Equiv.Perm (Fin n)) (e : Signs n) :
    chamberRadius u (e ∘ σ) = chamberRadius u e := by
  rw [chamberRadius_comp_perm]
  -- `u ∘ σ⁻¹` has the Gram matrix of `u`, so all radii agree.
  have hu' : ∀ i, ‖(u ∘ σ.symm) i‖ = 1 := fun i => hu _
  exact congrFun (same_gram (β := fun _ => 0) hn hu' hu (fun _ => le_rfl)
    (fun i j => simplex_gram_perm hu hs σ.symm i j)).1 e

theorem simplex_orbit_count_proved (n : ℕ) (hn : 5 ≤ n) :
    (∀ k, 1 ≤ k → 2 * k < n → n ≤ n.choose k) ∧
      (Even n → (n.choose 2 : ℝ) / 2 ≤ (n.choose (n / 2) : ℝ) / 2 ∧
        (n : ℝ) ≤ (n.choose 2 : ℝ) / 2) := by
  refine ⟨fun k hk1 => ?_, fun _ => ⟨?_, ?_⟩⟩
  · -- `choose n k` increases from `choose n 1 = n` while `k < n/2`.
    induction k, hk1 using Nat.le_induction with
    | base => intro _; simp
    | succ k hk ih =>
      intro hk2
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  · have h := Nat.choose_le_middle 2 n
    have h' : (n.choose 2 : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast h
    linarith
  · -- `C(n,2)/2 = n(n-1)/4 ≥ n` for `n ≥ 5`.
    rw [Nat.cast_choose_two]
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-! ### `n` sign pairs in one orbit -/

/-- The sign pattern that is `true` exactly on `s`. -/
private def indic (s : Finset (Fin n)) : Signs n := fun i => decide (i ∈ s)

private lemma indic_injective : Function.Injective (indic (n := n)) := by
  intro s t h
  ext i
  simpa [indic] using congrFun h i

private lemma reverse_indic (s : Finset (Fin n)) : reverseSigns (indic s) = indic sᶜ := by
  funext i
  simp [reverseSigns, indic]

private lemma card_indic (s : Finset (Fin n)) :
    (Finset.univ.filter fun i => indic s i = true).card = s.card := by
  congr 1
  ext i
  simp [indic]

/-- Two sign patterns with the same number of `true` entries differ by a permutation. -/
private lemma exists_perm_of_card {f g : Signs n}
    (h : (Finset.univ.filter fun i => f i = true).card =
      (Finset.univ.filter fun i => g i = true).card) :
    ∃ σ : Equiv.Perm (Fin n), f = g ∘ σ := by
  have hc : ∀ f : Signs n, (Finset.univ.filter fun i => f i = false) =
      (Finset.univ.filter fun i => f i = true)ᶜ := by
    intro f
    ext i
    simp
  -- The fibres over `true` and over `false` have equal sizes.
  have hfib : ∀ b : Bool, Fintype.card {i // f i = b} = Fintype.card {i // g i = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases b
    · rw [hc, hc, Finset.card_compl, Finset.card_compl, h]
    · exact h
  refine ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hfib b), ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-- A family of at least `n` sets of size `k`, `1 ≤ k < n`, containing no complementary pair. -/
private lemma exists_family (hn : 5 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n) :
    ∃ P : Finset (Finset (Fin n)), n ≤ P.card ∧ (∀ s ∈ P, s.card = k) ∧ ∀ s ∈ P, sᶜ ∉ P := by
  obtain ⟨hsmall, hmid⟩ := simplex_orbit_count_proved n hn
  have hall : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card = n.choose k := by
    simp
  by_cases hk : 2 * k = n
  · -- `n = 2k`: keep the `k`-sets that contain `0`, one from each complementary pair.
    let i0 : Fin n := ⟨0, by omega⟩
    let Q := (Finset.univ.powersetCard k).filter fun s : Finset (Fin n) => i0 ∈ s
    have hcover : Finset.univ.powersetCard k ⊆ Q ∪ Q.image compl := by
      intro s hs
      have hsk := (Finset.mem_powersetCard.mp hs).2
      by_cases h0 : i0 ∈ s
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h0⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨sᶜ, ?_, compl_compl s⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_compl, Fintype.card_fin]
          omega
        · exact Finset.mem_compl.mpr h0
    have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have himg := Finset.card_image_le (s := Q) (f := compl)
    have hmid' := hmid ⟨k, by omega⟩
    rw [show n / 2 = k by omega] at hmid'
    have h2n : (2 * n : ℝ) ≤ n.choose k := by linarith [hmid'.1, hmid'.2]
    have h2n' : 2 * n ≤ n.choose k := by exact_mod_cast h2n
    refine ⟨Q, by omega, fun s hs => ?_, fun s hs hc => ?_⟩
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
    · exact Finset.mem_compl.mp (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hs).2
  · -- `n ≠ 2k`: a complement has size `n - k ≠ k`, so all `k`-sets will do.
    refine ⟨Finset.univ.powersetCard k, ?_, fun s hs => (Finset.mem_powersetCard.mp hs).2,
      fun s hs hc => ?_⟩
    · rw [hall]
      rcases lt_or_gt_of_ne hk with h | h
      · exact hsmall k hk1 h
      · rw [← Nat.choose_symm hk2.le]
        exact hsmall (n - k) (by omega) (by omega)
    · have h1 := (Finset.mem_powersetCard.mp hs).2
      have h2 := (Finset.mem_powersetCard.mp hc).2
      rw [Finset.card_compl, Fintype.card_fin] at h2
      omega

theorem simplex_n_pairs_proved (hD : 2 ≤ D) (hn : 5 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (e : Signs n) (hmix : (∃ i, e i = true) ∧ ∃ j, e j = false) :
    ∃ T : Finset (Signs n), T.card = n ∧ PairFree T ∧
      ∀ e' ∈ T, (∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ) ∧ chamberRadius u e' = chamberRadius u e := by
  -- The orbit argument is purely combinatorial: the dimension bound is not needed.
  have _ := hD
  obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hmix
  -- `k`: the number of `true` entries of `e`, with `1 ≤ k < n`.
  let s0 := Finset.univ.filter fun i => e i = true
  have hk1 : 1 ≤ s0.card := Finset.card_pos.mpr ⟨i0, by simp [s0, hi0]⟩
  have hk2 : s0.card < n := by
    have hj : j0 ∉ s0 := by simp [s0, hj0]
    have hlt : s0 ⊂ Finset.univ :=
      (Finset.subset_univ _).ssubset_of_not_subset fun h => hj (h (Finset.mem_univ j0))
    simpa using Finset.card_lt_card hlt
  -- `n` of the patterns with `k` trues, no two opposite; all are permutations of `e`.
  obtain ⟨P, hPcard, hPk, hPfree⟩ := exists_family hn hk1 hk2
  obtain ⟨t, htP, htn⟩ := Finset.exists_subset_card_eq hPcard
  refine ⟨t.image indic, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ indic_injective, htn]
  · intro e' he' hrev
    obtain ⟨s, hst, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨s', hst', hss'⟩ := Finset.mem_image.mp hrev
    rw [reverse_indic] at hss'
    rw [indic_injective hss'] at hst'
    exact hPfree s (htP hst) (htP hst')
  · intro e' he'
    obtain ⟨s, hst, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨σ, hσ⟩ := exists_perm_of_card (f := indic s) (g := e)
      (by rw [card_indic]; exact hPk s (htP hst))
    exact ⟨⟨σ, hσ⟩, by rw [hσ, simplex_permutation_proved (by omega) u hu hs σ e]⟩

end TightFrameZones
