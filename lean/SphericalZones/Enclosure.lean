/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.TwoPairs
public import SphericalZones.Four.Optimum
import Mathlib.Tactic.Linarith

/-! # The covering and one-pair cases -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

theorem covering_width (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (h : uncovered u β = ∅) :
    π ≤ 2 * ∑ i, β i := by
  have he : components u β = ∅ := by simp [components,h]
  have hcount := (geometric_iff_signed hd hn hu (fun i => (hb i).le) hL).2.1
  have hm : liveCount u β = 0 := by rw [← hcount,he,Set.ncard_empty]
  have ht := two_pairs_proof hd hn u β hu hb hL (by omega)
  have hem : liveSigns u β = ∅ := Finset.card_eq_zero.mp hm
  rw [total,← sum_live_radius,hem,Finset.sum_empty,L] at ht
  linarith

theorem unique_pair_fit (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (hB : ∑ i, β i < L)
    (hm : (components u β).ncard ≤ 2) :
    ∃ (e : Signs n) (x : Vec d), Fits u β e x (L - ∑ i, β i) := by
  have hc := (geometric_iff_signed hd hn hu (fun i => (hb i).le) hL).2.1
  rw [hc] at hm
  have ht := two_pairs_proof hd hn u β hu hb hL (by omega)
  rw [total,← sum_live_radius] at ht
  obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ (radius u β)
    (Finset.univ_nonempty : (Finset.univ : Finset (Signs n)).Nonempty)
  have hs := Finset.sum_le_sum (s := liveSigns u β) (fun f _ => he f (Finset.mem_univ _))
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have htwo : ((liveSigns u β).card : ℝ) ≤ 2 := by unfold liveCount at hm; exact_mod_cast hm
  have hrad : L - ∑ i, β i ≤ radius u β e := by
    linarith [mul_le_mul_of_nonneg_right htwo (radius_nonneg u β e)]
  obtain ⟨x,hx⟩ := Four.best_of_live hn hu ((sub_pos.mpr hB).trans_le hrad)
  exact ⟨e,x,hx.fit.mono hrad⟩

/-- If there is at most one pair of gaps and the half-width sum is less than
π/2, a zone of that half-width contains every original zone. -/
theorem one_pair_enclosure (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (hB : ∑ i, β i < L)
    (hm : (components u β).ncard ≤ 2) :
    ∃ x : Vec d, ‖x‖ = 1 ∧ ∀ y : Vec d, ‖y‖ = 1 → ∀ i,
      |⟪u i,y⟫| ≤ sin (β i) → |⟪x,y⟫| ≤ sin (∑ j, β j) := by
  obtain ⟨e,x,hx⟩ := unique_pair_fit hd hn hu hb hL hB hm
  refine ⟨x,hx.1,?_⟩
  intro y hy i hi
  have havoid {z : Vec d} {s : Signs n} (hf : Fits u β s z (L - ∑ j, β j)) :
      ⟪z,y⟫ ≤ sin (∑ j, β j) := by
    by_contra! h
    have hnn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hb j).le)
    have hθ := (angle_side_iff hy hf.1 hnn hB.le).mp h
    have hsub := (cap_fits_iff hd hu (fun j => (hb j).le) hL hf.1 (sub_pos.mpr hB)).mpr hf
    have hmem : y ∈ openCap z (L - ∑ j, β j) :=
      ⟨hy,by rw [angle_comm]; linarith⟩
    exact hi.not_gt ((cell_uncovered _ _ _ (hsub hmem)).2 i)
  rw [abs_le]
  exact ⟨by have h := havoid hx.reverse; rw [inner_neg_left] at h; linarith,havoid hx⟩

end SphericalZones
