/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Cap
import Mathlib.Tactic.Linarith

/-! # From the sum over sign patterns to the geometric inequality -/
@[expose] public section
noncomputable section
namespace SphericalZones
open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}

theorem inradius_eq_radius (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (e : Signs n) :
    inradius (cell u β e) = radius u β e := by
  unfold inradius radius
  congr 1
  ext r
  constructor
  · rintro (hz | ⟨hr,x,hx,h⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hr,x,(cap_fits_iff hd hu hb hL hx hr).mp h⟩
  · rintro (hz | ⟨hr,x,h⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hr,x,h.1,(cap_fits_iff hd hu hb hL h.1 hr).mpr h⟩

theorem radius_pos_iff_cell (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    0 < radius u β e ↔ (cell u β e).Nonempty := by
  rw [radius_pos_iff hn]
  constructor
  · rintro ⟨x,r,hr,h⟩
    refine ⟨x,h.1,fun i => (angle_side_iff h.1 (oriented_unit hu e i) (hb i) (hL i)).mpr ?_⟩
    exact (lt_add_of_pos_right _ hr).trans_le (h.2 i)
  · rintro ⟨x,hx⟩
    let gap := fun i => L - (angle x (oriented u e i) + β i)
    have pos (i : Fin n) : 0 < gap i := sub_pos.mpr
      ((angle_side_iff hx.1 (oriented_unit hu e i) (hb i) (hL i)).mp (hx.2 i))
    have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ gap ne
    refine ⟨x,gap i,pos i,hx.1,fun j => ?_⟩
    have hj := hi j (Finset.mem_univ _)
    unfold gap at *
    linarith

theorem mem_live_iff (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    e ∈ liveSigns u β ↔ (cell u β e).Nonempty := by
  classical
  simp [liveSigns, radius_pos_iff_cell hn hu hb hL]

theorem sum_live_radius (u : Fin n → Vec d) (β : Fin n → ℝ) :
    ∑ e ∈ liveSigns u β, radius u β e = ∑ e : Signs n, radius u β e := by
  classical
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ h
  have hn : ¬ 0 < radius u β e := fun hp => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  exact le_antisymm (le_of_not_gt hn) (radius_nonneg _ _ _)

theorem components_image (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    Set.BijOn (cell u β) (↑(liveSigns u β)) (components u β) := by
  have eq : (↑(liveSigns u β) : Set (Signs n)) = {e | (cell u β e).Nonempty} :=
    Set.ext fun _ => mem_live_iff hn hu hb hL
  rw [eq]
  exact cell_bijective hn hb hL

theorem geometric_iff_signed (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (components u β).Finite ∧ (components u β).ncard = liveCount u β ∧
    (componentBound u β ↔ L ≤ total u β) := by
  classical
  have bij := components_image hn hu hb hL
  let C := (liveSigns u β).image (cell u β)
  have eq : (C : Set (Set (Vec d))) = components u β := by
    rw [show C = _ from rfl, Finset.coe_image, bij.image_eq]
  have fin : (components u β).Finite := eq ▸ C.finite_toSet
  have sum : ∑ c ∈ C, inradius c = ∑ e : Signs n, radius u β e := by
    unfold C
    rw [Finset.sum_image bij.injOn, ← sum_live_radius]
    exact Finset.sum_congr rfl fun e _ => inradius_eq_radius hd hu hb hL e
  refine ⟨fin, ?_, ?_⟩
  · rw [← eq, Set.ncard_coe_finset]
    exact Finset.card_image_of_injOn bij.injOn
  · constructor
    · intro h
      have bound := h.2 C eq
      rw [sum] at bound
      unfold total L
      linarith
    · intro h
      refine ⟨fin, ?_⟩
      intro D hD
      have hdC : D = C := Finset.coe_injective (hD.trans eq.symm)
      rw [hdC, sum]
      unfold total L at h
      linarith

end SphericalZones
