/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Opening
public import SphericalZones.Merge
public import SphericalZones.Antipodes
public import SphericalZones.Four.Cut
import Mathlib.Tactic.Linarith

/-! # Rank-two families, including the circle and zero half-widths -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {W : Submodule ℝ (Vec d)}

theorem oriented_mem (hW : ∀ i, u i ∈ W) (e : Signs n) (i : Fin n) : oriented u e i ∈ W := by
  unfold oriented
  split
  · exact hW i
  · exact W.neg_mem (hW i)

theorem center_mem (hW : ∀ i, u i ∈ W) (β : Fin n → ℝ) (e : Signs n) : center u β e ∈ W :=
  W.sum_mem (t := Finset.univ) (f := fun i => sin (β i) • oriented u e i)
    (fun i _ => W.smul_mem _ (oriented_mem hW e i))

theorem projection_pos (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hW : y ∈ W)
    (h : angle x y < L) : W.starProjection x ≠ 0 ∧
    angle (normalize (W.starProjection x)) y ≤ angle x y := by
  have hp : 0 < ⟪y,x⟫ := by
    rw [real_inner_comm x y,inner_eq_cos_angle_of_norm_eq_one hx hy]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,angle_nonneg x y],h⟩
  have h0 : W.starProjection x ≠ 0 := by
    intro hzero
    rw [← proj_inner x hW,hzero,inner_zero_right] at hp
    exact lt_irrefl _ hp
  refine ⟨h0,?_⟩
  apply (Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg x y,angle_le_pi x y⟩
    ⟨angle_nonneg _ _,angle_le_pi _ _⟩).mp
  rw [← inner_eq_cos_angle_of_norm_eq_one hx hy,
    ← inner_eq_cos_angle_of_norm_eq_one (norm_normalize h0) hy,
    real_inner_comm y x,real_inner_comm y,NormedSpace.normalize,real_inner_smul_right,proj_inner x hW]
  rw [le_inv_mul_iff₀ (norm_pos_iff.mpr h0)]
  exact mul_le_of_le_one_left hp.le ((W.norm_starProjection_apply_le x).trans_eq hx)

/-- A positive fitting radius is preserved by projection and normalization. -/
theorem project_fits (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i)
    (hW : ∀ i, u i ∈ W) {r : ℝ} (hr : 0 < r) (hf : Fits u β e x r) :
    normalize (W.starProjection x) ∈ W ∧ Fits u β e (normalize (W.starProjection x)) r := by
  have hi (i : Fin n) := projection_pos hf.1 (oriented_unit hu e i) (oriented_mem hW e i)
    (by linarith [hf.2 i,hb i])
  exact ⟨W.smul_mem _ (W.starProjection_apply_mem _),norm_normalize (hi ⟨0,hn⟩).1,
    fun i => by linarith [(hi i).2,hf.2 i]⟩

theorem merge_in_plane (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hW : ∀ i, u i ∈ W) (hB : ∑ i, β i < L) (h : ¬ MergeFree u β) :
    ∃ (m : ℕ) (v : Fin m → Vec d) (b : Fin m → ℝ), 1 ≤ m ∧ m < n ∧
      (∀ k, ‖v k‖ = 1) ∧ (∀ k, 0 < b k) ∧ (∀ k, v k ∈ W) ∧ total v b ≤ total u β := by
  obtain ⟨e,J,z,hJ,hz,hang⟩ := exists_merge hu hb hB h
  have hcard : J.card ≤ n := by simpa using J.card_le_univ
  have hne := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hJ)
  have hsmall := (subset_width_le hb J).trans_lt hB
  have hi (i : Fin n) (h : i ∈ J) :=
    projection_pos hz (oriented_unit hu e i) (oriented_mem hW e i)
      (by linarith [hang i h,hb i])
  obtain ⟨i,hij⟩ := hne
  have hne : J.Nonempty := ⟨i,hij⟩
  let v := normalize (W.starProjection z)
  have hv : ‖v‖ = 1 := norm_normalize (hi i hij).1
  have hvW : v ∈ W := W.smul_mem _ (W.starProjection_apply_mem _)
  have hang' : ∀ j ∈ J, angle v (oriented u e j) ≤ (∑ j ∈ J, β j) - β j :=
    fun j hj => (hi j hj).2.trans (hang j hj)
  let E := Fintype.equivFin (MergeIndex J)
  have hsize : Fintype.card (MergeIndex J) = n - J.card + 1 := by simp [MergeIndex]
  have hpos := Finset.sum_pos (s := J) (fun j _ => hb j) hne
  refine ⟨_,mergeData E u v,mergeData E β (∑ j ∈ J, β j),by omega,by omega,
    mergeData_forall E (P := fun x : Vec d => ‖x‖ = 1) hu hv,
    mergeData_forall E (P := fun t : ℝ => 0 < t) hb hpos,
    mergeData_forall E (P := fun x : Vec d => x ∈ W) hW hvW,?_⟩
  exact (compare_fits (by omega) (mergeLift E e) (mergeLift_inj E hne e)
    (mergeData_sum E β) (fun s _ _ => mergeLift_fits E s hang')).2

theorem low_rank_positive (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hdim : Module.finrank ℝ W ≤ 2) (hW : ∀ i, u i ∈ W) :
    L ≤ total u β := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hB : ∑ i, β i < L
    · by_cases h : MergeFree u β
      · exact planar_opening hd hn hu hb hB h hdim (fun e _ => center_mem hW β e)
      obtain ⟨m,v,b,hp,hlt,hv,hb',hw',htot⟩ := merge_in_plane hu hb hW hB h
      exact (ih m hlt hp hv hb' hw').trans htot
    · exact (le_of_not_gt hB).trans (width_sum_le_total _ _)

/-- All nonnegative widths, for a family of poles spanning at most a plane. -/
theorem low_rank (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (hdim : Module.finrank ℝ W ≤ 2)
    (hW : ∀ i, u i ∈ W) : L ≤ total u β := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m; exact (one_total u β hu hL).ge
    have hm : 1 ≤ m := by omega
    by_cases hp : ∀ i, 0 < β i
    · exact low_rank_positive hd hn hu hp hdim hW
    push Not at hp
    obtain ⟨k,hk⟩ := hp
    apply le_trans _ (Four.delete_zero hm (hu k) hb (le_antisymm hk (hb k)))
    exact ih hm (fun i => hu _) (fun i => hb _) (fun i => hL _) (fun i => hW _)

/-- The circle inequality for any number of zones. -/
theorem circle_bound (hn : 1 ≤ n) (u : Fin n → Vec 2) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) : componentBound u β := by
  apply (geometric_iff_signed (by decide : 2 ≤ 2) hn hu hb hL).2.2.mpr
  exact low_rank (by decide) hn hu hb hL (W := ⊤) (by simp) (fun _ => Submodule.mem_top)

end SphericalZones
