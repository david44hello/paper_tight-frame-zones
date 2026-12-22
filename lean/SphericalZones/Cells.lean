/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Components of the open complement -/
@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {x y : Vec d}

theorem wall_sin_nonneg (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (i : Fin n) :
    0 ≤ sin (β i) := by
  apply sin_nonneg_of_nonneg_of_le_pi (hb i)
  apply (hL i).trans
  unfold L
  linarith [Real.pi_pos]

theorem oriented_abs (u : Fin n → Vec d) (e : Signs n) (i : Fin n) (x : Vec d) :
    |⟪oriented u e i, x⟫| = |⟪u i, x⟫| := by
  unfold oriented
  split <;> simp

theorem cell_uncovered (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    cell u β e ⊆ uncovered u β := by
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  rw [← oriented_abs u e]
  exact (hx.2 i).trans_le (le_abs_self _)

theorem exists_cell_of_uncovered (hx : x ∈ uncovered u β) :
    ∃ e, x ∈ cell u β e := by
  classical
  let e : Signs n := fun i => decide (0 ≤ ⟪u i, x⟫)
  refine ⟨e, hx.1, fun i => ?_⟩
  by_cases h : 0 ≤ ⟪u i, x⟫
  · simpa [e, oriented, h, abs_of_nonneg h] using hx.2 i
  · simpa [e, oriented, h, abs_of_neg (lt_of_not_ge h)] using hx.2 i

theorem cell_sign_unique (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (he : x ∈ cell u β e) (hf : x ∈ cell u β f) : e = f := by
  funext i
  have hp := (wall_sin_nonneg hb hL i).trans_lt (he.2 i)
  have hq := (wall_sin_nonneg hb hL i).trans_lt (hf.2 i)
  unfold oriented at hp hq
  cases h : e i <;> cases k : f i <;> simp [h,k] at hp hq ⊢ <;> linarith

private theorem chord_inner_gt (hx : x ∈ cell u β e) (hy : y ∈ cell u β e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    sin (β i) < ⟪oriented u e i, (1-t) • x + t • y⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ht.1 with h | h
  · simpa [← h] using hx.2 i
  · linarith [mul_le_mul_of_nonneg_left (hx.2 i).le (sub_nonneg.mpr ht.2),
               mul_lt_mul_of_pos_left (hy.2 i) h]

private theorem chord_norm_le (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖(1-t) • x + t • y‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1, hx, hy]
  linarith

theorem cell_preconnected (hn : 1 ≤ n) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) (e : Signs n) : IsPreconnected (cell u β e) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let c : ℝ → Vec d := fun t => (1-t) • x + t • y
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ≠ 0 := by
    let i : Fin n := ⟨0,hn⟩
    have h : 0 < ⟪oriented u e i,c t⟫ :=
      (wall_sin_nonneg hb hL i).trans_lt (chord_inner_gt hx hy ht i)
    intro he
    simp [he] at h
  let path : ℝ → Vec d := fun t => normalize (c t)
  have cont : ContinuousOn path (Icc 0 1) := by
    have cc : Continuous c := by unfold c; fun_prop
    exact (cc.norm.continuousOn.inv₀ fun t ht =>
      norm_ne_zero_iff.mpr (hc t ht)).smul cc.continuousOn
  refine ⟨path '' Icc 0 1, ?_, ?_, ?_, isPreconnected_Icc.image path cont⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨norm_normalize_eq_one_iff.mpr (hc t ht), fun i => ?_⟩
    change sin (β i) < ⟪oriented u e i, ‖c t‖⁻¹ • c t⟫
    rw [real_inner_smul_right, lt_inv_mul_iff₀ (norm_pos_iff.mpr (hc t ht))]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (wall_sin_nonneg hb hL i)
      (chord_norm_le hx.1 hy.1 ht)) (chord_inner_gt hx hy ht i)
  · exact ⟨0, by simp, by simp [path, c, normalize_eq_self_of_norm_eq_one hx.1]⟩
  · exact ⟨1, by simp, by simp [path, c, normalize_eq_self_of_norm_eq_one hy.1]⟩

theorem component_eq_cell (hn : 1 ≤ n) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (hx : x ∈ cell u β e) : connectedComponentIn (uncovered u β) x = cell u β e := by
  have hsub := cell_uncovered u β e
  refine Subset.antisymm ?_ ((cell_preconnected hn hb hL e).subset_connectedComponentIn hx hsub)
  intro y hy
  have hyu := connectedComponentIn_subset _ _ hy
  refine ⟨hyu.1, fun i => ?_⟩
  have hi := hyu.2 i
  rw [← oriented_abs u e] at hi
  by_contra! h
  have hz : 0 ∈ Icc ⟪oriented u e i,y⟫ ⟪oriented u e i,x⟫ := by
    refine ⟨?_, le_trans (wall_sin_nonneg hb hL i) (hx.2 i).le⟩
    by_contra! hp
    rw [abs_of_pos hp] at hi
    exact hi.not_ge h
  have hc : Continuous (fun z => ⟪oriented u e i, z⟫) := by fun_prop
  obtain ⟨z,hz',hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hy (mem_connectedComponentIn (hsub hx)) hc.continuousOn hz
  have hzi := (connectedComponentIn_subset _ _ hz').2 i
  change ⟪oriented u e i,z⟫ = 0 at hz0
  rw [← oriented_abs u e,hz0,abs_zero] at hzi
  exact hzi.not_ge (wall_sin_nonneg hb hL i)

theorem cell_bijective (hn : 1 ≤ n)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    Set.BijOn (cell u β) {e | (cell u β e).Nonempty} (components u β) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro e ⟨x,hx⟩
    exact ⟨x, cell_uncovered _ _ _ hx, component_eq_cell hn hb hL hx⟩
  · rintro e ⟨x,hx⟩ f _ hef
    exact cell_sign_unique hb hL hx (show x ∈ cell u β f by rwa [← hef])
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he⟩ := exists_cell_of_uncovered hx
    exact ⟨e, ⟨x,he⟩, (component_eq_cell hn hb hL he).symm⟩

end SphericalZones
