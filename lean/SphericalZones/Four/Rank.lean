/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Descent
public import SphericalZones.Four.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding four independent poles at a selected minimum -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open Filter Topology NormedSpace

section Balance

variable {I : Type} [Fintype I] {u : Fin n → Vec d}
    {c : I → Fin n → ℝ} {x : I → Vec d} {p : I → ℝ}

theorem tangent_sum_apply (u : Fin n → Vec d) (c : I → Fin n → ℝ) (x : I → Vec d)
    (p : I → ℝ) (i : Fin n) :
    (∑ s, p s • rowTangent u (c s) (x s)) i =
      ∑ s, p s • rowTangent u (c s) (x s) i := by
  let f : PoleTuple n d →ₗ[ℝ] Vec d := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin n => Vec d) i
  exact (map_sum f _ _).trans (Finset.sum_congr rfl fun s _ => map_smul f (p s) _)

theorem balanced_columns (hi : LinearIndependent ℝ u)
    (hrad : ∀ s, ∑ i, c s i • u i = x s)
    (hz : ∑ s, p s • rowTangent u (c s) (x s) = 0) (i j : Fin n) :
    ∑ s, p s * c s i * c s j =
      if i = j then ∑ s, p s * c s i * ⟪u i, x s⟫ else 0 := by
  have he := congrArg (fun z : PoleTuple n d => z i) hz
  change (∑ s, p s • rowTangent u (c s) (x s)) i = (0 : Vec d) at he
  rw [tangent_sum_apply] at he
  simp only [rowTangent_apply, smul_sub, ← mul_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul, sub_eq_zero] at he
  let D := ∑ s, p s * c s i * ⟪u i, x s⟫
  have hlin : ∑ j, (∑ s, p s * c s i * c s j) • u j =
      ∑ j, (if i = j then D else 0) • u j := by
    calc
      _ = ∑ s, (p s * c s i) • x s := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [← hrad s, Finset.smul_sum]
        simp only [mul_smul]
      _ = D • u i := by simpa only [D, mul_assoc] using he
      _ = _ := by simp [ite_smul]
  exact Fintype.linearIndependent_iffₛ.mp hi _ _ hlin j

theorem balanced_mass (hi : LinearIndependent ℝ u)
    (hrad : ∀ s, ∑ i, c s i • u i = x s) (hx : ∀ s, ‖x s‖ = 1)
    (hp : ∑ s, p s = 1) (hz : ∑ s, p s • rowTangent u (c s) (x s) = 0) :
    ∑ i, columnMass p c i = 1 := by
  have hD (i) : columnMass p c i = ∑ s, p s * c s i * ⟪u i, x s⟫ := by
    simpa only [columnMass, sq, mul_assoc, ite_true] using balanced_columns hi hrad hz i i
  simp_rw [hD]
  rw [Finset.sum_comm]
  apply Eq.trans _ hp
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [mul_assoc, ← Finset.mul_sum, ← real_inner_smul_left, ← sum_inner]
  rw [hrad s, real_inner_self_eq_norm_sq, hx s]
  ring

/-- The separating direction may be chosen tangent to each pole. -/
theorem common_tangent [Nonempty I] (hu : ∀ i, ‖u i‖ = 1) (hi : LinearIndependent ℝ u)
    (hrad : ∀ s, ∑ i, c s i • u i = x s) (hx : ∀ s, ‖x s‖ = 1)
    (r : I → ℝ) (b : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, r i + ∑ j, b j < L)
    (contact : ∀ s, ∑ i, |c s i| * sin (r s + b i) = 1) :
    ∃ z : PoleTuple n d, (∀ i, ⟪u i, z i⟫ = 0) ∧
      ∀ s, 0 < ⟪z, rowTangent u (c s) (x s)⟫ := by
  obtain ⟨z, w, hw, hw1, hsum, hmin⟩ :=
    nearest_combo (fun s => rowTangent u (c s) (x s))
  have hne : z ≠ 0 := by
    intro hz
    have he := hsum.trans hz
    have orth (i j) (hne : i ≠ j) : ∑ s, w s * c s i * c s j = 0 := by
      rw [balanced_columns hi hrad he, ite_eq_right hne]
    exact no_orthogonal_contacts hw hw1 orth (balanced_mass hi hrad hx hw1 he).le
      r b hr hb hs contact
  refine ⟨z, ?_, fun s => (sq_pos_of_pos (norm_pos_iff.mpr hne)).trans_le (hmin s)⟩
  intro i
  rw [← hsum, tangent_sum_apply, inner_sum]
  exact Finset.sum_eq_zero fun s _ => by
    rw [real_inner_smul_right, rowTangent_orthogonal hu, mul_zero]

end Balance

variable {v : Fin 4 → Vec d} {b : Fin 4 → ℝ}

/-- Under linear independence the contact combinations could all be made
strictly shorter, including those from the zero-clearance rows. -/
theorem Selected.dependent (h : Selected v b) : ¬ LinearIndependent ℝ v := by
  classical
  intro hi
  let I := ↥(pairRows v b)
  let _ : Nonempty I := h.rows_nonempty.to_subtype
  let r : I → ℝ := fun s => radius v b s.1
  have hr (s : I) : 0 ≤ r s := radius_nonneg _ _ _
  have hc (s : I) : ∃ x a, Contact v b s.1 x (r s) a :=
    contact_at_radius (by decide) h.unit h.pos (mem_pairRows.mp s.2).1
  choose x a ha using hc
  let c : I → Fin 4 → ℝ := fun s => coeff s.1 (a s)
  have hrad (s : I) : ∑ i, c s i • v i = x s := (ha s).signed_sum
  have hx (s : I) : ‖x s‖ = 1 := (ha s).fit.1
  have he (s : I) : ∑ i, |c s i| * sin (r s + b i) = 1 := by
    unfold c
    simp_rw [abs_coeff s.1 (ha s).nonneg, add_comm (r s)]
    exact (ha s).sum
  obtain ⟨z, hz, hdir⟩ := common_tangent h.unit hi hrad hx r b hr
    (fun i => (h.pos i).le) h.row_total he
  let w (t : ℝ) := fun i => normalize (displaced v z t i)
  have hv (t : ℝ) (i : Fin 4) : ‖w t i‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp
      ((zero_lt_one.trans_le (displaced_large h.unit hz t i)).ne'))
  have hblock : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s : I, ∀ y, ¬ Fits (w t) b s.1 y (r s) := by
    rw [eventually_all]
    exact fun s => (ha s).eventually_blocks h.unit (fun i => (h.pos i).le) (hr s) z hz (hdir s)
  have hw : Tendsto (fun t => (w t, b)) (𝓝[>] (0 : ℝ)) (𝓝 (v, b)) :=
    ((displaced_tendsto h.unit z).mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hdead : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, ¬ Feasible v b e → ¬ Feasible (w t) b e := by
    rw [eventually_all]
    intro e
    by_cases hfe : Feasible v b e
    · exact Eventually.of_forall fun _ h' => (h' hfe).elim
    · filter_upwards [hw.eventually (eventually_infeasible (by decide) h.unit hfe)] with t ht
      exact fun _ => ht
  obtain ⟨t, ht, hd⟩ := (hblock.and hdead).exists
  exact h.decrease_impossible (hv t) hd fun e he' => ht ⟨e, he'⟩

end SphericalZones.Four
