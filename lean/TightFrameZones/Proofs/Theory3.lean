/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import SphericalZones.Antipodes
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! # Theorem 3.1's active set and the deletion implication of Section 7 -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## The active set of a clearance maximizer -/

/-- Inner products of unit vectors lie in `[-1, 1]`. -/
private lemma inner_bounds {a y : Vec D} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ ⟪a, y⟫ ∧ ⟪a, y⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm a y
  rw [ha, hy, one_mul] at h
  exact abs_le.mp h

/-- The clearance is attained by some zone. -/
private lemma clearance_attained (hn : 1 ≤ n) (u : Fin n → Vec D) (β : Fin n → ℝ)
    (e : Signs n) (y : Vec D) :
    ∃ j, clearance u β e y = arcsin ⟪oriented u e j, y⟫ - β j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => arcsin ⟪oriented u e i, y⟫ - β i
  exact ⟨j, le_antisymm (ciInf_le (Set.finite_range _).bddBelow j) (le_ciInf hj)⟩

/-- The clearance is at most each angular term. -/
private lemma clearance_le (u : Fin n → Vec D) (β : Fin n → ℝ) (e : Signs n) (y : Vec D)
    (i : Fin n) : clearance u β e y ≤ arcsin ⟪oriented u e i, y⟫ - β i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- A point of the convex hull of `g '' A` is a convex combination supported on `A`. -/
private lemma exists_weights {g : Fin n → Vec D} {A : Finset (Fin n)} {z : Vec D}
    (hz : z ∈ convexHull ℝ (g '' A)) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≠ 0 → i ∈ A) ∧ ∑ i, a i = 1 ∧
      z = ∑ i, a i • g i := by
  classical
  let K : Set (Vec D) := {z | ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≠ 0 → i ∈ A) ∧
    ∑ i, a i = 1 ∧ z = ∑ i, a i • g i}
  -- each `g i` with `i ∈ A` is in `K`
  have hsub : g '' A ⊆ K := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨Pi.single i 1, fun j => ?_, fun j hj => ?_, by simp, by simp [Pi.single_apply]⟩
    · by_cases hji : j = i <;> simp [hji]
    · by_cases hji : j = i
      · exact hji ▸ hi
      · simp [hji] at hj
  -- `K` is convex: mix the weights
  have hK : Convex ℝ K := by
    rintro _ ⟨a, ha0, haA, ha1, rfl⟩ _ ⟨b, hb0, hbA, hb1, rfl⟩ p q hp hq hpq
    refine ⟨fun i => p * a i + q * b i, fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · have := ha0 i
      have := hb0 i
      positivity
    · by_contra hiA
      have h1 : a i = 0 := by_contra fun h => hiA (haA i h)
      have h2 : b i = 0 := by_contra fun h => hiA (hbA i h)
      simp [h1, h2] at hi
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha1, hb1]
      linarith
    · simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  exact convexHull_min hsub hK hz

/-- Moving from `x` along the great circle towards `v` strictly increases `⟪a, ·⟫` for small
positive times when `⟪a, v⟫ > 0` (the derivative at time zero). -/
private lemma eventually_inner_gt {x v a : Vec D} (hc : 0 < ⟪a, v⟫) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪a, x⟫ < ⟪a, cos t • x + sin t • v⟫ := by
  let F : ℝ → ℝ := fun t => cos t * ⟪a, x⟫ + sin t * ⟪a, v⟫
  have hF : ∀ t, ⟪a, cos t • x + sin t • v⟫ = F t := fun t => by
    simp only [F, inner_add_right, real_inner_smul_right]
  have hd : HasDerivWithinAt F ⟪a, v⟫ (Ioi 0) 0 := by
    have h := ((Real.hasDerivAt_cos 0).mul_const ⟪a, x⟫).add
      ((Real.hasDerivAt_sin 0).mul_const ⟪a, v⟫)
    simp only [sin_zero, cos_zero, neg_zero, zero_mul, one_mul, zero_add] at h
    exact h.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  filter_upwards [hd.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right ht0] at ht
  have h0 : F 0 = ⟪a, x⟫ := by simp [F]
  rw [hF, ← h0]
  linarith

/-- The great circle through a unit `x` and a unit tangent `v` stays on the sphere. -/
private lemma norm_curve {x v : Vec D} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hxv : ⟪x, v⟫ = 0)
    (t : ℝ) : ‖cos t • x + sin t • v‖ = 1 := by
  have h2 : ‖cos t • x + sin t • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hxv, hx, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, mul_zero, mul_zero,
      sq_abs, sq_abs]
    linarith [sin_sq_add_cos_sq t]
  have := norm_nonneg (cos t • x + sin t • v)
  nlinarith

/-- No unit tangent direction raises every active term: else the clearance would increase. -/
private lemma no_raising_direction (hn : 1 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    {β : Fin n → ℝ} {e : Signs n} {x v : Vec D} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (hxv : ⟪x, v⟫ = 0)
    (hmax : ∀ y : Vec D, ‖y‖ = 1 → clearance u β e y ≤ clearance u β e x)
    (hraise : ∀ i, arcsin ⟪oriented u e i, x⟫ - β i = clearance u β e x →
      0 < ⟪oriented u e i, v⟫) : False := by
  have ho : ∀ i, ‖oriented u e i‖ = 1 := oriented_unit hu e
  have hy := norm_curve hx hv hxv
  -- for small positive `t`, every angular term at the moved point exceeds the old clearance
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      clearance u β e x < arcsin ⟪oriented u e i, cos t • x + sin t • v⟫ - β i := by
    rw [eventually_all]
    intro i
    by_cases hi : arcsin ⟪oriented u e i, x⟫ - β i = clearance u β e x
    · -- an active term strictly increases
      filter_upwards [eventually_inner_gt (x := x) (hraise i hi)] with t ht
      have := arcsin_lt_arcsin (inner_bounds (ho i) hx).1 ht (inner_bounds (ho i) (hy t)).2
      linarith
    · -- an inactive term stays above the clearance nearby
      have hgt : clearance u β e x < arcsin ⟪oriented u e i, x⟫ - β i :=
        lt_of_le_of_ne (clearance_le u β e x i) (Ne.symm hi)
      have hc : Continuous fun t : ℝ =>
          arcsin ⟪oriented u e i, cos t • x + sin t • v⟫ - β i :=
        (continuous_arcsin.comp (continuous_const.inner
          ((continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)))).sub
          continuous_const
      have h0 := hc.tendsto 0
      simp only [cos_zero, sin_zero, one_smul, zero_smul, add_zero] at h0
      exact nhdsWithin_le_nhds (h0.eventually_const_lt hgt)
  obtain ⟨t, ht⟩ := hev.exists
  obtain ⟨j, hj⟩ := clearance_attained hn u β e (cos t • x + sin t • v)
  have := hmax _ (hy t)
  linarith [ht j]

theorem active_combination_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (hspan : Submodule.span ℝ (Set.range u) = ⊤) (β : Fin n → ℝ)
    (e : Signs n) (x : Vec D) (hx : ‖x‖ = 1)
    (hmax : ∀ y : Vec D, ‖y‖ = 1 → clearance u β e y ≤ clearance u β e x)
    (hang : ∀ i, 0 < β i + clearance u β e x ∧ β i + clearance u β e x < L) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧
      (∀ i, a i ≠ 0 → ⟪oriented u e i, x⟫ = sin (β i + clearance u β e x)) ∧
      ∃ c : ℝ, 0 < c ∧ x = c • ∑ i, a i • oriented u e i := by
  classical
  -- the dimension and spanning hypotheses are not needed for this step
  have _ := hD
  have _ := hspan
  have ho : ∀ i, ‖oriented u e i‖ = 1 := oriented_unit hu e
  -- the active set: the zones attaining the clearance
  let A : Finset (Fin n) :=
    Finset.univ.filter fun i => arcsin ⟪oriented u e i, x⟫ - β i = clearance u β e x
  have hmemA : ∀ i, i ∈ A ↔ arcsin ⟪oriented u e i, x⟫ - β i = clearance u β e x := by
    simp [A]
  obtain ⟨j, hj⟩ := clearance_attained hn u β e x
  have hjA : j ∈ A := (hmemA j).2 hj.symm
  -- an active term has `⟪o_i, x⟫ = sin (β_i + h) > 0`
  have hsin : ∀ i ∈ A, ⟪oriented u e i, x⟫ = sin (β i + clearance u β e x) := by
    intro i hi
    have hb := inner_bounds (ho i) hx
    rw [← sin_arcsin hb.1 hb.2]
    congr 1
    linarith [(hmemA i).1 hi]
  have hpos : ∀ i ∈ A, 0 < ⟪oriented u e i, x⟫ := by
    intro i hi
    rw [hsin i hi]
    exact sin_pos_of_pos_of_lt_pi (hang i).1
      ((hang i).2.trans (by unfold SphericalZones.L; linarith [pi_pos]))
  -- the tangential parts of the active poles
  let g : Fin n → Vec D := fun i => oriented u e i - ⟪oriented u e i, x⟫ • x
  by_cases h0 : (0 : Vec D) ∈ convexHull ℝ (g '' A)
  · -- `0 = ∑ a_i g_i` gives `∑ a_i o_i = σ x` with `σ = ∑ a_i ⟪o_i, x⟫ > 0`
    obtain ⟨a, ha0, haA, ha1, hsum⟩ := exists_weights h0
    set σ := ∑ i, a i * ⟪oriented u e i, x⟫ with hσdef
    have hσ : 0 < σ := by
      obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt
        (show ∑ _i : Fin n, (0 : ℝ) < ∑ i, a i by simp [ha1])
      refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
      · by_cases hai : a i = 0
        · simp [hai]
        · exact mul_nonneg (ha0 i) (hpos i (haA i hai)).le
      · exact mul_pos hk (hpos k (haA k hk.ne'))
    have hcomb : ∑ i, a i • oriented u e i = σ • x := by
      have hexp : ∑ i, a i • g i = ∑ i, a i • oriented u e i - σ • x := by
        simp only [g, smul_sub, smul_smul, Finset.sum_sub_distrib, hσdef, Finset.sum_smul]
      rw [← sub_eq_zero, ← hexp, ← hsum]
    refine ⟨a, ha0, fun i hi => hsin i (haA i hi), σ⁻¹, inv_pos.2 hσ, ?_⟩
    rw [hcomb, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  · -- otherwise a separating functional gives a tangent direction raising all active terms
    exfalso
    obtain ⟨f, c, hf0, hfc⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((A.finite_toSet.image g).isClosed_convexHull ℝ) h0
    rw [map_zero] at hf0
    let w : Vec D := (InnerProductSpace.toDual ℝ (Vec D)).symm f
    have hw : ∀ z, ⟪w, z⟫ = f z := fun z => InnerProductSpace.toDual_symm_apply
    let w' : Vec D := w - ⟪w, x⟫ • x
    have hxw' : ⟪x, w'⟫ = 0 := by
      simp only [w', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
        real_inner_comm x w]
      ring
    have hgw : ∀ i ∈ A, 0 < ⟪oriented u e i, w'⟫ := by
      intro i hi
      have h1 := hfc _ (subset_convexHull ℝ _ (Set.mem_image_of_mem g (Finset.mem_coe.2 hi)))
      rw [← hw] at h1
      have h2 : ⟪oriented u e i, w'⟫ = ⟪w, g i⟫ := by
        simp only [w', g, inner_sub_right, real_inner_smul_right]
        rw [real_inner_comm w (oriented u e i)]
        ring
      linarith
    have hw'0 : w' ≠ 0 := fun hz => by
      have := hgw j hjA
      rw [hz, inner_zero_right] at this
      exact lt_irrefl _ this
    have hnw : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
    -- the unit tangent direction
    refine no_raising_direction hn hu (v := ‖w'‖⁻¹ • w') hx ?_ ?_ hmax fun i hi => ?_
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']
    · rw [real_inner_smul_right, hxw', mul_zero]
    · rw [real_inner_smul_right]
      exact mul_pos (inv_pos.2 hnw) (hgw i ((hmemA i).2 hi))

/-! ## The deletion implication -/

/-- The printed inequality gives `L ≤ total`. -/
private lemma le_total_of_componentBound (hD : 2 ≤ D) (hn : 1 ≤ n) {u : Fin n → Vec D}
    {β : Fin n → ℝ} (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (h : componentBound u β) : L ≤ total u β := by
  obtain ⟨fin, hs⟩ := phiEq_total hD hn hu hb hL
  have h2 := h.2 fin.toFinset (by simp)
  have h3 := hs fin.toFinset (by simp)
  unfold SphericalZones.L
  linarith

theorem deletion_implication_proved {m : ℕ} (u : Fin (m + 1) → Vec D) (β : Fin (m + 1) → ℝ)
    (hff : FirstFailure u β) (k : Fin (m + 1))
    (hraise : (Finset.univ.filter fun e : Signs m =>
      radius u β (Four.extendSign k e true) + radius u β (Four.extendSign k e false) <
        radius (u ∘ k.succAbove) (β ∘ k.succAbove) e).card ≤ 2) :
    False := by
  obtain ⟨-, hD, hu, hβ, hfail, hmin⟩ := hff
  have hb : ∀ i, 0 ≤ β i := fun i => (hβ i).1.le
  have hL : ∀ i, β i ≤ L := fun i => (hβ i).2
  -- the failing arrangement has `total < L`
  have hlt : total u β < L := lt_of_not_ge fun h =>
    hfail (componentBound_of_le_total hD (by omega) hu hb hL h)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- one zone: `total = L`
    exact hlt.ne (one_total u β hu hL)
  · -- deleting wall `k` does not raise `total`, so the smaller arrangement fails too
    have hdel : total (u ∘ k.succAbove) (β ∘ k.succAbove) ≤ total u β :=
      Four.delete_of_exceptions hm (hu k) hb _ hraise fun e he => by
        simpa [Four.childSum] using he
    refine hmin m (by omega) ⟨hm, D, u ∘ k.succAbove, β ∘ k.succAbove, hD, fun i => hu _,
      fun i => hβ _, fun h => ?_⟩
    have := le_total_of_componentBound (u := u ∘ k.succAbove) (β := β ∘ k.succAbove) hD hm
      (fun i => hu _) (fun i => hb _) (fun i => hL _) h
    linarith

end TightFrameZones
