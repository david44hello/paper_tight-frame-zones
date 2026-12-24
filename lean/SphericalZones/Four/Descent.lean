/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Contact
public import SphericalZones.Four.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous descent of the contact rows

A tangent step makes each pole at least unit length before normalization.
Its length can be absorbed in the nonnegative coefficient of each wall.
Consequently a strict decrease for the unnormalized combinations suffices.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open NormedSpace Filter Topology
variable {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}
    {x : Vec d} {r : ℝ} {a : Fin n → ℝ}

def coeff (e : Signs n) (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  if e i then a i else -a i

theorem abs_coeff (e : Signs n) (ha : ∀ i, 0 ≤ a i) (i : Fin n) :
    |coeff e a i| = a i := by
  unfold coeff
  split <;> simp [abs_of_nonneg (ha i)]

theorem coeff_smul (e : Signs n) (a : Fin n → ℝ) (u : Fin n → Vec d) (i : Fin n) :
    coeff e a i • u i = a i • oriented u e i := by
  unfold coeff oriented
  split <;> simp

theorem Contact.signed_sum (h : Contact u β e x r a) :
    ∑ i, coeff e a i • u i = x := by
  simp_rw [coeff_smul]
  exact h.radial

theorem Contact.blocks (h : Contact u β e x r a) (hb : ∀ i, 0 ≤ β i) (hr : 0 ≤ r)
    (w : Fin n → Vec d) (hw : ∀ i, 1 ≤ ‖w i‖)
    (hsmall : ‖∑ i, coeff e a i • w i‖ < 1) (y : Vec d) :
    ¬ Fits (fun i => normalize (w i)) β e y r := by
  intro hf
  have hw' (i : Fin n) : ‖normalize (w i)‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp (by linarith [hw i]))
  have hle : 1 ≤ ⟪∑ i, coeff e a i • w i, y⟫ := by
    rw [← h.sum, sum_inner]
    apply Finset.sum_le_sum
    intro i _
    rw [coeff_smul, real_inner_smul_left]
    apply mul_le_mul_of_nonneg_left _ (h.nonneg i)
    have hinner := fit_inner (u := fun j => normalize (w j)) hw' hb hr hf i
    have he : oriented w e i = ‖w i‖ • oriented (fun j => normalize (w j)) e i := by
      unfold oriented
      split <;> simp [norm_smul_normalize]
    rw [he, real_inner_smul_left]
    have hs : 0 ≤ sin (β i + r) := Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg (hb i) hr)
      (by have hi := hf.2 i; unfold L at hi
          linarith [angle_nonneg y (oriented (fun j => normalize (w j)) e i), Real.pi_pos])
    exact hinner.trans (le_mul_of_one_le_left (hs.trans hinner) (hw i))
  have hh := real_inner_le_norm (∑ i, coeff e a i • w i) y
  rw [hf.1, mul_one] at hh
  exact hsmall.not_ge (hle.trans hh)

abbrev PoleTuple (n d : ℕ) := PiLp 2 (fun _ : Fin n => Vec d)

def rowTangent (u : Fin n → Vec d) (c : Fin n → ℝ) (x : Vec d) : PoleTuple n d :=
  WithLp.toLp 2 fun i => c i • (x - ⟪u i, x⟫ • u i)

theorem rowTangent_apply (u : Fin n → Vec d) (c : Fin n → ℝ) (x : Vec d) (i : Fin n) :
    rowTangent u c x i = c i • (x - ⟪u i, x⟫ • u i) := rfl

theorem rowTangent_orthogonal (hu : ∀ i, ‖u i‖ = 1) (c : Fin n → ℝ) (x : Vec d) (i : Fin n) :
    ⟪u i, rowTangent u c x i⟫ = 0 := by
  rw [rowTangent_apply, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu i]
  ring

theorem rowTangent_inner (u : Fin n → Vec d) (c : Fin n → ℝ) (x : Vec d)
    (z : PoleTuple n d) (hz : ∀ i, ⟪u i, z i⟫ = 0) :
    ⟪z, rowTangent u c x⟫ = ⟪x, ∑ i, c i • z i⟫ := by
  rw [PiLp.inner_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (rowTangent u c x i), rowTangent_apply, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left, hz i, real_inner_smul_right]
  ring

def displaced (u : Fin n → Vec d) (z : PoleTuple n d) (t : ℝ) (i : Fin n) : Vec d :=
  u i - t • z i

theorem displaced_large (hu : ∀ i, ‖u i‖ = 1) {z : PoleTuple n d}
    (hz : ∀ i, ⟪u i, z i⟫ = 0) (t : ℝ) (i : Fin n) : 1 ≤ ‖displaced u z t i‖ := by
  have hs : 1 ≤ ‖displaced u z t i‖ ^ 2 := by
    rw [displaced, norm_sub_sq_real, hu i, real_inner_smul_right, hz i]
    nlinarith [sq_nonneg ‖t • z i‖]
  nlinarith [norm_nonneg (displaced u z t i)]

theorem displaced_tendsto (hu : ∀ i, ‖u i‖ = 1) (z : PoleTuple n d) :
    Tendsto (fun t : ℝ => fun i => normalize (displaced u z t i)) (𝓝 0) (𝓝 u) := by
  rw [tendsto_pi_nhds]
  intro i
  have hc : ContinuousAt (fun t => displaced u z t i) 0 := by unfold displaced; fun_prop
  have hne : ‖displaced u z 0 i‖ ≠ 0 := by simp [displaced, hu]
  have hs : ContinuousAt (fun t => normalize (displaced u z t i)) 0 :=
    (hc.norm.inv₀ hne).smul hc
  simpa [NormedSpace.normalize, displaced, hu] using hs.tendsto

theorem strict_displacement (hx : ‖x‖ = 1) (y : Vec d) (h : 0 < ⟪x, y⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖x - t • y‖ < 1 := by
  have hc : Tendsto (fun t : ℝ => t * ‖y‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t * ‖y‖ ^ 2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [hc.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 2 * ⟪x, y⟫)),
    self_mem_nhdsWithin] with t ht ht₀
  change 0 < t at ht₀
  change t * ‖y‖ ^ 2 < 2 * ⟪x, y⟫ at ht
  have hh : ‖x - t • y‖ ^ 2 < 1 := by
    rw [norm_sub_sq_real, hx, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht₀]
    linarith [mul_lt_mul_of_pos_left ht ht₀]
  nlinarith

theorem Contact.eventually_blocks (h : Contact u β e x r a)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hr : 0 ≤ r)
    (z : PoleTuple n d) (hz : ∀ i, ⟪u i, z i⟫ = 0)
    (hpos : 0 < ⟪z, rowTangent u (coeff e a) x⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y, ¬Fits (fun i => normalize (displaced u z t i)) β e y r := by
  rw [rowTangent_inner _ _ _ _ hz] at hpos
  filter_upwards [strict_displacement h.fit.1 _ hpos] with t ht
  apply h.blocks hb hr (displaced u z t) (displaced_large hu hz t)
  have he : ∑ i, coeff e a i • displaced u z t i = x - t • ∑ i, coeff e a i • z i := by
    simp only [displaced, smul_sub, Finset.sum_sub_distrib, h.signed_sum, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rwa [he]

end SphericalZones.Four
