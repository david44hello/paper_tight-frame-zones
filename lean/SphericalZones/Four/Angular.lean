/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Slack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Angular contact weights and their normalized radial form -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {u : Fin n → Vec d} {β a μ : Fin n → ℝ} {e : Signs n} {x : Vec d} {r : ℝ}

/-- Unit direction toward a wall at angular clearance r when the wall is tight. -/
def tangent (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) (x : Vec d)
    (r : ℝ) (i : Fin n) : Vec d :=
  (cos (β i + r))⁻¹ • (oriented u e i - sin (β i + r) • x)

structure Angular (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) (x : Vec d)
    (r : ℝ) (μ : Fin n → ℝ) : Prop where
  fit : Fits u β e x r
  nonneg : ∀ i, 0 ≤ μ i
  total : ∑ i, μ i = 1
  tight : ∀ i, μ i ≠ 0 → ⟪oriented u e i, x⟫ = sin (β i + r)
  balance : ∑ i, μ i • tangent u β e x r i = 0

theorem tangent_unit (hu : ∀ i, ‖u i‖ = 1) (hx : ‖x‖ = 1) {i : Fin n}
    (ht : ⟪oriented u e i, x⟫ = sin (β i + r)) (hc : 0 < cos (β i + r)) :
    ‖tangent u β e x r i‖ = 1 ∧ ⟪tangent u β e x r i, x⟫ = 0 := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [tangent, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_pow,
      norm_sub_sq_real, oriented_unit hu, real_inner_smul_right, ht, norm_smul, hx,
      Real.norm_eq_abs, mul_one, sq_abs]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (β i + r)]
  · rw [tangent, real_inner_smul_left, inner_sub_left, ht, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hx]
    ring

def angularWeights (β a : Fin n → ℝ) (r : ℝ) (i : Fin n) :=
  (∑ j, a j * cos (β j + r))⁻¹ * (a i * cos (β i + r))

theorem Contact.to_angular (ha : Contact u β e x r a) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hr : 0 ≤ r) (hc : ∀ i, 0 < cos (β i + r)) :
    Angular u β e x r (angularWeights β a r) := by
  let D := ∑ i, a i * cos (β i + r)
  obtain ⟨k, hk⟩ := ha.some_pos
  have hD : 0 < D := Finset.sum_pos' (fun j _ => mul_nonneg (ha.nonneg j) (hc j).le)
    ⟨k, Finset.mem_univ _, mul_pos hk (hc k)⟩
  refine ⟨ha.fit, fun i => mul_nonneg (inv_nonneg.mpr hD.le)
    (mul_nonneg (ha.nonneg i) (hc i).le), ?_, ?_, ?_⟩
  · unfold angularWeights
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hD.ne'
  · intro i hi
    apply ha.tight hu hb hr
    intro hz
    exact hi (by simp [angularWeights, hz])
  · have term (i) : angularWeights β a r i • tangent u β e x r i =
        D⁻¹ • (a i • oriented u e i - (a i * sin (β i + r)) • x) := by
      unfold tangent
      rw [← mul_smul]
      have hcoef : angularWeights β a r i * (cos (β i + r))⁻¹ = D⁻¹ * a i := by
        change D⁻¹ * (a i * cos (β i + r)) * (cos (β i + r))⁻¹ = _
        rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (hc i).ne', mul_one]
      rw [hcoef, mul_smul, smul_sub (a i), mul_smul]
    simp_rw [term, ← Finset.smul_sum, Finset.sum_sub_distrib, ha.radial,
      ← Finset.sum_smul, ha.sum, one_smul, sub_self, smul_zero]

theorem angular_exists (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hr : 0 ≤ r) (hL : ∀ i, β i + r < L) (h : Best u β e x r) :
    ∃ μ, Angular u β e x r μ := by
  obtain ⟨a, ha⟩ := contact_exists hn hu hb hr h
  exact ⟨_, ha.to_angular hu (fun i => (hb i).le) hr
    (fun i => cos_pos_of_width (add_pos_of_pos_of_nonneg (hb i) hr) (hL i))⟩

theorem Angular.to_contact (h : Angular u β e x r μ) (hc : ∀ i, 0 < cos (β i + r))
    (hs : ∀ i, 0 < sin (β i + r)) :
    ∃ a, Contact u β e x r a ∧ angularWeights β a r = μ := by
  let w := fun i => μ i * (cos (β i + r))⁻¹
  have hw (i) : 0 ≤ w i := mul_nonneg (h.nonneg i) (inv_pos.mpr (hc i)).le
  obtain ⟨k, hk⟩ : ∃ k, 0 < μ k := by
    by_contra! hnon
    have hz := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hnon i)
    linarith [h.total]
  let S := ∑ i, w i * sin (β i + r)
  have hS : 0 < S := Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (hs j).le)
    ⟨k, Finset.mem_univ _, mul_pos (mul_pos hk (inv_pos.mpr (hc k))) (hs k)⟩
  have hr : ∑ i, w i • oriented u e i = S • x := by
    have ht := h.balance
    simp only [tangent, ← mul_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at ht
    simpa only [S, w, mul_assoc] using sub_eq_zero.mp ht
  let a := fun i => S⁻¹ * w i
  have he (i) : a i * cos (β i + r) = S⁻¹ * μ i := by
    unfold a w
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (hc i).ne', mul_one]
  refine ⟨a, ⟨h.fit, fun i => mul_nonneg (inv_pos.mpr hS).le (hw i), ?_, ?_⟩, ?_⟩
  · simp only [a, mul_assoc, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · simp_rw [a, mul_smul, ← Finset.smul_sum, hr, inv_smul_smul₀ hS.ne']
  · funext i
    simp only [angularWeights, he, ← Finset.mul_sum, h.total, mul_one, inv_inv,
      mul_inv_cancel_left₀ hS.ne']

end SphericalZones.Four
