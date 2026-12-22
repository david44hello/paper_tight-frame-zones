/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Descent
public import SphericalZones.Four.Faces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First-order upper bounds for contact radii

Use the infinitesimal boost with the parameter reversed. Tangent steps are
normalized only after bounding the unnormalized contact combination.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open Filter Topology NormedSpace
variable {v : Fin 4 → Vec d} {b a : Fin 4 → ℝ} {e : Signs 4}
    {x y : Vec d} {r : ℝ}

def move (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (z : Vec d) : PoleTuple 4 d :=
  rowTangent v (fun i => sin (b i)) z

def widthRate (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (z : Vec d) (i : Fin 4) : ℝ :=
  -cos (b i) * ⟪v i, z⟫

def movingWidth (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (z : Vec d) (t : ℝ) (i : Fin 4) : ℝ :=
  b i + t * widthRate v b z i

def movingPole (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (z : Vec d) (t : ℝ) (i : Fin 4) : Vec d :=
  normalize (displaced v (move v b z) t i)

theorem Selected.moving_large (h : Selected v b) (z : Vec d) (t : ℝ) (i : Fin 4) :
    1 ≤ ‖displaced v (move v b z) t i‖ :=
  displaced_large h.unit (rowTangent_orthogonal h.unit (fun m => sin (b m)) z) t i

theorem Selected.moving_unit (h : Selected v b) (z : Vec d) (t : ℝ) (i : Fin 4) :
    ‖movingPole v b z t i‖ = 1 :=
  norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp
    (zero_lt_one.trans_le (h.moving_large z t i)).ne')

theorem Selected.moving_admissible (h : Selected v b) (z : Vec d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, movingWidth v b z t i ∈ Ioo (0 : ℝ) L := by
  rw [eventually_all]
  intro i
  have ht : Tendsto (fun t => movingWidth v b z t i) (𝓝[>] 0) (𝓝 (b i)) := by
    have hc : Continuous (fun t => movingWidth v b z t i) := by unfold movingWidth; fun_prop
    simpa [movingWidth] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ht.eventually (Ioo_mem_nhds (h.pos i) (h.ltL i))

def contactMass (b a : Fin 4 → ℝ) (r : ℝ) := ∑ i, a i * cos (b i + r)

def force (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (e : Signs 4) (x : Vec d)
    (r : ℝ) (a : Fin 4 → ℝ) : Vec d :=
  (contactMass b a r)⁻¹ •
    ∑ i, ((a i * cos r) • v i - (coeff e a i * sin (b i)) • x)

theorem Selected.strict_add (h : Selected v b) (e : Signs 4) (i : Fin 4) :
    b i + radius v b e < L := by
  have hne := reverseSigns_ne (by decide : 1 ≤ 4) e
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := radius v b)
    (Finset.subset_univ {e, reverseSigns e}) (fun j _ _ => radius_nonneg _ _ _)
  rw [Finset.sum_insert (by simp [Ne.symm hne]), Finset.sum_singleton, radius_neg_sign] at hs
  have hle := Finset.single_le_sum (f := b) (fun j _ => (h.pos j).le) (Finset.mem_univ i)
  have hh := h.small
  unfold total at hh
  linarith

theorem Contact.mass_pos (ha : Contact v b e x r a) (h : Selected v b) (hr : 0 ≤ r) :
    0 < contactMass b a r := by
  have hcos (i : Fin 4) := cos_pos_of_width (add_pos_of_pos_of_nonneg (h.pos i) hr)
    ((add_le_add le_rfl (le_radius_of_fits (by decide) ha.fit)).trans_lt (h.strict_add e i))
  obtain ⟨i, hi⟩ := ha.some_pos
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ha.nonneg j) (hcos j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hcos i)⟩

theorem Contact.signed_tight (ha : Contact v b e x r a) (h : Selected v b)
    (hr : 0 ≤ r) (i : Fin 4) :
    coeff e a i * ⟪x, v i⟫ = a i * sin (b i + r) := by
  rw [← real_inner_smul_right, coeff_smul, real_inner_smul_right, real_inner_comm]
  by_cases hi : a i = 0
  · simp [hi]
  · rw [ha.tight h.unit (fun j => (h.pos j).le) hr hi]

theorem Contact.rate_identity (ha : Contact v b e x r a) (h : Selected v b)
    (hr : 0 ≤ r) (z : Vec d) (s : ℝ) :
    (∑ i, a i * (cos (b i + r) * (widthRate v b z i + s))) +
      ⟪x, ∑ i, coeff e a i • move v b z i⟫ =
      contactMass b a r * (s - ⟪force v b e x r a, z⟫) := by
  unfold force
  rw [real_inner_smul_left, mul_sub, mul_inv_cancel_left₀ (ha.mass_pos h hr).ne',
    inner_sum, sum_inner, ← Finset.sum_add_distrib, contactMass, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [widthRate, move, rowTangent_apply, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left]
  have hc : cos (b i + r) * cos (b i) + sin (b i + r) * sin (b i) = cos r := by
    rw [← Real.cos_sub, add_sub_cancel_left]
  linear_combination -sin (b i) * ⟪v i, z⟫ * ha.signed_tight h hr i -
    a i * ⟪v i, z⟫ * hc

theorem eventually_positive_of_deriv {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0)
    (h0 : f 0 = 0) (hc : 0 < c) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f t := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hc), self_mem_nhdsWithin]
    with t ht ht₀
  change 0 < t⁻¹ • (f (0 + t) - f 0) at ht
  rw [zero_add, h0, sub_zero, smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0 < t from ht₀).le)

theorem norm_line_deriv (x y : Vec d) :
    HasDerivAt (fun t : ℝ => ‖x - t • y‖ ^ 2) (-2 * ⟪x, y⟫) 0 := by
  have hh : HasDerivAt (fun t : ℝ => x - t • y) (-y) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_sub x
  simpa [inner_neg_right] using hh.norm_sq

theorem sine_line_deriv (b a : Fin 4 → ℝ) (r s : ℝ) (v : Fin 4 → Vec d) (z : Vec d) :
    HasDerivAt (fun t : ℝ => ∑ i, a i * sin (movingWidth v b z t i + (r + t * s)))
      (∑ i, a i * (cos (b i + r) * (widthRate v b z i + s))) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have hh : HasDerivAt (fun t => movingWidth v b z t i + (r + t * s))
      (widthRate v b z i + s) 0 := by
    simpa [movingWidth] using (((hasDerivAt_id' (0 : ℝ)).mul_const (widthRate v b z i)).const_add
      (b i)).fun_add (((hasDerivAt_id' (0 : ℝ)).mul_const s).const_add r)
  simpa [movingWidth] using hh.sin.const_mul (a i)

end SphericalZones.Four
