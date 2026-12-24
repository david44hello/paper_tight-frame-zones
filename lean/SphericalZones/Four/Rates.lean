/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.FirstOrder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Upper directional rates for live, ghost, and infeasible signs -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open Filter Topology NormedSpace
variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {e : Signs 4}
    {x y : Vec d} {r R : ℝ}

/-- An upper derivative bound along every first-order boost. -/
def UpperRate (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (e : Signs 4) (V : Vec d) : Prop :=
  ∀ z : Vec d, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
    radius (movingPole v b z t) (movingWidth v b z t) e ≤
      radius v b e + t * (⟪V, z⟫ + ε)

theorem Contact.raw_sum (ha : Contact v b e x r a) (z : Vec d) (t : ℝ) :
    ∑ i, coeff e a i • displaced v (move v b z) t i =
      x - t • ∑ i, coeff e a i • move v b z i := by
  simp only [displaced, smul_sub, Finset.sum_sub_distrib, ha.signed_sum, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem Contact.trial_le (ha : Contact v b e x r a) (h : Selected v b) (z : Vec d) (t : ℝ)
    (hb : ∀ i, 0 ≤ movingWidth v b z t i) (hR : 0 ≤ R)
    (hf : Fits (movingPole v b z t) (movingWidth v b z t) e y R) :
    (∑ i, a i * sin (movingWidth v b z t i + R)) ^ 2 ≤
      ‖x - t • ∑ i, coeff e a i • move v b z i‖ ^ 2 := by
  have hs (i : Fin 4) : 0 ≤ sin (movingWidth v b z t i + R) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg (hb i) hR)
    have hh := hf.2 i
    unfold L at hh
    linarith [Real.pi_pos, angle_nonneg y (oriented (movingPole v b z t) e i)]
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (ha.nonneg i) (hs i)) _ 2
  rw [← ha.raw_sum]
  have hle := real_inner_le_norm (∑ i, coeff e a i • displaced v (move v b z) t i) y
  rw [hf.1, mul_one] at hle
  apply le_trans _ hle
  rw [sum_inner]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_smul, real_inner_smul_left]
  apply mul_le_mul_of_nonneg_left _ (ha.nonneg i)
  have hinner := fit_inner (h.moving_unit z t) hb hR hf i
  have he : oriented (displaced v (move v b z) t) e i =
      ‖displaced v (move v b z) t i‖ • oriented (movingPole v b z t) e i := by
    unfold oriented movingPole
    split <;> simp [norm_smul_normalize]
  rw [he, real_inner_smul_left]
  exact hinner.trans (le_mul_of_one_le_left ((hs i).trans hinner) (h.moving_large z t i))

theorem Contact.strict_gap (ha : Contact v b e x r a) (h : Selected v b)
    (hr : 0 ≤ r) (z : Vec d) (s : ℝ) (hs : ⟪force v b e x r a, z⟫ < s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < (∑ i, a i * sin (movingWidth v b z t i + (r + t * s))) ^ 2 -
        ‖x - t • ∑ i, coeff e a i • move v b z i‖ ^ 2 := by
  have hf := (sine_line_deriv b a r s v z).fun_pow 2
  have hg := norm_line_deriv x (∑ i, coeff e a i • move v b z i)
  apply eventually_positive_of_deriv (HasDerivAt.fun_sub hf hg)
  · simp [movingWidth, ha.sum, ha.fit.1]
  · simp only [movingWidth, zero_mul, add_zero, ha.sum, one_pow, mul_one, Nat.cast_ofNat]
    have hp := mul_pos (ha.mass_pos h hr) (sub_pos.mpr hs)
    linarith only [hp, ha.rate_identity h hr z s]

theorem Contact.upper_rate (ha : Contact v b e x (radius v b e) a) (h : Selected v b)
    (hzero : radius v b e = 0 → force v b e x (radius v b e) a = 0) :
    UpperRate v b e (force v b e x (radius v b e) a) := by
  intro z ε hε
  let s := ⟪force v b e x (radius v b e) a, z⟫ + ε
  have hR : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ radius v b e + t * s := by
    rcases (radius_nonneg v b e).eq_or_lt with hr | hr
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hs : s = ε := by simp [s, hzero hr.symm]
      rw [hs, ← hr, zero_add]
      exact mul_nonneg (show 0 < t from ht).le hε.le
    · have ht : Tendsto (fun t => radius v b e + t * s) (𝓝[>] 0) (𝓝 (radius v b e)) := by
        have hc : Continuous (fun t : ℝ => radius v b e + t * s) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (ht.eventually (lt_mem_nhds hr)).mono fun _ h' => le_of_lt h'
  have hh := ha.strict_gap h (radius_nonneg _ _ _) z s (lt_add_of_pos_right _ hε)
  filter_upwards [hR, hh, h.moving_admissible z] with t ht hg hw
  apply radius_le_of_forall ht
  intro y R _ hf
  by_contra! hlt
  exact (sub_pos.mp hg).not_ge
    (ha.trial_le h z t (fun i => (hw i).1.le) ht (hf.mono hlt.le))

theorem rate_infeasible (h : Selected v b) (he : ¬ Feasible v b e) : UpperRate v b e 0 := by
  intro z ε hε
  have hw : Tendsto (movingWidth v b z) (𝓝 0) (𝓝 b) := by
    simpa only [show movingWidth v b z 0 = b by ext i; simp [movingWidth]] using
      (show Continuous (movingWidth v b z) by
        unfold movingWidth; fun_prop).tendsto 0
  have hp := displaced_tendsto h.unit (move v b z)
  have ht : Tendsto (fun t => (movingPole v b z t, movingWidth v b z t)) (𝓝[>] 0) (𝓝 (v, b)) :=
    (hp.prodMk_nhds hw).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (eventually_infeasible (by decide) h.unit he), self_mem_nhdsWithin]
    with t hf ht₀
  rw [zero_of_infeasible (by decide) hf, zero_of_infeasible (by decide) he, inner_zero_left,
    zero_add, zero_add]
  exact mul_nonneg (show 0 < t from ht₀).le hε.le

end SphericalZones.Four
