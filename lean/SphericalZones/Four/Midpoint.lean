/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Optimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Midpoint concavity on a positive cell's domain -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open NormedSpace
variable {x y v : Vec d} {u : Fin n → Vec d} {β γ : Fin n → ℝ} {e : Signs n}

theorem chord_length (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x + y‖ = 2 * cos (angle x y / 2) := by
  have hc : 0 ≤ cos (angle x y / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [angle_nonneg x y, Real.pi_pos]) (by linarith [angle_le_pi x y])
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_add_sq_real, hx, hy, inner_eq_cos_angle_of_norm_eq_one hx hy]
  have h := Real.cos_two_mul (angle x y / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  linarith

theorem angle_midpoint_le (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hv : ‖v‖ = 1)
    (hxv : angle x v < L) (hyv : angle y v < L) :
    ‖normalize (x + y)‖ = 1 ∧
      angle (normalize (x + y)) v ≤ (angle x v + angle y v) / 2 := by
  have htri := angle_le_angle_add_angle x v y
  rw [angle_comm v y] at htri
  unfold L at hxv hyv
  have hp : angle x y < π := by linarith
  have hxy : 0 < ‖x + y‖ := by
    rw [chord_length hx hy]
    exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, angle_nonneg x y], by linarith⟩)
  have hz := norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp hxy)
  have h₀ := angle_nonneg x v
  have h₁ := angle_nonneg y v
  have hab : |(angle x v - angle y v) / 2| ≤ angle x y / 2 := by
    have h := angle_le_angle_add_angle y x v
    rw [angle_comm y x] at h
    exact abs_le.mpr ⟨by linarith, by linarith [angle_le_angle_add_angle x y v]⟩
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : angle x y / 2 ≤ π) hab
  rw [Real.cos_abs] at hcos
  have hav : 0 ≤ cos ((angle x v + angle y v) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  refine ⟨hz, ?_⟩
  apply (Real.strictAntiOn_cos.le_iff_ge
    (show (angle x v + angle y v) / 2 ∈ Icc (0 : ℝ) π from
      ⟨by linarith, by linarith [Real.pi_pos]⟩)
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp
  rw [← inner_eq_cos_angle_of_norm_eq_one hz hv, NormedSpace.normalize, real_inner_smul_left,
    inner_add_left, inner_eq_cos_angle_of_norm_eq_one hx hv,
    inner_eq_cos_angle_of_norm_eq_one hy hv, Real.cos_add_cos, ← div_eq_inv_mul,
    le_div_iff₀ hxy, chord_length hx hy]
  linarith [mul_le_mul_of_nonneg_left hcos hav]

theorem fits_midpoint (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : Fits u β e x r) (hy : Fits u γ e y s) :
    Fits u (fun i => (β i + γ i) / 2) e (normalize (x + y)) ((r + s) / 2) := by
  have h (i : Fin n) := angle_midpoint_le hx.1 hy.1 (oriented_unit hu e i)
    (by linarith [hx.2 i, hβ i]) (by linarith [hy.2 i, hγ i])
  refine ⟨(h ⟨0, hn⟩).1, fun i => ?_⟩
  linarith [(h i).2, hx.2 i, hy.2 i]

theorem radius_midpoint (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i)
    (hp : 0 < radius u β e) (hq : 0 < radius u γ e) :
    (radius u β e + radius u γ e) / 2 ≤ radius u (fun i => (β i + γ i) / 2) e := by
  obtain ⟨x, hx⟩ := best_of_live hn hu hp
  obtain ⟨y, hy⟩ := best_of_live hn hu hq
  exact le_radius_of_fits hn (fits_midpoint hn hu hβ hγ hp.le hq.le hx.fit hy.fit)

/-- A closed subset of an interval which contains both endpoints and every
midpoint has no gap. -/
theorem interval_of_midpoints {s : Set ℝ} (hc : IsClosed s) (h₀ : 0 ∈ s) (h₁ : 1 ∈ s)
    (hmid : ∀ a ∈ s ∩ Icc 0 1, ∀ b ∈ s ∩ Icc 0 1, (a + b) / 2 ∈ s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ s := by
  by_contra he
  obtain ⟨a, ha, hmax⟩ := (isCompact_Icc.inter_left hc : IsCompact (s ∩ Icc 0 t)).exists_isMaxOn
    ⟨0, h₀, le_rfl, ht.1⟩ continuousOn_id
  obtain ⟨b, hb, hmin⟩ := (isCompact_Icc.inter_left hc : IsCompact (s ∩ Icc t 1)).exists_isMinOn
    ⟨1, h₁, ht.2, le_rfl⟩ continuousOn_id
  have hat : a < t := lt_of_le_of_ne ha.2.2 (fun h => he (h ▸ ha.1))
  have htb : t < b := lt_of_le_of_ne hb.2.1 (fun h => he (h.symm ▸ hb.1))
  have hm := hmid a ⟨ha.1, ha.2.1, ha.2.2.trans ht.2⟩ b ⟨hb.1, ht.1.trans hb.2.1, hb.2.2⟩
  rcases le_total ((a + b) / 2) t with h | h
  · have hp : (a + b) / 2 ≤ a :=
      hmax (show (a + b) / 2 ∈ s ∩ Icc 0 t from ⟨hm, by linarith [ha.2.1], h⟩)
    linarith
  · have hp : b ≤ (a + b) / 2 :=
      hmin (show (a + b) / 2 ∈ s ∩ Icc t 1 from ⟨hm, h, by linarith [hb.2.2]⟩)
    linarith

/-- At fixed unit poles the positive-width vectors realizing a given live
cell form an open convex set. -/
def liveDomain (u : Fin n → Vec d) (e : Signs n) : Set (Fin n → ℝ) :=
  {b | (∀ i, 0 < b i) ∧ 0 < radius u b e}

theorem continuous_width_radius (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (e : Signs n) :
    Continuous (fun b => radius u b e) := by
  rw [continuous_iff_continuousAt]
  intro b
  exact (continuousAt_radius hn hu b e).comp (x := b) (f := fun c => (u, c)) (by fun_prop)

theorem isOpen_liveDomain (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (e : Signs n) :
    IsOpen (liveDomain u e) := by
  have h : IsOpen {b : Fin n → ℝ | ∀ i, 0 < b i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact h.inter (isOpen_lt continuous_const (continuous_width_radius hn hu e))

theorem convex_liveDomain (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (e : Signs n) :
    Convex ℝ (liveDomain u e) := by
  intro b hb c hc a t ha ht hat
  let mix (r : ℝ) : Fin n → ℝ := fun i => (1 - r) * b i + r * c i
  have pos (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ i, 0 < mix r i := by
    intro i
    unfold mix
    rcases eq_or_lt_of_le hr.1 with h | h
    · simpa [← h] using hb.1 i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) (hb.1 i).le)
        (mul_pos h (hc.1 i))
  let m := min (radius u b e) (radius u c e)
  have hm : 0 < m := lt_min hb.2 hc.2
  let S := (fun r => radius u (mix r) e) ⁻¹' Ici m
  have hS : IsClosed S := isClosed_Ici.preimage
    ((continuous_width_radius hn hu e).comp (show Continuous mix by unfold mix; fun_prop))
  have h₀ : 0 ∈ S := by
    change m ≤ radius u (mix 0) e
    rw [show mix 0 = b by ext i; simp [mix]]
    exact min_le_left _ _
  have h₁ : 1 ∈ S := by
    change m ≤ radius u (mix 1) e
    rw [show mix 1 = c by ext i; simp [mix]]
    exact min_le_right _ _
  have hmids : ∀ x ∈ S ∩ Icc 0 1, ∀ y ∈ S ∩ Icc 0 1, (x + y) / 2 ∈ S := by
    intro x hx y hy
    have hx' : m ≤ radius u (mix x) e := hx.1
    have hy' : m ≤ radius u (mix y) e := hy.1
    have hm' := radius_midpoint hn hu (pos x hx.2) (pos y hy.2)
      (hm.trans_le hx') (hm.trans_le hy')
    have he : mix ((x + y) / 2) = fun i => (mix x i + mix y i) / 2 := by
      ext i
      unfold mix
      ring
    change m ≤ radius u (mix ((x + y) / 2)) e
    rw [he]
    linarith
  have hit : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have hmt : m ≤ radius u (mix t) e := interval_of_midpoints hS h₀ h₁ hmids hit
  rw [show a • b + t • c = mix t by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mix, show 1 - t = a by linarith]]
  exact ⟨pos t hit, hm.trans_le hmt⟩

end SphericalZones.Four
