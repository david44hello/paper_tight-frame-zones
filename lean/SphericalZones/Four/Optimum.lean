/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Attainment and stability of the signed angular clearance -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {u v : Fin n → Vec d} {β γ : Fin n → ℝ} {e : Signs n}
    {x y : Vec d} {r s : ℝ}

/-- The signed optimum can be negative. The empty-cell contribution remains zero. -/
structure Best (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) (x : Vec d) (r : ℝ) : Prop where
  fit : Fits u β e x r
  upper : ∀ {y t}, Fits u β e y t → t ≤ r

theorem exists_best (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (e : Signs n) :
    ∃ x r, Best u β e x r := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let f (i : Fin n) (x : Vec d) := L - angle x (oriented u e i) - β i
  let clearance (x : Vec d) := Finset.univ.inf' hne (fun i => f i x)
  let S := Metric.sphere (0 : Vec d) 1
  have mem (x : Vec d) : x ∈ S ↔ ‖x‖ = 1 := by simp [S]
  have cont : ContinuousOn clearance S := by
    apply ContinuousOn.finset_inf'_apply (f := f)
    intro i _ x hx
    have hx₀ : x ≠ 0 := norm_ne_zero_iff.mp (by simp [(mem x).mp hx])
    have hv₀ : oriented u e i ≠ 0 := norm_ne_zero_iff.mp (by simp [oriented_unit hu])
    have ha : ContinuousAt (fun y => angle y (oriented u e i)) x :=
      (continuousAt_angle (x := (x, oriented u e i)) hx₀ hv₀).comp
        (f := fun y => (y, oriented u e i)) (by fun_prop)
    exact ((continuousAt_const.sub ha).sub continuousAt_const).continuousWithinAt
  have hS : S.Nonempty := ⟨u i₀, (mem _).mpr (hu _)⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMaxOn hS cont
  refine ⟨x, clearance x, ⟨(mem x).mp hx, fun i => ?_⟩, ?_⟩
  · have h : clearance x ≤ f i x := Finset.inf'_le _ (Finset.mem_univ i)
    unfold f at h
    linarith
  · intro y t hy
    apply le_trans _ (hmax ((mem y).mpr hy.1))
    apply Finset.le_inf'
    intro i _
    unfold f
    linarith [hy.2 i]

theorem Best.radius_eq (h : Best u β e x r) (hn : 1 ≤ n) :
    radius u β e = max 0 r := by
  apply le_antisymm
  · exact radius_le_of_forall (le_max_left _ _) fun _ _ _ hf =>
      le_max_of_le_right (h.upper hf)
  · exact max_le (radius_nonneg _ _ _) (le_radius_of_fits hn h.fit)

theorem best_of_live (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (h : 0 < radius u β e) : ∃ x, Best u β e x (radius u β e) := by
  obtain ⟨x, r, hx⟩ := exists_best hn hu β e
  have hr := hx.radius_eq hn
  rw [hr] at h ⊢
  have hr0 : 0 < r := by simpa using h
  rw [max_eq_right hr0.le]
  exact ⟨x, hx⟩

theorem best_zero_of_fit (hn : 1 ≤ n) (h : Fits u β e x 0)
    (hz : radius u β e = 0) : Best u β e x 0 :=
  ⟨h, fun hf => (le_radius_of_fits hn hf).trans_eq hz⟩

theorem fits_perturb (h : Fits u β e x r) {δ : ℝ}
    (hδ : ∀ i, angle (u i) (v i) + |β i - γ i| ≤ δ) :
    Fits v γ e x (r - δ) := by
  refine ⟨h.1, fun i => ?_⟩
  have he : angle (oriented u e i) (oriented v e i) = angle (u i) (v i) := by
    unfold oriented
    split <;> simp [angle_neg_neg]
  have ht := angle_le_angle_add_angle x (oriented u e i) (oriented v e i)
  rw [he] at ht
  linarith [h.2 i, hδ i, neg_le_abs (β i - γ i)]

theorem Best.perturb (h : Best u β e x r) (h' : Best v γ e y s) {δ : ℝ}
    (hδ : ∀ i, angle (u i) (v i) + |β i - γ i| ≤ δ) :
    |r - s| ≤ δ := by
  have h₁ := h'.upper (fits_perturb h.fit hδ)
  have h₂ := h.upper (fits_perturb (δ := δ) h'.fit (by
    intro i
    rw [angle_comm, abs_sub_comm]
    exact hδ i))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem radius_perturb (hn : 1 ≤ n) (e : Signs n) {δ : ℝ}
    (hδ : ∀ i, angle (u i) (v i) + |β i - γ i| ≤ δ) :
    |radius u β e - radius v γ e| ≤ δ := by
  let i : Fin n := ⟨0, hn⟩
  have h0 : 0 ≤ δ := (add_nonneg (angle_nonneg _ _) (abs_nonneg _)).trans (hδ i)
  have one {u v : Fin n → Vec d} {β γ : Fin n → ℝ}
      (hd : ∀ i, angle (u i) (v i) + |β i - γ i| ≤ δ) :
      radius u β e ≤ radius v γ e + δ := by
    apply radius_le_of_forall (add_nonneg (radius_nonneg _ _ _) h0)
    intro x r _ hf
    exact sub_le_iff_le_add.mp (le_radius_of_fits hn (fits_perturb hf hd))
  have hrev : ∀ i, angle (v i) (u i) + |γ i - β i| ≤ δ := by
    intro j
    rw [angle_comm, abs_sub_comm]
    exact hδ j
  rw [abs_le]
  constructor <;> linarith [one hδ, one hrev]

open Filter Topology

theorem continuousAt_radius (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (e : Signs n) : ContinuousAt (fun p => radius p.1 p.2 e) (u, β) := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have small : ∀ᶠ p : (Fin n → Vec d) × (Fin n → ℝ) in 𝓝 (u, β),
      ∀ i, angle (u i) (p.1 i) + |β i - p.2 i| < ε / 2 := by
    rw [eventually_all]
    intro i
    have h0 : u i ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
    have ha : ContinuousAt (fun p : (Fin n → Vec d) × (Fin n → ℝ) =>
        angle (u i) (p.1 i)) (u, β) :=
      (continuousAt_angle (x := (u i, u i)) h0 h0).comp
        (x := (u, β)) (f := fun p : (Fin n → Vec d) × (Fin n → ℝ) => (u i, p.1 i))
        (by fun_prop)
    have hb : ContinuousAt (fun p : (Fin n → Vec d) × (Fin n → ℝ) =>
        |β i - p.2 i|) (u, β) := by fun_prop
    exact (ha.add hb).eventually (gt_mem_nhds (by simp [angle_self h0, hε]))
  filter_upwards [small] with p hp
  rw [Real.dist_eq, abs_sub_comm]
  exact (radius_perturb hn e (fun i => (hp i).le)).trans_lt (by linarith)

theorem continuousAt_total (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) :
    ContinuousAt (fun p => total p.1 p.2) (u, β) := by
  unfold total
  apply ContinuousAt.add
  · fun_prop
  · apply ContinuousAt.div_const
    exact tendsto_finsetSum _ (fun e _ => (continuousAt_radius hn hu β e).tendsto)

end SphericalZones.Four
