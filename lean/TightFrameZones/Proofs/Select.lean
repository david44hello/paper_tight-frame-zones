/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import SphericalZones.Statements
import SphericalZones.Compression
import SphericalZones.Four.Selection
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Theorem 3.1: the selected minimum -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- Without a failure at `m` zones, the inequality holds for all half-widths in `[0, L]`:
a violation, widened by a small `t > 0`, would be a violation with positive half-widths. -/
private theorem le_total_of_not_fails {m : ℕ} (hmin : ¬ Fails m) (hm : 1 ≤ m) (hD : 2 ≤ D)
    (v : Fin m → Vec D) (hv : ∀ i, ‖v i‖ = 1) (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) :
    L ≤ total v b := by
  by_contra! hlt
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- the widening step `t`, with `m t = (L - total) / 2`
  obtain ⟨t, ht0, hmt⟩ : ∃ t : ℝ, 0 < t ∧ (m : ℝ) * t = (L - total v b) / 2 :=
    ⟨(L - total v b) / (2 * m), div_pos (by linarith) (by positivity), by field_simp⟩
  have htle : t ≤ (L - total v b) / 2 := hmt ▸ le_mul_of_one_le_left ht0.le hm1
  have hwpos : ∀ i, 0 < Four.widen b t i := fun i => by
    simp only [Four.widen]
    linarith [hb i]
  have hwL : ∀ i, Four.widen b t i ≤ L := fun i => by
    simp only [Four.widen]
    linarith [Four.width_le_total v hb i]
  have htot := Four.total_widen_le hm v b ht0.le
  refine hmin ⟨hm, D, v, Four.widen b t, hD, hv, fun i => ⟨hwpos i, hwL i⟩, fun hc => ?_⟩
  have := (sign_bridge v _ hD hm hv (fun i => (hwpos i).le) hwL).2.2.mp hc
  linarith

/-- Below the first failure, a family of `n ≥ 2` zones with `total < L` and half-widths
`≥ 0` has only positive half-widths: deleting a zero-width zone does not increase `total`. -/
private theorem pos_of_total_lt (hmin : ∀ m < n, ¬ Fails m) (hn : 2 ≤ n) (hD : 2 ≤ D)
    (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hlt : total u β < L) (k : Fin n) : 0 < β k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra! hk
  have hdel := Four.delete_zero (by omega) (hu k) hb (le_antisymm hk (hb k))
  have hle := le_total_of_not_fails (hmin m (by omega)) (by omega) hD (u ∘ k.succAbove)
    (fun i => hu _) (β ∘ k.succAbove) (fun i => hb _)
  linarith

/-- The admissible set of Theorem 3.1: unit poles in `ℝ^n`, half-widths in `[0, L]`. -/
private theorem isCompact_admissible (n : ℕ) :
    IsCompact {p : (Fin n → Vec n) × (Fin n → ℝ) |
      (∀ i, ‖p.1 i‖ = 1) ∧ ∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ L} := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin n => Metric.sphere (0 : Vec n) 1) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  have h2 : IsCompact (Set.pi univ fun _ : Fin n => Icc (0 : ℝ) L) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  convert h1.prod h2 using 1
  ext p
  simp [Set.mem_pi, Pi.le_def, forall_and]

/-- A minimizer exists: `total` is continuous on the compact admissible set. -/
private theorem exists_minimizer (hn : 1 ≤ n) :
    ∃ (u : Fin n → Vec n) (β : Fin n → ℝ), IsMinimizer u β := by
  let K := {p : (Fin n → Vec n) × (Fin n → ℝ) |
    (∀ i, ‖p.1 i‖ = 1) ∧ ∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ L}
  have hne : K.Nonempty := by
    refine ⟨(fun _ => EuclideanSpace.single ⟨0, hn⟩ 1, fun _ => 0), fun _ => by simp,
      fun _ => ⟨le_rfl, ?_⟩⟩
    unfold L
    positivity
  have hcont : ContinuousOn (fun p : (Fin n → Vec n) × (Fin n → ℝ) => total p.1 p.2) K :=
    fun p hp => (Four.continuousAt_total hn hp.1 p.2).continuousWithinAt
  obtain ⟨p, hp, hmin⟩ := (isCompact_admissible n).exists_isMinOn hne hcont
  exact ⟨p.1, p.2, hp.1, hp.2,
    fun u' β' hu' hb' => isMinOn_iff.mp hmin (u', β') ⟨hu', hb'⟩⟩

/-- A selected minimizer exists: a minimizer with the least number of components. -/
private theorem exists_selected (hn : 1 ≤ n) :
    ∃ (u : Fin n → Vec n) (β : Fin n → ℝ), IsSelected u β := by
  classical
  have hP : ∃ k, ∃ (u : Fin n → Vec n) (β : Fin n → ℝ), IsMinimizer u β ∧
      (components u β).ncard = k := by
    obtain ⟨u, β, h⟩ := exists_minimizer hn
    exact ⟨_, u, β, h, rfl⟩
  obtain ⟨u, β, hmin, hk⟩ := Nat.find_spec hP
  exact ⟨u, β, hmin, fun u' β' h' => hk ▸ Nat.find_min' hP ⟨u', β', h', rfl⟩⟩

/-- Theorem 3.1 at any first failure `n` (no failure with fewer zones). -/
private theorem selected_props (hF : Fails n) (hmin : ∀ m < n, ¬ Fails m)
    (u : Fin n → Vec n) (β : Fin n → ℝ) (hsel : IsSelected u β) :
    total u β < L ∧ (∀ i, 0 < β i) ∧ 5 ≤ n ∧ 6 ≤ (components u β).ncard ∧
      (components u β).ncard < 2 * n ∧ 3 ≤ poleRank u := by
  obtain ⟨⟨hu, hb, hleast⟩, hfew⟩ := hsel
  obtain ⟨hn1, D, v, b, hD, hv, hbv, hbad⟩ := hF
  have hbv0 : ∀ i, 0 ≤ b i := fun i => (hbv i).1.le
  have hbvL : ∀ i, b i ≤ L := fun i => (hbv i).2
  -- at least five zones: up to four zones always satisfy the inequality
  have h5 : 5 ≤ n := by
    by_contra! h4
    exact hbad (up_to_four v b hD hn1 (by omega) hv (fun i => (hbv i).1) hbvL)
  have hn2 : 2 ≤ n := by omega
  -- the violation, realized in `ℝ^n` with the same Gram matrix, has total below `L`
  have hvlt : total v b < L := by
    by_contra! h
    exact hbad ((sign_bridge v b hD hn1 hv hbv0 hbvL).2.2.mpr h)
  obtain ⟨w, hw, -, -, -, hwt⟩ := reduce_dimension (m := n) hn1 le_rfl hv hbv0
  have hwlt : total w b < L := hwt ▸ hvlt
  have hlt : total u β < L := (hleast w b hw fun i => ⟨hbv0 i, hbvL i⟩).trans_lt hwlt
  have hnot : ¬ L ≤ total u β := not_le.mpr hlt
  -- positive half-widths: deleting a zero-width zone would give a smaller failure
  have hpos : ∀ i, 0 < β i := pos_of_total_lt hmin hn2 hn2 u hu β (fun i => (hb i).1) hlt
  have hbL : ∀ i, β i ≤ L := fun i => (hb i).2
  have hc := (sign_bridge u β hn2 hn1 hu (fun i => (hpos i).le) hbL).2.1
  -- at least six components: at most four satisfy the inequality, and the count is even
  have h6 : 6 ≤ (components u β).ncard := by
    by_contra! h
    obtain ⟨k, hk⟩ := Four.liveCount_twice hn1 u β
    have h4 : (components u β).ncard ≤ 4 := by omega
    exact hnot ((sign_bridge u β hn2 hn1 hu (fun i => (hpos i).le) hbL).2.2.mp
      (at_most_two_pairs u β hn2 hn1 hu hpos hbL h4))
  -- fewer than `2n` components: otherwise equal widening lowers the count at no cost
  have h2n : (components u β).ncard < 2 * n := by
    by_contra! h
    obtain ⟨γ, hγ, hγL, hle, hfewer⟩ := Four.fewer_live hn1 hpos hbL (hc ▸ h)
    have hγmin : IsMinimizer u γ := ⟨hu, fun i => ⟨(hγ i).le, hγL i⟩,
      fun u' β' hu' hb' => hle.trans (hleast u' β' hu' hb')⟩
    have hγc := (sign_bridge u γ hn2 hn1 hu (fun i => (hγ i).le) hγL).2.1
    have := hfew u γ hγmin
    omega
  -- pole rank at least three: poles spanning at most a plane satisfy the inequality
  have h3 : 3 ≤ poleRank u := by
    by_contra! h
    exact hnot (low_rank hn2 hn1 hu (fun i => (hb i).1) hbL
      (W := Submodule.span ℝ (range u)) (by unfold poleRank at h; omega)
      (fun i => Submodule.subset_span (mem_range_self i)))
  exact ⟨hlt, hpos, h5, h6, h2n, h3⟩

open Classical in
theorem theorem_3_1_exists_proved (h : ∃ n, Fails n) :
    ∃ (u : Fin (Nat.find h) → Vec (Nat.find h)) (β : Fin (Nat.find h) → ℝ), IsSelected u β :=
  exists_selected (Nat.find_spec h).1

open Classical in
theorem theorem_3_1_proved (h : ∃ n, Fails n) (u : Fin (Nat.find h) → Vec (Nat.find h))
    (β : Fin (Nat.find h) → ℝ) (hsel : IsSelected u β) :
    total u β < L ∧ (∀ i, 0 < β i) ∧ 5 ≤ Nat.find h ∧ 6 ≤ (components u β).ncard ∧
      (components u β).ncard < 2 * Nat.find h ∧ 3 ≤ poleRank u :=
  selected_props (Nat.find_spec h) (fun _ hm => Nat.find_min h hm) u β hsel

end TightFrameZones
