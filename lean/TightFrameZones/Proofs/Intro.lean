/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import SphericalZones.Statements
import SphericalZones.Enclosure
import SphericalZones.ZeroWidth
import Mathlib.Algebra.Module.Submodule.Union

/-! # Introduction and low-rank claims -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter
open scoped RealInnerProductSpace BigOperators Topology

variable {D n : ℕ}

theorem one_zone_equality_proved (hD : 2 ≤ D) (u : Fin 1 → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin 1 → ℝ) (hb : 0 ≤ β 0) (hL : β 0 ≤ L) :
    PhiEq u β L := by
  have hb' : ∀ i, 0 ≤ β i := fun i => by rw [Subsingleton.elim i 0]; exact hb
  have hL' : ∀ i, β i ≤ L := fun i => by rw [Subsingleton.elim i 0]; exact hL
  -- one zone: `total = L` exactly
  exact phiEq_of_total_eq hD le_rfl hu hb' hL' (one_total u β hu hL')

theorem covering_case_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (hcov : uncovered u β = ∅) :
    componentBound u β := by
  -- nothing is uncovered, so there are no components
  have he : components u β = ∅ := by simp [components, hcov]
  refine ⟨he ▸ Set.finite_empty, fun C hC => ?_⟩
  rw [Finset.coe_eq_empty.mp (hC.trans he), Finset.sum_empty, add_zero]
  exact covering_width hD hn hu hb hL hcov

theorem one_pair_case_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (hm : (components u β).ncard ≤ 2) (hB : ∑ i, β i < L) :
    (∃ x : Vec D, ‖x‖ = 1 ∧ ∀ i, zone u β i ⊆ {y | ‖y‖ = 1 ∧ |⟪x, y⟫| ≤ sin (∑ j, β j)}) ∧
      componentBound u β := by
  refine ⟨?_, at_most_two_pairs u β hD hn hu hb hL (hm.trans (by norm_num))⟩
  -- the enclosing zone of half-width `∑ β`
  obtain ⟨x, hx, hxy⟩ := one_pair_enclosure hD hn hu hb hL hB hm
  exact ⟨x, hx, fun i y hy => ⟨hy.1, hxy y hy.1 i hy.2⟩⟩

/-- Some vector lies off every wall `⟪u i, ·⟫ = 0`. -/
private theorem exists_off_walls (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ v : Vec D, ∀ i, ⟪u i, v⟫ ≠ 0 := by
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => innerₛₗ ℝ (u i))
    fun i => ⟨u i, by simp [innerₛₗ_apply_apply, hu i]⟩
  exact ⟨v, fun i => by simpa [innerₛₗ_apply_apply] using hv i⟩

/-- If `0 < c`, or `c = 0 < d`, then `0 < c + t d` for every small `t > 0`. -/
private theorem eventually_pos_of_lex {w x v : Vec D}
    (h : 0 < ⟪w, x⟫ ∨ (⟪w, x⟫ = 0 ∧ 0 < ⟪w, v⟫)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪w, x + t • v⟫ := by
  simp only [inner_add_right, real_inner_smul_right]
  rcases h with hc | ⟨hc, hd⟩
  · have hlim : Tendsto (fun t : ℝ => ⟪w, x⟫ + t * ⟪w, v⟫) (𝓝 0) (𝓝 ⟪w, x⟫) :=
      (by fun_prop : Continuous fun t : ℝ => ⟪w, x⟫ + t * ⟪w, v⟫).tendsto' 0 _ (by simp)
    exact (hlim.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hc, zero_add]
    exact mul_pos ht hd

/-- A sign pattern whose open chamber contains `x + t v` for every small `t > 0`. -/
private theorem eventually_chamber (u : Fin n → Vec D) (x v : Vec D) (hv : ∀ i, ⟪u i, v⟫ ≠ 0) :
    ∃ e : Signs n, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < ⟪oriented u e i, x + t • v⟫ := by
  classical
  -- orient by the sign of `⟪u i, x⟫`, and by the sign of `⟪u i, v⟫` on the walls through `x`
  refine ⟨fun i => decide (0 < ⟪u i, x⟫ ∨ (⟪u i, x⟫ = 0 ∧ 0 < ⟪u i, v⟫)), ?_⟩
  refine eventually_all.mpr fun i => eventually_pos_of_lex ?_
  rcases lt_trichotomy ⟪u i, x⟫ 0 with h | h | h
  · left
    simp [oriented, h.not_gt, h.ne, inner_neg_left, h]
  · rcases (hv i).lt_or_gt with hd | hd
    · right
      simp [oriented, h, hd.not_gt, inner_neg_left, hd]
    · right
      simp [oriented, h, hd]
  · left
    simp [oriented, h]

/-- Normalizing `x + t v` gives points of the zero-width cell `e` that tend to `x`. -/
private theorem mem_closure_cell (hn : 1 ≤ n) (u : Fin n → Vec D) {x v : Vec D} (hx : ‖x‖ = 1)
    {e : Signs n} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < ⟪oriented u e i, x + t • v⟫) :
    x ∈ closure (cell u (fun _ => 0) e) := by
  have hf : ContinuousAt (fun t : ℝ => ‖x + t • v‖⁻¹ • (x + t • v)) 0 :=
    (ContinuousAt.fun_inv₀ (f := fun t : ℝ => ‖x + t • v‖) (by fun_prop)
      (by simp [hx])).fun_smul (by fun_prop)
  have hlim : Tendsto (fun t : ℝ => ‖x + t • v‖⁻¹ • (x + t • v)) (𝓝[>] 0) (𝓝 x) := by
    have h0 := hf.tendsto
    simp only [zero_smul, add_zero, hx, inv_one, one_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [h] with t ht
  -- `x + t v ≠ 0`, since it has a positive product with a pole
  have hpos : 0 < ‖x + t • v‖ :=
    norm_pos_iff.mpr fun h0 => (ht ⟨0, hn⟩).ne' (by rw [h0, inner_zero_right])
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'], fun i => ?_⟩
  change sin 0 < ⟪oriented u e i, ‖x + t • v‖⁻¹ • (x + t • v)⟫
  rw [sin_zero, real_inner_smul_right]
  exact mul_pos (inv_pos.mpr hpos) (ht i)

theorem zero_width_case_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) :
    (∀ x : Vec D, ‖x‖ = 1 → ∃ C ∈ components u (fun _ => 0), x ∈ closure C) ∧
      componentBound u (fun _ => 0) := by
  have hL0 : (0 : ℝ) ≤ L := by unfold L; positivity
  refine ⟨fun x hx => ?_, componentBound_of_le_total hD hn hu (fun _ => le_rfl) (fun _ => hL0)
    (zero_lower_bound hn hu)⟩
  -- perturb `x` off every wall; the chamber it enters has `x` in its closure
  obtain ⟨v, hv⟩ := exists_off_walls u hu
  obtain ⟨e, he⟩ := eventually_chamber u x v hv
  have hcl := mem_closure_cell hn u hx he
  have hne : (cell u (fun _ => 0) e).Nonempty := closure_nonempty_iff.mp ⟨x, hcl⟩
  exact ⟨_, (cell_bijective (β := fun _ => 0) hn (fun _ => le_rfl) fun _ => hL0).mapsTo hne, hcl⟩

theorem rank_one_nested_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (h1 : poleRank u = 1) :
    ∀ i j, zone u β i ⊆ zone u β j ∨ zone u β j ⊆ zone u β i := by
  intro i j
  -- rank one: `u j = c • u i` with `|c| = 1`
  have habs : ∀ x, |⟪u j, x⟫| = |⟪u i, x⟫| := by
    let W := Submodule.span ℝ (Set.range u)
    have hi : u i ∈ W := Submodule.subset_span (Set.mem_range_self i)
    have hj : u j ∈ W := Submodule.subset_span (Set.mem_range_self j)
    have hui : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu i]; exact one_ne_zero)
    have hne : (⟨u i, hi⟩ : W) ≠ 0 := fun h0 => hui (congrArg Subtype.val h0)
    have hW : Module.finrank ℝ W = 1 := h1
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hW ⟨u j, hj⟩
    have hc' : c • u i = u j := congrArg Subtype.val hc
    have hc1 : |c| = 1 := by
      have := congrArg norm hc'
      rwa [norm_smul, hu i, hu j, mul_one, Real.norm_eq_abs] at this
    intro x
    rw [← hc', real_inner_smul_left, abs_mul, hc1, one_mul]
  -- `sin` is monotone on `[0, L]`, so the narrower zone lies in the wider one
  have hmono : ∀ a b : Fin n, β a ≤ β b → sin (β a) ≤ sin (β b) := fun a b h =>
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hb a, pi_pos]) (hL b) h
  rcases le_total (β i) (β j) with h | h
  · exact Or.inl fun x hx => ⟨hx.1, by rw [habs x]; exact hx.2.trans (hmono i j h)⟩
  · exact Or.inr fun x hx => ⟨hx.1, by rw [← habs x]; exact hx.2.trans (hmono j i h)⟩

theorem low_rank_case_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (h2 : poleRank u ≤ 2) :
    componentBound u β := by
  -- the poles lie in their span, of dimension at most two
  have hW : ∀ i, u i ∈ Submodule.span ℝ (Set.range u) :=
    fun i => Submodule.subset_span (Set.mem_range_self i)
  exact componentBound_of_le_total hD hn hu hb hL
    (low_rank (W := Submodule.span ℝ (Set.range u)) hD hn hu hb hL h2 hW)

end TightFrameZones
