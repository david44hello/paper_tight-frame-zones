/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Extreme
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! # Counting zero-clearance pairs by separating their width domains -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open Filter Topology

variable {v : Fin 4 → Vec d} {b : Fin 4 → ℝ}

open Classical in
def ghostPairs (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) : Finset (Signs 4) :=
  Finset.univ.filter fun e => e 0 = true ∧ Ghost v b e

@[simp] theorem mem_ghostPairs {e : Signs 4} :
    e ∈ ghostPairs v b ↔ e 0 = true ∧ Ghost v b e := by
  simp [ghostPairs]

/-- If the line lies outside every ghost's positive domain then, locally,
the live signs stay fixed. -/
theorem Selected.stable_line (h : Selected v b) (z : Fin 4 → ℝ)
    (hg : ∀ e ∈ ghostPairs v b, ∀ t : ℝ, b + t • z ∉ liveDomain v e) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ i, (b + t • z) i ∈ Ioo (0 : ℝ) L) ∧
      ∀ e, 0 < radius v (b + t • z) e ↔ 0 < radius v b e := by
  have hc : Tendsto (fun t : ℝ => b + t • z) (𝓝 0) (𝓝 b) := by
    simpa using (show Continuous (fun t : ℝ => b + t • z) by fun_prop).tendsto 0
  have hwidth : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (b + t • z) i ∈ Ioo (0 : ℝ) L := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hc).eventually
      (Ioo_mem_nhds (h.pos i) (h.ltL i))
  refine hwidth.and ?_
  rw [eventually_all]
  intro e
  by_cases hpos : 0 < radius v b e
  · have hr := (continuous_width_radius (by decide) h.unit e).continuousAt.tendsto.comp hc
    filter_upwards [hr.eventually (lt_mem_nhds hpos)] with t ht
    exact iff_of_true ht hpos
  have hz := le_antisymm (le_of_not_gt hpos) (radius_nonneg v b e)
  by_cases hf : Feasible v b e
  · have he : Ghost v b e := ⟨hf, hz⟩
    filter_upwards [hwidth] with t ht
    refine iff_of_false (fun hp => ?_) hpos
    have ht₀ : ∀ i, 0 < (b + t • z) i := fun i => (ht i).1
    cases he₀ : e 0 with
    | true => exact hg e (mem_ghostPairs.mpr ⟨he₀, he⟩) t ⟨ht₀, hp⟩
    | false =>
      have hr : reverseSigns e ∈ ghostPairs v b :=
        mem_ghostPairs.mpr ⟨by simp [reverseSigns, he₀], he.reverse⟩
      exact hg _ hr t ⟨ht₀, by rwa [radius_neg_sign]⟩
  · have hp : Tendsto (fun t : ℝ => (v, b + t • z)) (𝓝 0) (𝓝 (v, b)) :=
      tendsto_const_nhds.prodMk_nhds hc
    filter_upwards [hp.eventually (eventually_infeasible (by decide) h.unit hf)] with t ht
    exact iff_of_false (fun h' => ht (feasible_of_pos (by decide) h')) hpos

theorem Selected.zero_of_stable (h : Selected v b) (z : Fin 4 → ℝ)
    (hg : ∀ e ∈ ghostPairs v b, ∀ t : ℝ, b + t • z ∉ liveDomain v e) : z = 0 := by
  have hp := h.stable_line z hg
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨t, ⟨ht, ht'⟩, ht₀⟩ := (((hp.and (hn.eventually hp)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).and
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
  have heq := h.rigid ht.1 ht'.1 (fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring) ht.2 ht'.2
  ext i
  have hi := congrFun heq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
  exact (mul_eq_zero.mp (by linarith : t * z i = 0)).resolve_left ht₀

/-- Choose a supporting hyperplane for each ghost pair. The corresponding
linear forms separate all directions because the selected widths are rigid. -/
theorem Selected.four_ghost_pairs (h : Selected v b) : 4 ≤ (ghostPairs v b).card := by
  classical
  let G := ↥(ghostPairs v b)
  have sep (e : G) : ∃ f : StrongDual ℝ (Fin 4 → ℝ), ∀ a ∈ liveDomain v e.1, f a < f b := by
    apply geometric_hahn_banach_open_point (convex_liveDomain (by decide) h.unit e.1)
      (isOpen_liveDomain (by decide) h.unit e.1)
    intro hb
    exact hb.2.ne' (mem_ghostPairs.mp e.2).2.2
  choose f hf using sep
  let F : (Fin 4 → ℝ) →ₗ[ℝ] (G → ℝ) := LinearMap.pi fun e => (f e).toLinearMap
  have inj : Function.Injective F := by
    intro a c he
    apply sub_eq_zero.mp
    apply h.zero_of_stable
    intro e he' t ht
    let g : G := ⟨e, he'⟩
    have hfg : f g a = f g c := congrFun he g
    have hlt := hf g _ ht
    rw [map_add, map_smul, map_sub, hfg, sub_self, smul_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hd := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [G, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] using hd

end SphericalZones.Four
