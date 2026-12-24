/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TightFrameZones.Proofs.Select
import SphericalZones.Statements
import SphericalZones.Four.Rank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-! # Theorem 3.1: the rank of the selected minimum

The paper perturbs the Gram matrix. Here we use the tangent perturbation of the four-zone
library (`SphericalZones.Four.Rank`), which works for any number of poles. Keep one sign
pattern from each antipodal pair of feasible patterns. At each kept pattern a contact
certificate writes the best center as a signed combination of the poles. If the poles were
independent, the charge bound would rule out a balanced family of these combinations, so some
tangent displacement of the poles strictly shrinks every kept cell at once, while infeasible
patterns stay infeasible. Then `total` drops strictly, against minimality. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

section Descent

open Four Filter Topology NormedSpace

variable {u v : Fin n → Vec D} {β : Fin n → ℝ} {e : Signs n}

open Classical in
/-- One sign pattern from each antipodal pair of feasible patterns: those positive at `i₀`. -/
private def rankRows (u : Fin n → Vec D) (β : Fin n → ℝ) (i₀ : Fin n) : Finset (Signs n) :=
  Finset.univ.filter fun e => Feasible u β e ∧ e i₀ = true

private theorem mem_rankRows {i₀ : Fin n} :
    e ∈ rankRows u β i₀ ↔ Feasible u β e ∧ e i₀ = true := by
  simp [rankRows]

private theorem rankRows_of_feasible {i₀ : Fin n} (hf : Feasible u β e) :
    e ∈ rankRows u β i₀ ∨ reverseSigns e ∈ rankRows u β i₀ := by
  cases h : e i₀
  · exact Or.inr (mem_rankRows.mpr ⟨hf.reverse, by simp [reverseSigns, h]⟩)
  · exact Or.inl (mem_rankRows.mpr ⟨hf, h⟩)

/-- The kept patterns carry half of the radius sum: reversal swaps the two halves and
infeasible patterns have radius zero. -/
private theorem sum_rankRows (hn : 1 ≤ n) (u : Fin n → Vec D) (β : Fin n → ℝ) (i₀ : Fin n) :
    ∑ s : ↥(rankRows u β i₀), radius u β s.1 = (∑ e, radius u β e) / 2 := by
  classical
  let T := (Finset.univ : Finset (Signs n)).filter fun e => e i₀ = true
  let F := (Finset.univ : Finset (Signs n)).filter fun e => ¬ e i₀ = true
  have rev : ∑ e ∈ T, radius u β e = ∑ e ∈ F, radius u β e := by
    apply Finset.sum_bij' (fun e _ => reverseSigns e) (fun e _ => reverseSigns e)
    · intro e he
      simp [T, F, reverseSigns] at he ⊢
      exact he
    · intro e he
      simp [T, F, reverseSigns] at he ⊢
      exact he
    · exact fun e _ => reverseSigns_reverseSigns e
    · exact fun e _ => reverseSigns_reverseSigns e
    · exact fun e _ => (radius_neg_sign u β e).symm
  have hT : ∑ e ∈ rankRows u β i₀, radius u β e = ∑ e ∈ T, radius u β e := by
    apply Finset.sum_subset (fun e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_rankRows.mp he).2⟩)
    intro e he hne
    exact zero_of_infeasible hn fun hf =>
      hne (mem_rankRows.mpr ⟨hf, (Finset.mem_filter.mp he).2⟩)
  have hsum : ∑ e ∈ T, radius u β e + ∑ e ∈ F, radius u β e = ∑ e, radius u β e :=
    Finset.sum_filter_add_sum_filter_not _ (fun e : Signs n => e i₀ = true) (radius u β)
  rw [Finset.sum_coe_sort, hT]
  linarith

/-- New poles `v` that keep infeasible patterns infeasible and block every kept pattern at its
old radius have strictly smaller `total`, given one live pattern. -/
private theorem rank_decrease_impossible (hn : 1 ≤ n) {i₀ : Fin n}
    (hlive : ∃ e, 0 < radius u β e) (hleast : total u β ≤ total v β)
    (hv : ∀ i, ‖v i‖ = 1) (hdead : ∀ e, ¬ Feasible u β e → ¬ Feasible v β e)
    (hdrop : ∀ e ∈ rankRows u β i₀, ∀ x, ¬ Fits v β e x (radius u β e)) : False := by
  -- every live radius of `v` is below the old radius
  have hlt (e : Signs n) (hp : 0 < radius v β e) : radius v β e < radius u β e := by
    have he : Feasible u β e := by
      by_contra hf
      exact hdead e hf (feasible_of_pos hn hp)
    obtain ⟨x, hx⟩ := best_of_live hn hv hp
    by_contra! hge
    have hf := hx.fit.mono hge
    rcases rankRows_of_feasible (i₀ := i₀) he with h₁ | h₂
    · exact hdrop _ h₁ _ hf
    · exact hdrop _ h₂ _ (by rw [radius_neg_sign]; exact hf.reverse)
  -- so the radius sum drops strictly, the live pattern giving the strict term
  have hsum : ∑ e, radius v β e < ∑ e, radius u β e := by
    apply Finset.sum_lt_sum
    · intro e _
      rcases (radius_nonneg v β e).eq_or_lt with he | he
      · exact he.symm.trans_le (radius_nonneg _ _ _)
      · exact (hlt e he).le
    · obtain ⟨e, he⟩ := hlive
      refine ⟨e, Finset.mem_univ _, ?_⟩
      rcases (radius_nonneg v β e).eq_or_lt with hf | hf
      · exact hf.symm.trans_lt he
      · exact hlt e hf
  unfold total at hleast
  linarith

/-- Poles minimizing `total` at fixed positive widths, with a live pattern and `total < L`,
are linearly dependent: otherwise one tangent displacement shrinks every kept cell. -/
private theorem dependent_of_least (hn : 1 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hsmall : total u β < L) (hlive : ∃ e, 0 < radius u β e)
    (hleast : ∀ w : Fin n → Vec D, (∀ i, ‖w i‖ = 1) → total u β ≤ total w β) :
    ¬ LinearIndependent ℝ u := by
  classical
  intro hi
  let i₀ : Fin n := ⟨0, hn⟩
  let I := ↥(rankRows u β i₀)
  have hne : (rankRows u β i₀).Nonempty := by
    obtain ⟨e, he⟩ := hlive
    rcases rankRows_of_feasible (i₀ := i₀) (feasible_of_pos hn he) with h | h <;>
      exact ⟨_, h⟩
  let _ : Nonempty I := hne.to_subtype
  -- a contact certificate at the radius of each kept pattern
  let r : I → ℝ := fun s => radius u β s.1
  have hr (s : I) : 0 ≤ r s := radius_nonneg _ _ _
  have hc (s : I) : ∃ x a, Contact u β s.1 x (r s) a :=
    contact_at_radius hn hu hb (mem_rankRows.mp s.2).1
  choose x a ha using hc
  let c : I → Fin n → ℝ := fun s => coeff s.1 (a s)
  have hrad (s : I) : ∑ i, c s i • u i = x s := (ha s).signed_sum
  have hx (s : I) : ‖x s‖ = 1 := (ha s).fit.1
  have he (s : I) : ∑ i, |c s i| * sin (r s + β i) = 1 := by
    unfold c
    simp_rw [abs_coeff s.1 (ha s).nonneg, add_comm (r s)]
    exact (ha s).sum
  have hrow : ∑ s : I, r s + ∑ i, β i < L := by
    rw [show ∑ s : I, r s = (∑ e, radius u β e) / 2 from sum_rankRows hn u β i₀]
    unfold total at hsmall
    linarith
  -- independence and the charge bound give a common descent direction
  obtain ⟨z, hz, hdir⟩ := common_tangent hu hi hrad hx r β hr (fun i => (hb i).le) hrow he
  let w (t : ℝ) := fun i => normalize (displaced u z t i)
  have hv (t : ℝ) (i : Fin n) : ‖w t i‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp
      ((zero_lt_one.trans_le (displaced_large hu hz t i)).ne'))
  have hblock : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s : I, ∀ y, ¬ Fits (w t) β s.1 y (r s) := by
    rw [eventually_all]
    exact fun s => (ha s).eventually_blocks hu (fun i => (hb i).le) (hr s) z hz (hdir s)
  have hw : Tendsto (fun t => (w t, β)) (𝓝[>] (0 : ℝ)) (𝓝 (u, β)) :=
    ((displaced_tendsto hu z).mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hdead : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, ¬ Feasible u β e → ¬ Feasible (w t) β e := by
    rw [eventually_all]
    intro e
    by_cases hfe : Feasible u β e
    · exact Eventually.of_forall fun _ h' => (h' hfe).elim
    · filter_upwards [hw.eventually (eventually_infeasible hn hu hfe)] with t ht
      exact fun _ => ht
  obtain ⟨t, ht, hd⟩ := (hblock.and hdead).exists
  exact rank_decrease_impossible hn hlive (hleast (w t) (hv t)) (hv t) hd
    fun e he' => ht ⟨e, he'⟩

end Descent

open Classical in
theorem theorem_3_1_rank_proved (h : ∃ n, Fails n) (u : Fin (Nat.find h) → Vec (Nat.find h))
    (β : Fin (Nat.find h) → ℝ) (hsel : IsSelected u β) :
    poleRank u < Nat.find h := by
  obtain ⟨hlt, hpos, h5, h6, -, -⟩ := theorem_3_1_proved h u β hsel
  obtain ⟨⟨hu, hb, hleast⟩, -⟩ := hsel
  have hn : 1 ≤ Nat.find h := by omega
  -- a live pattern: the components are counted by the live patterns, at least six of them
  have hlive : ∃ e, 0 < radius u β e := by
    have hc := (sign_bridge u β (by omega) hn hu (fun i => (hpos i).le) fun i => (hb i).2).2.1
    have hcard : 0 < (liveSigns u β).card := by
      change 0 < liveCount u β
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
    exact ⟨e, Four.mem_liveSigns.mp he⟩
  have hdep := dependent_of_least hn hu hpos hlt hlive fun w hw => hleast w β hw hb
  -- `n` poles span at most `n` dimensions, with equality only if they are independent
  have hle : poleRank u ≤ Nat.find h := by
    have hr := finrank_range_le_card (R := ℝ) u
    rw [Fintype.card_fin] at hr
    exact hr
  refine lt_of_le_of_ne hle fun heq => hdep ?_
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact heq.symm

open Classical in
theorem five_zones_selected_proved (h : ∃ n, Fails n) (h5 : Nat.find h = 5)
    (u : Fin (Nat.find h) → Vec (Nat.find h)) (β : Fin (Nat.find h) → ℝ)
    (hsel : IsSelected u β) :
    (∃ m ∈ ({3, 4} : Finset ℕ), (components u β).ncard = 2 * m) ∧
      poleRank u ∈ ({3, 4} : Finset ℕ) ∧ 5 - poleRank u ∈ ({1, 2} : Finset ℕ) := by
  obtain ⟨-, hpos, -, h6, h2n, h3⟩ := theorem_3_1_proved h u β hsel
  have hrank := theorem_3_1_rank_proved h u β hsel
  have hn : 1 ≤ Nat.find h := by omega
  -- the number of components is even: it counts live patterns, which come in pairs
  obtain ⟨k, hk⟩ := Four.liveCount_twice hn u β
  have hc := (sign_bridge u β (by omega) hn hsel.1.1 (fun i => (hpos i).le)
    fun i => (hsel.1.2.1 i).2).2.1
  have hd : poleRank u = 3 ∨ poleRank u = 4 := by omega
  refine ⟨⟨k, ?_, by omega⟩, ?_, ?_⟩
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> simp
  · rcases hd with hd | hd <;> simp [hd]
  · rcases hd with hd | hd <;> simp [hd]

end TightFrameZones
