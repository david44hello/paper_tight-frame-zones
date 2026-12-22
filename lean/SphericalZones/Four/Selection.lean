/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Widen
public import SphericalZones.Four.Optimum
public import SphericalZones.Four.Cut
import Mathlib.Tactic.Linarith

/-! # Compact selection of a four-wall minimum

Among minima, maximize the sum of squared half-widths at fixed poles. This
breaks ties under widening and excludes every two-sided flat segment.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {u : Fin n → Vec d} {β : Fin n → ℝ}

theorem width_le_total (u : Fin n → Vec d) (hb : ∀ i, 0 ≤ β i) (i : Fin n) :
    β i ≤ total u β :=
  (Finset.single_le_sum (f := β) (fun j _ => hb j) (Finset.mem_univ i)).trans
    (width_sum_le_total u β)

theorem total_widen_le (hn : 1 ≤ n) (u : Fin n → Vec d) (β : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : total u (widen β t) ≤ total u β + n * t := by
  have h : ∑ e : Signs n, radius u (widen β t) e ≤ ∑ e : Signs n, radius u β e := by
    apply Finset.sum_le_sum
    intro e _
    rw [radius_widen hn u β e ht]
    exact max_le (radius_nonneg _ _ _) (sub_le_self _ ht)
  unfold total
  have hw : ∑ i, widen β t i = ∑ i, β i + (n : ℝ) * t := by
    simp [widen, Finset.sum_add_distrib]
  rw [hw]
  linarith

/-- Widen by an arbitrarily small positive amount to include zero widths. -/
theorem up_to_three_closed (two : TwoPairBound) (hd : 2 ≤ d) (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) : L ≤ total u β := by
  by_contra! h
  let t := (L - total u β) / 4
  have ht : 0 < t := by unfold t; linarith
  have hL : ∀ i, widen β t i ≤ L := by
    intro i
    unfold widen t
    linarith [width_le_total u hb i]
  have h' := up_to_three two hd hn hn3 hu (fun i => add_pos_of_nonneg_of_pos (hb i) ht) hL
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have h'' := h'.trans (total_widen_le hn u β ht.le)
  have hnt := mul_le_mul_of_nonneg_right hn' ht.le
  unfold t at h'' hnt
  linarith

def widthSq (β : Fin n → ℝ) := ∑ i, (β i) ^ 2

theorem widthSq_widen_lt (hn : 1 ≤ n) (hb : ∀ i, 0 ≤ β i)
    {t : ℝ} (ht : 0 < t) : widthSq β < widthSq (widen β t) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  apply Finset.sum_lt_sum_of_nonempty hne
  intro i _
  exact pow_lt_pow_left₀ (lt_add_of_pos_right _ ht) (hb i) (by decide)

variable {v : Fin 4 → Vec d} {b : Fin 4 → ℝ}

/-- Extremal properties used in the four-zone reduction. -/
structure Selected (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  pos : ∀ i, 0 < b i
  small : total v b < L
  count : liveCount v b = 6
  least : ∀ (w : Fin 4 → Vec d) (c : Fin 4 → ℝ), (∀ i, ‖w i‖ = 1) →
    (∀ i, 0 ≤ c i) → (∀ i, c i ≤ L) → total v b ≤ total w c
  extreme : ∀ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) → (∀ i, c i ≤ L) →
    total v c ≤ total v b → widthSq c ≤ widthSq b

theorem Selected.ltL (h : Selected v b) (i : Fin 4) : b i < L :=
  (width_le_total v (fun j => (h.pos j).le) i).trans_lt h.small

theorem selected_count (two : TwoPairBound) (hd : 2 ≤ d)
    (hu : ∀ i, ‖v i‖ = 1) (hb : ∀ i, 0 < b i) (hL : ∀ i, b i ≤ L)
    (hs : total v b < L)
    (extreme : ∀ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) → (∀ i, c i ≤ L) →
      total v c ≤ total v b → widthSq c ≤ widthSq b) : liveCount v b = 6 := by
  have hlo : 4 < liveCount v b :=
    lt_of_not_ge fun h => hs.not_ge (two hd (by decide) v b hu hb hL h)
  obtain ⟨m, hm⟩ := liveCount_twice (by decide) v b
  by_contra h
  have hhi : 8 ≤ liveCount v b := by omega
  have hpos : 0 < liveCount v b := by omega
  obtain ⟨e, he, hmin⟩ := (liveSigns v b).exists_min_image (radius v b)
    (Finset.card_pos.mp hpos)
  have ht := mem_liveSigns.mp he
  apply (widthSq_widen_lt (by decide : 1 ≤ 4) (fun i => (hb i).le) ht).not_ge
  apply extreme
  · exact fun i => (add_pos (hb i) ht).le
  · intro i
    unfold widen
    rw [add_comm]
    exact radius_add_le hL i
  · rw [total_widen (by decide) ht.le hmin]
    have hhi' : (8 : ℝ) ≤ (liveCount v b : ℝ) := by exact_mod_cast hhi
    apply add_le_of_nonpos_right
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num; linarith) ht.le

theorem selected_exists (two : TwoPairBound) (hd : 2 ≤ d)
    (hv : ∀ i, ‖v i‖ = 1) (hb : ∀ i, 0 < b i) (hL : ∀ i, b i ≤ L)
    (hs : total v b < L) : ∃ w : Fin 4 → Vec d, ∃ c, Selected w c := by
  let U : Set (Fin 4 → Vec d) := {w | ∀ i, ‖w i‖ = 1}
  let B : Set (Fin 4 → ℝ) := {c | ∀ i, c i ∈ Icc (0 : ℝ) L}
  have hU : IsCompact U := by
    simpa [U] using (isCompact_pi_infinite (ι := Fin 4)
      (s := fun _ => Metric.sphere (0 : Vec d) 1) fun _ => isCompact_sphere _ _)
  have hB : IsCompact B := isCompact_pi_infinite (s := fun _ => Icc (0 : ℝ) L)
    fun _ => isCompact_Icc
  have hinit : (v, b) ∈ U ×ˢ B := ⟨hv, fun i => ⟨(hb i).le, hL i⟩⟩
  have hcont : ContinuousOn (fun p => total p.1 p.2) (U ×ˢ B) :=
    fun p hp => (continuousAt_total (by decide) hp.1 p.2).continuousWithinAt
  obtain ⟨⟨w, a⟩, hwa, hmin⟩ := (hU.prod hB).exists_isMinOn ⟨_, hinit⟩ hcont
  have hw : ∀ i, ‖w i‖ = 1 := hwa.1
  have hc : Continuous (total w) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (continuousAt_total (by decide) hw x).comp (x := x)
      (f := fun y => (w, y)) (by fun_prop)
  let M := B ∩ (total w ⁻¹' Iic (total w a))
  have hM : IsCompact M := hB.inter_right (isClosed_Iic.preimage hc)
  have hma : a ∈ M := ⟨hwa.2, le_rfl⟩
  obtain ⟨c, hmc, hmax⟩ := hM.exists_isMaxOn ⟨_, hma⟩
    (show ContinuousOn widthSq M by unfold widthSq; fun_prop)
  have hn : ∀ i, 0 ≤ c i := fun i => (hmc.1 i).1
  have hcL : ∀ i, c i ≤ L := fun i => (hmc.1 i).2
  have hca : total w c ≤ total w a := hmc.2
  have hsmall : total w c < L := hca.trans_lt ((hmin hinit).trans_lt hs)
  have hp : ∀ i, 0 < c i := by
    intro i
    by_contra! hi
    have hdel := delete_zero (n := 3) (by decide) (hw i) hn (le_antisymm hi (hn i))
    have hlow := up_to_three_closed two hd (by decide : 1 ≤ 3) (by decide)
      (u := w ∘ i.succAbove) (β := c ∘ i.succAbove) (fun j => hw _) (fun j => hn _)
    exact hsmall.not_ge (hlow.trans hdel)
  have hext : ∀ f : Fin 4 → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ L) →
      total w f ≤ total w c → widthSq f ≤ widthSq c :=
    fun f hf hfL hle => hmax (show f ∈ M from ⟨fun i => ⟨hf i, hfL i⟩, hle.trans hca⟩)
  refine ⟨w, c, hw, hp, hsmall, selected_count two hd hw hp hcL hsmall hext, ?_, hext⟩
  intro z f hz hf hfL
  exact hca.trans (hmin (show (z, f) ∈ U ×ˢ B from ⟨hz, fun i => ⟨hf i, hfL i⟩⟩))

/-- It suffices to exclude a selected four-wall violation in the original
dimension. All smaller families already satisfy the inequality. -/
theorem four_of_no_selected (two : TwoPairBound) (hd : 2 ≤ d) (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (exclude : ∀ (v : Fin 4 → Vec d) b, ¬Selected v b) :
    L ≤ total u β := by
  by_contra! h
  have hn' := (reduce_to_six two hd hn hn4 hu hb hL h).1
  subst n
  obtain ⟨w, c, hc⟩ := selected_exists two hd hu hb hL h
  exact exclude w c hc

end SphericalZones.Four
