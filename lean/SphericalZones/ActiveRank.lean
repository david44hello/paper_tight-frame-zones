/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.LowRank
import Mathlib.Tactic.Linarith

/-! # Dimension of the active span -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

def activeSpan (u : Fin n → Vec d) (β : Fin n → ℝ) :=
  Submodule.span ℝ (center u β '' (activeSigns u β : Set (Signs n)))

theorem active_in_span (h : Active u β e) : center u β e ∈ activeSpan u β :=
  Submodule.subset_span ⟨e,mem_activeSigns.mpr h,rfl⟩

/-- The rank bound also applies to the three-pair observation in the discussion. -/
theorem active_rank (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) :
    2 * Module.finrank ℝ (activeSpan u β) ≤ liveCount u β := by
  classical
  let i : Fin n := ⟨0,hn⟩
  let A := activeSigns u β
  let T := A.filter fun e => e i = true
  let R := T.image reverseSigns
  have rev : Function.Injective (@reverseSigns n) :=
    Function.LeftInverse.injective reverseSigns_reverseSigns
  have hdj : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro e he h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    have hh := (Finset.mem_filter.mp he).2
    simp [reverseSigns,(Finset.mem_filter.mp hf).2] at hh
  have hsub : T ∪ R ⊆ A := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact (Finset.mem_filter.mp h).1
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    exact mem_activeSigns.mpr (mem_activeSigns.mp (Finset.mem_filter.mp hf).1).reverse
  let U := Submodule.span ℝ (Set.range fun e : ↥T => center u β e)
  have hspan : activeSpan u β ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    have ha : e ∈ A := he
    by_cases hp : e i = true
    · exact Submodule.subset_span ⟨⟨e,Finset.mem_filter.mpr ⟨ha,hp⟩⟩,rfl⟩
    have hr : reverseSigns e ∈ T :=
      Finset.mem_filter.mpr ⟨mem_activeSigns.mpr (mem_activeSigns.mp ha).reverse,
        by simp [reverseSigns,hp]⟩
    have hr' : center u β (reverseSigns e) ∈ U := Submodule.subset_span ⟨⟨_,hr⟩,rfl⟩
    simpa using U.neg_mem hr'
  have hu' : Module.finrank ℝ U ≤ T.card := by
    simpa [U,Set.finrank] using (finrank_range_le_card (R := ℝ) (fun e : ↥T => center u β e))
  have hrank := (Submodule.finrank_mono hspan).trans hu'
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdj,show R.card = T.card from
    Finset.card_image_of_injective _ rev] at hcard
  apply le_trans _ (active_count hd hn hu hb hB)
  change 2 * Module.finrank ℝ (activeSpan u β) ≤ A.card
  omega

theorem planar_active_bound (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) (hm : MergeFree u β)
    (hr : Module.finrank ℝ (activeSpan u β) ≤ 2) :
    L ≤ total u β :=
  planar_opening hd hn hu hb hB hm hr (fun _ => active_in_span)

end SphericalZones
