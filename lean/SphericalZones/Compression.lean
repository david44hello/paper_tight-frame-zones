/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.LowRank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Compression and isometric embedding of positive fitting radii -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {m : ℕ} {v : Fin n → Vec m}

theorem radius_le_same_gram (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (h : ∀ i j, ⟪u i,u j⟫ = ⟪v i,v j⟫) (e : Signs n) :
    radius u β e ≤ radius v β e := by
  apply radius_le_of_forall (radius_nonneg _ _ _)
  intro x r hr hf
  let W := Submodule.span ℝ (Set.range u)
  have huW (i) : u i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨hx,hfit⟩ := project_fits hn hu hb huW hr hf
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [← hc] at hfit
  have hi (j) : ⟪∑ i, c i • u i,u j⟫ = ⟪∑ i, c i • v i,v j⟫ := by
    simp only [sum_inner,real_inner_smul_left,h]
  have hsq : ‖∑ i, c i • v i‖^2 = ‖∑ i, c i • u i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_sum,inner_sum]
    simp only [real_inner_smul_right,hi]
  rw [hfit.1] at hsq
  have hv1 : ‖∑ i, c i • v i‖ = 1 := by nlinarith [norm_nonneg (∑ i, c i • v i)]
  apply le_radius_of_fits hn (x := ∑ i, c i • v i)
  refine ⟨hv1,fun i => ?_⟩
  have ha : angle (∑ i, c i • u i) (oriented u e i) =
      angle (∑ i, c i • v i) (oriented v e i) := by
    simp only [angle,hfit.1,hv1,oriented_unit hu,oriented_unit hv]
    unfold oriented
    split <;> simp [hi]
  rw [← ha]
  exact hfit.2 i

theorem same_gram (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (h : ∀ i j, ⟪u i,u j⟫ = ⟪v i,v j⟫) :
    radius u β = radius v β ∧ liveCount u β = liveCount v β ∧ total u β = total v β := by
  have hr : radius u β = radius v β := funext fun e =>
    le_antisymm (radius_le_same_gram hn hu hv hb h e)
      (radius_le_same_gram hn hv hu hb (fun i j => (h i j).symm) e)
  exact ⟨hr,by simp only [liveCount,liveSigns,hr],by simp only [total,hr]⟩

theorem compression_map (W : Submodule ℝ (Vec d)) (h : Module.finrank ℝ W ≤ m) :
    Nonempty (W →ₗᵢ[ℝ] Vec m) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have Or := b.orthonormal.comp (Fin.castLE h) (Fin.castLE_injective h)
  let U := Submodule.span ℝ (Set.range (b ∘ Fin.castLE h))
  have hrank : Module.finrank ℝ U = Module.finrank ℝ W := by
    simpa [U] using finrank_span_eq_card Or.linearIndependent
  let T := (stdOrthonormalBasis ℝ U).reindex (finCongr hrank)
  let E := (stdOrthonormalBasis ℝ W).repr.trans T.repr.symm
  exact ⟨U.subtypeₗᵢ.comp E.toLinearIsometry⟩

theorem reduce_dimension (hn : 1 ≤ n) (hnm : n ≤ m) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) :
    ∃ v : Fin n → Vec m, (∀ i, ‖v i‖ = 1) ∧ (∀ i j, ⟪u i,u j⟫ = ⟪v i,v j⟫) ∧
      radius u β = radius v β ∧ liveCount u β = liveCount v β ∧ total u β = total v β := by
  let W := Submodule.span ℝ (Set.range u)
  have hW : Module.finrank ℝ W ≤ n := by simpa [W,Set.finrank] using finrank_range_le_card (R := ℝ) u
  obtain ⟨T⟩ := compression_map W (hW.trans hnm)
  let u' : Fin n → W := fun i => ⟨u i,Submodule.subset_span (Set.mem_range_self i)⟩
  let v := fun i => T (u' i)
  have hv (i) : ‖v i‖ = 1 := (T.norm_map _).trans (hu i)
  have hh (i j) : ⟪u i,u j⟫ = ⟪v i,v j⟫ := (T.inner_map_map (u' i) (u' j)).symm
  exact ⟨v,hv,hh,same_gram hn hu hv hb hh⟩

end SphericalZones
