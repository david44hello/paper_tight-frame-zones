/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.SignedSums
public import SphericalZones.Four.Arc
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! # Replacing a group of zones by one zone -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {m : ℕ} {v : Fin m → Vec d} {b : Fin m → ℝ}

/-- Compare signed arrangements via an injection carrying every fitting ball over. -/
theorem compare_fits (hn : 1 ≤ n) (φ : Signs m → Signs n) (hinj : Function.Injective φ)
    (hsum : ∑ i, b i = ∑ i, β i)
    (h : ∀ s x r, Fits v b s x r → Fits u β (φ s) x r) :
    liveCount v b ≤ liveCount u β ∧ total v b ≤ total u β := by
  classical
  have hrad (s : Signs m) : radius v b s ≤ radius u β (φ s) :=
    radius_le_of_forall (radius_nonneg _ _ _) fun x r _ hr => le_radius_of_fits hn (h s x r hr)
  constructor
  · have hsub : (liveSigns v b).image φ ⊆ liveSigns u β := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.trans_le (hrad s)⟩
    unfold liveCount
    rw [← Finset.card_image_of_injective (liveSigns v b) hinj]
    exact Finset.card_le_card hsub
  · unfold total
    rw [hsum]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
    calc
      _ ≤ ∑ s : Signs m, radius u β (φ s) := Finset.sum_le_sum fun s _ => hrad s
      _ = ∑ t ∈ Finset.univ.image φ, radius u β t := (Finset.sum_image hinj.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => radius_nonneg _ _ _)

abbrev MergeIndex (J : Finset (Fin n)) := Option ↥(Jᶜ : Finset (Fin n))

def mergeData {α : Type} (E : MergeIndex J ≃ Fin m) (g : Fin n → α) (a : α) (k : Fin m) :=
  (E.symm k).elim a (fun i => g i.val)

def mergeLift (E : MergeIndex J ≃ Fin m) (e : Signs n) (s : Signs m) : Signs n :=
  fun i => if hi : i ∈ J then (if s (E none) then e i else !(e i))
    else s (E (some ⟨i,Finset.mem_compl.mpr hi⟩))

variable (E : MergeIndex J ≃ Fin m)

theorem mergeLift_inj (hJ : J.Nonempty) (e : Signs n) : Function.Injective (mergeLift E e) := by
  intro s t h
  funext k
  obtain ⟨l,rfl⟩ := E.surjective k
  cases l with
  | none =>
    obtain ⟨i,hi⟩ := hJ
    have hh := congrFun h i
    cases hs : s (E none) <;> cases ht : t (E none) <;>
      simp [mergeLift, hi, hs, ht] at hh ⊢
  | some i =>
    simpa [mergeLift, Finset.mem_compl.mp i.property] using congrFun h i.val

theorem mergeLift_reverse (e : Signs n) (s : Signs m) :
    mergeLift E e (reverseSigns s) = reverseSigns (mergeLift E e s) := by
  funext i
  by_cases hi : i ∈ J <;> cases hs : s (E none) <;> simp [reverseSigns, mergeLift, hi, hs]

theorem mergeData_forall {α : Type} {g : Fin n → α} {a : α} {P : α → Prop}
    (hg : ∀ i, P (g i)) (ha : P a) : ∀ k, P (mergeData E g a k) := by
  intro k
  obtain ⟨l,rfl⟩ := E.surjective k
  cases l <;> simp [mergeData, ha, hg]

theorem mergeData_sum (β : Fin n → ℝ) :
    ∑ k, mergeData E β (∑ i ∈ J, β i) k = ∑ i, β i := by
  rw [← E.sum_comp, Fintype.sum_option]
  simp only [mergeData, Equiv.symm_apply_apply, Option.elim_none, Option.elim_some,
    Finset.sum_coe_sort]
  exact Finset.sum_add_sum_compl _ _

theorem mergeLift_fits (s : Signs m) {r : ℝ}
    (hang : ∀ i ∈ J, angle z (oriented u e i) ≤ (∑ j ∈ J, β j) - β i)
    (hf : Fits (mergeData E u z) (mergeData E β (∑ j ∈ J, β j)) s x r) :
    Fits u β (mergeLift E e s) x r := by
  refine ⟨hf.1, fun i => ?_⟩
  by_cases hi : i ∈ J
  · have h := hf.2 (E none)
    have ho : oriented u (mergeLift E e s) i =
        if s (E none) then oriented u e i else -oriented u e i := by
      unfold oriented
      cases h₀ : s (E none) <;> cases h₁ : e i <;> simp [mergeLift, hi, h₀, h₁]
    rw [ho]
    cases hs : s (E none) <;> simp [oriented, mergeData, hs] at h ⊢
    · have ha := angle_le_angle_add_angle x (-z) (-(oriented u e i))
      rw [angle_neg_neg] at ha
      have hh := hang i hi
      simp [oriented] at ha hh
      linarith
    · have ha := angle_le_angle_add_angle x z (oriented u e i)
      have hh := hang i hi
      simp [oriented] at ha hh
      linarith
  · simpa [oriented, mergeData, mergeLift, hi] using
      hf.2 (E (some ⟨i,Finset.mem_compl.mpr hi⟩))

/-- Merging preserves total width, and increases neither live count nor the objective. -/
theorem merge_reduction (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hJ : 1 < J.card) (hz : ‖z‖ = 1)
    (hang : ∀ i ∈ J, angle z (oriented u e i) ≤ (∑ j ∈ J, β j) - β i) :
    ∃ (m : ℕ) (v : Fin m → Vec d) (b : Fin m → ℝ), 1 ≤ m ∧ m < n ∧
      (∀ k, ‖v k‖ = 1) ∧ (∀ k, 0 < b k) ∧ (∑ k, b k) = (∑ i, β i) ∧
      liveCount v b ≤ liveCount u β ∧ total v b ≤ total u β := by
  have hcard : J.card ≤ n := by simpa using J.card_le_univ
  have hne := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hJ)
  let E' := Fintype.equivFin (MergeIndex J)
  have hsize : Fintype.card (MergeIndex J) = n - J.card + 1 := by
    simp [MergeIndex]
  have hpos := Finset.sum_pos (s := J) (fun i _ => hb i) hne
  refine ⟨_,mergeData E' u z,mergeData E' β (∑ i ∈ J, β i),by omega,by omega,
    mergeData_forall E' (P := fun x : Vec d => ‖x‖ = 1) hu hz,
    mergeData_forall E' (P := fun t : ℝ => 0 < t) hb hpos,mergeData_sum E' β,?_⟩
  exact compare_fits (by omega) (mergeLift E' e) (mergeLift_inj E' hne e)
    (mergeData_sum E' β) (fun s _ _ => mergeLift_fits E' s hang)

/-- The two-zone version includes exact touching and coincident poles. -/
theorem merge_pair (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hB : ∑ i, β i < L) {i j : Fin n} (hij : i ≠ j)
    (ha : angle (oriented u e i) (oriented u e j) ≤ β i + β j) :
    ∃ (m : ℕ) (v : Fin m → Vec d) (b : Fin m → ℝ), 1 ≤ m ∧ m < n ∧
      (∀ k, ‖v k‖ = 1) ∧ (∀ k, 0 < b k) ∧ (∑ k, b k) = (∑ k, β k) ∧
      liveCount v b ≤ liveCount u β ∧ total v b ≤ total u β := by
  have hsum : ∑ k ∈ ({i,j} : Finset (Fin n)), β k = β i + β j := by simp [hij]
  have hsmall := (subset_width_le hb {i,j}).trans_lt hB
  rw [hsum, L] at hsmall
  obtain ⟨z,hz,hzi,hzj,-⟩ := Four.joining_arc (oriented_unit hu e i) (oriented_unit hu e j)
    (hb j).le (hb i).le (by linarith) (by linarith [Real.pi_pos])
  apply merge_reduction (e := e) (J := {i,j}) hu hb (by simp [hij]) hz
  intro k hk
  rw [hsum]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl <;> linarith

theorem reduce_to_merge_free
    (base : ∀ {m : ℕ}, 1 ≤ m → ∀ (v : Fin m → Vec d) (b : Fin m → ℝ),
      (∀ i, ‖v i‖ = 1) → (∀ i, 0 < b i) → ∑ i, b i < L →
      MergeFree v b → liveCount v b ≤ 4 → L ≤ total v b)
    (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hm : liveCount u β ≤ 4) : L ≤ total u β := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hB : ∑ i, β i < L
    · by_cases h : MergeFree u β
      · exact base hn u β hu hb hB h hm
      obtain ⟨e,J,z,hJ,hz,hang⟩ := exists_merge hu hb hB h
      obtain ⟨m,v,b,hp,hlt,hv,hb',-,hcnt,htot⟩ := merge_reduction hu hb hJ hz hang
      exact (ih m hlt hp hv hb' (hcnt.trans hm)).trans htot
    · exact (le_of_not_gt hB).trans (width_sum_le_total _ _)

end SphericalZones
