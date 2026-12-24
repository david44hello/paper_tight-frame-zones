/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.PairGeometry
public import SphericalZones.Merge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # At most two active pairs -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

theorem single_total (hn : 1 ≤ n) (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    (∑ i, β i) + radius u β e ≤ total u β := by
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({e,reverseSigns e} : Finset (Signs n))) (f := radius u β)
    (fun s _ _ => radius_nonneg u β s)
  rw [Finset.sum_insert (by simpa using (reverseSigns_ne hn e).symm),Finset.sum_singleton,
    radius_neg_sign] at hsum
  unfold total
  linarith

theorem single_controls (h0 : ∀ f, ‖center u β f‖ < 1)
    (h : ∀ f, Active u β f → f = e ∨ f = reverseSigns e) :
    Controls u β (center u β e) (center u β e) := by
  intro y hp hm _ _
  apply active_determines h0 y
  intro f hf
  rcases h f (mem_activeSigns.mp hf) with rfl | rfl
  · exact hp
  · rwa [center_reverse]

/-- Four different active signs exhaust the available count, and their radii
count twice in the full signed sum. -/
theorem pair_controls (hn : 1 ≤ n) (h0 : ∀ f, ‖center u β f‖ < 1)
    (hm : (activeSigns u β).card ≤ 4) (he : Active u β e) (hf : Active u β f)
    (hne : f ≠ e) (hnr : f ≠ reverseSigns e) :
    Controls u β (center u β e) (center u β f) ∧
      (∑ i, β i) + (radius u β e + radius u β f) ≤ total u β := by
  classical
  let F : Finset (Signs n) := {e,reverseSigns e,f,reverseSigns f}
  have hrev : reverseSigns e ≠ reverseSigns f :=
    fun h => hne (Function.LeftInverse.injective reverseSigns_reverseSigns h).symm
  have hef : e ≠ reverseSigns f := by
    intro h
    apply hnr
    rw [h,reverseSigns_reverseSigns]
  have h₁ : e ∉ ({reverseSigns e,f,reverseSigns f} : Finset (Signs n)) := by
    simp [(reverseSigns_ne hn e).symm,hne.symm,hef]
  have h₂ : reverseSigns e ∉ ({f,reverseSigns f} : Finset (Signs n)) := by
    simp [hnr.symm,hrev]
  have h₃ : f ∉ ({reverseSigns f} : Finset (Signs n)) := by
    simpa using (reverseSigns_ne hn f).symm
  have hcard : F.card = 4 := by
    rw [show F = _ from rfl,Finset.card_insert_of_notMem h₁,Finset.card_insert_of_notMem h₂,
      Finset.card_insert_of_notMem h₃,Finset.card_singleton]
  have hsub : F ⊆ activeSigns u β := by
    intro s hs
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hs
    rw [mem_activeSigns]
    rcases hs with rfl | rfl | rfl | rfl
    · exact he
    · exact he.reverse
    · exact hf
    · exact hf.reverse
  have hall := Finset.eq_of_subset_of_card_le hsub (hm.trans_eq hcard.symm)
  constructor
  · intro y hp hm' hq hn'
    apply active_determines h0 y
    rw [← hall]
    intro s hs
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hp
    · rwa [center_reverse]
    · exact hq
    · rwa [center_reverse]
  · have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (f := radius u β) (fun s _ _ => radius_nonneg u β s)
    unfold F at hsum
    rw [Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_insert h₃,
      Finset.sum_singleton,radius_neg_sign,radius_neg_sign] at hsum
    unfold total
    linarith

theorem split_centers (u : Fin n → Vec d) (β : Fin n → ℝ) (e f : Signs n) :
    ∃ J : Finset (Fin n),
      center u β e = signedSum u β e J + signedSum u β e Jᶜ ∧
      center u β f = signedSum u β e J - signedSum u β e Jᶜ := by
  let J := Finset.univ.filter fun i => e i = f i
  have h₁ : center u β e = signedSum u β e J + signedSum u β e Jᶜ :=
    (Finset.sum_add_sum_compl J (fun i => sin (β i) • oriented u e i)).symm
  have h₂ := center_sub_eq u β e f
  have hJ : Finset.univ.filter (fun i => e i ≠ f i) = Jᶜ := by
    ext i
    simp [J]
  rw [hJ,h₁,two_smul] at h₂
  refine ⟨J,h₁,?_⟩
  calc
    _ = (signedSum u β e J + signedSum u β e Jᶜ) -
        (signedSum u β e Jᶜ + signedSum u β e Jᶜ) := by rw [← h₂]; abel
    _ = _ := by abel

theorem two_radius_sum (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) (h : MergeFree u β)
    (he : Active u β e) (hf : Active u β f) (hne : f ≠ e) (hnr : f ≠ reverseSigns e)
    (hc : Controls u β (center u β e) (center u β f)) :
    L - ∑ i, β i ≤ radius u β e + radius u β f := by
  obtain ⟨J,hv,hw⟩ := split_centers u β e f
  let a := signedSum u β e J
  let b := signedSum u β e Jᶜ
  change center u β e = a + b at hv
  change center u β f = a - b at hw
  obtain ⟨p,hp⟩ := hf.nonempty
  have ha : a ≠ 0 := by
    intro hz
    apply hnr (facet_center_unique hu hb hB hp ?_)
    rw [center_reverse,hv,hw,hz,zero_sub,zero_add]
  have hb' : b ≠ 0 := by
    intro hz
    apply hne (facet_center_unique hu hb hB hp ?_)
    rw [hv,hw,hz,sub_zero,add_zero]
  have hpole : center u β e = ‖a‖ • normalize a + ‖b‖ • normalize b := by
    rwa [norm_smul_normalize,norm_smul_normalize]
  have hother : center u β f = ‖a‖ • normalize a - ‖b‖ • normalize b := by
    rwa [norm_smul_normalize,norm_smul_normalize]
  have hcap (S : Finset (Fin n)) :
      ‖signedSum u β e S‖ ≤ cos (L - ∑ i ∈ S, β i) := by
    rw [L,cos_pi_div_two_sub]
    exact h e S
  have hle (S : Finset (Fin n)) : L - ∑ i ∈ S, β i ≤ L :=
    sub_le_self _ (Finset.sum_nonneg fun i _ => (hb i).le)
  have hs := paired_sum hd hn hu hb hB (norm_normalize ha) (norm_normalize hb')
    (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb') hpole hother he hf hc
    (hle J) (hle Jᶜ) (hcap J) (hcap Jᶜ)
  linarith only [hs, Finset.sum_add_sum_compl J β]

/-- A merge-free arrangement with at most two active antipodal pairs. -/
theorem few_active (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) (h : MergeFree u β)
    (hm : (activeSigns u β).card ≤ 4) : L ≤ total u β := by
  have h0 := h.center_lt_one hb hB
  obtain ⟨e,he⟩ := active_exists hn hu h0
  by_cases hs : ∀ f, Active u β f → f = e ∨ f = reverseSigns e
  · have hr := single_radius hd hn hu hb hB h he (single_controls h0 hs)
    linarith only [hr,single_total hn u β e]
  push Not at hs
  obtain ⟨f,hf,hne,hnr⟩ := hs
  obtain ⟨hc,ht⟩ := pair_controls hn h0 hm he hf hne hnr
  linarith only [ht,two_radius_sum hd hn hu hb hB h he hf hne hnr hc]

/-- Apply the reduction after bounding the active count by the live count. -/
theorem two_pairs_proof : TwoPairBound := by
  intro d n hd hn u β hu hb _ hm
  refine reduce_to_merge_free ?_ hn hu hb hm
  intro m hm v b hv hb' hB h hcnt
  exact few_active hd hm hv hb' hB h ((active_count hd hm hv hb' hB).trans hcnt)

end SphericalZones
