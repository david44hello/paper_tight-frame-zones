/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.MinimumSix
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! # The ghost count without maximizing the squared widths -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

open Four Filter Topology

namespace MinimumSix
variable {v : Fin 4 → Vec d} {b a c : Fin 4 → ℝ} {s : Signs 4} (M : MinimumSix v b)

include M

/-- If the same cells stay live at symmetric endpoints, three half-widths
change equally and the fourth does not change. -/
theorem shift_shape (hd : 2 ≤ d)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) L) (hc : ∀ i, c i ∈ Ioo (0 : ℝ) L)
    (hmid : ∀ i, a i + c i = 2 * b i)
    (hla : ∀ e, 0 < radius v a e ↔ 0 < radius v b e)
    (hlc : ∀ e, 0 < radius v c e ↔ 0 < radius v b e) :
    ∃ (j : Fin 4) (δ : ℝ), a j = b j ∧ ∀ i, i ≠ j → a i - b i = δ := by
  classical
  have hcnt : (liveSigns v b).card = 6 := M.count
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (liveSigns v b).card)
  obtain ⟨ht,_,heq⟩ := M.midpoint_equality ha hc hmid hla hlc
  have change (s) (hs : s ∈ liveSigns v b) := M.live_change hd ha hc hmid
    (ht.trans_lt M.small) ((hla s).mpr (mem_liveSigns.mp hs))
    ((hlc s).mpr (mem_liveSigns.mp hs)) (heq s)
  obtain ⟨S,hS,hδ⟩ := change e he
  let δ := radius v b e - radius v a e
  have hrad (s) (hs : s ∈ liveSigns v b) : radius v b s - radius v a s = δ := by
    obtain ⟨T,hT,hδ'⟩ := change s hs
    have hu : (S ∪ T).card ≤ 4 := by simpa using (S ∪ T).card_le_univ
    have hc := Finset.card_inter_add_card_union S T
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ T).card)
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hi
    exact (hδ' i ht).symm.trans (hδ i hs)
  have hlive : liveSigns v a = liveSigns v b := by
    ext s
    rw [mem_liveSigns,mem_liveSigns,hla]
  have hsum := Finset.sum_congr rfl hrad
  rw [Finset.sum_sub_distrib,sum_live_radius,← hlive,sum_live_radius,
    Finset.sum_const,hlive,hcnt,nsmul_eq_mul] at hsum
  norm_num at hsum
  obtain ⟨T,hsub,hthree⟩ := Finset.exists_subset_card_eq hS
  have hone : Tᶜ.card = 1 := by rw [Finset.card_compl,Fintype.card_fin,hthree]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hone
  have hwidth := Finset.sum_congr (s₁ := T) rfl (fun i hi => hδ i (hsub hi))
  rw [Finset.sum_const,hthree,nsmul_eq_mul] at hwidth
  have hall := Finset.sum_add_sum_compl T (fun i => a i - b i)
  rw [hj,Finset.sum_singleton,Finset.sum_sub_distrib (s := Finset.univ)] at hall
  refine ⟨j,δ,?_,fun i hi => hδ i (hsub ?_)⟩
  · unfold total at ht
    change ∑ i ∈ T, (a i - b i) = (↑(3:ℕ) : ℝ)*δ at hwidth
    push_cast at hwidth
    linarith only [ht,hwidth,hsum,hall]
  · by_contra h
    have he := Finset.mem_compl.mpr h
    rw [hj] at he
    exact hi (Finset.mem_singleton.mp he)

theorem ghost_blocks (hd : 2 ≤ d) (hg : (ghostPairs v b).Nonempty)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) L) (ht : total v a = total v b)
    (hla : ∀ e, 0 < radius v a e ↔ 0 < radius v b e)
    {j : Fin 4} (hj : a j = b j) (hdecr : ∀ i, i ≠ j → a i < b i) : False := by
  classical
  obtain ⟨s,hs⟩ := hg
  obtain ⟨⟨x,hx⟩,hz⟩ := (mem_ghostPairs.mp hs).2
  have ha' : Fits v a s x 0 := by
    refine ⟨hx.1,fun i => ?_⟩
    by_cases hi : i = j
    · rw [hi,hj]; exact hx.2 j
    · linarith [hx.2 i,hdecr i hi]
  have hzero : radius v a s = 0 := by
    apply le_antisymm _ (radius_nonneg _ _ _)
    by_contra! hp
    exact ((hla s).mp hp).ne' hz
  obtain ⟨w,hw⟩ := contact_exists (by decide) M.unit (fun i => (ha i).1) le_rfl
    (best_zero_of_fit (by decide) ha' hzero)
  have he (i : Fin 4) (hi : i ≠ j) : w i = 0 := by
    by_contra hn
    have hh := hw.tight M.unit (fun k => (ha k).1.le) le_rfl hn
    rw [add_zero] at hh
    have hgt := (angle_side_iff hx.1 (oriented_unit M.unit s i) (ha i).1.le (ha i).2.le).mpr
      (by linarith [hx.2 i,hdecr i hi])
    exact hgt.ne hh.symm
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨i,l,q⟩ := Quad.complete hk
  exact (ht.trans_lt M.small).not_ge (two_supported hd M.unit (fun i => (ha i).1.le)
    le_rfl hw q.ij (he i q.il) (he l q.jl))

/-- If the line lies outside every ghost's positive domain then, locally,
the live signs stay fixed. -/
theorem stable_line (z : Fin 4 → ℝ)
    (hg : ∀ e ∈ ghostPairs v b, ∀ t : ℝ, b + t • z ∉ liveDomain v e) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ i, (b + t • z) i ∈ Ioo (0 : ℝ) L) ∧
      ∀ e, 0 < radius v (b + t • z) e ↔ 0 < radius v b e := by
  have hc : Tendsto (fun t : ℝ => b + t • z) (𝓝 0) (𝓝 b) := by
    simpa using (show Continuous (fun t : ℝ => b + t • z) by fun_prop).tendsto 0
  have hwidth : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (b + t • z) i ∈ Ioo (0 : ℝ) L := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hc).eventually
      (Ioo_mem_nhds (M.pos i) (M.ltL i))
  refine hwidth.and ?_
  rw [eventually_all]
  intro e
  by_cases hpos : 0 < radius v b e
  · have hr := (continuous_width_radius (by decide) M.unit e).continuousAt.tendsto.comp hc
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
    filter_upwards [hp.eventually (eventually_infeasible (by decide) M.unit hf)] with t ht
    exact iff_of_false (fun h' => ht (feasible_of_pos (by decide) h')) hpos

/-- If there are no ghosts, test the constant direction. Otherwise any
nonconstant stable direction would make a ghost live at one endpoint. -/
theorem zero_of_stable (hd : 2 ≤ d) {z : Fin 4 → ℝ}
    (hconst : ghostPairs v b = ∅ → ∀ i j, z i = z j)
    (hg : ∀ e ∈ ghostPairs v b, ∀ t : ℝ, b + t • z ∉ liveDomain v e) : z = 0 := by
  have hp := M.stable_line z hg
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨t,⟨ht,ht'⟩,ht₀⟩ := (((hp.and (hn.eventually hp)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).and
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
  have mid (i : Fin 4) : (b + t • z) i + (b + (-t) • z) i = 2 * b i := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨j,δ,hj,hδ⟩ := M.shift_shape hd ht.1 ht'.1 mid ht.2 ht'.2
  obtain ⟨ha,hc,-⟩ := M.midpoint_equality ht.1 ht'.1 mid ht.2 ht'.2
  have hzj : z j = 0 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hj
    exact (mul_eq_zero.mp (by linarith : t*z j = 0)).resolve_left ht₀
  rcases (ghostPairs v b).eq_empty_or_nonempty with he|he
  · exact funext fun i => (hconst he i j).trans hzj
  rcases lt_trichotomy δ 0 with hneg|heq|hpos
  · exact (M.ghost_blocks hd he ht.1 ha ht.2 hj (fun i hi => by linarith [hδ i hi])).elim
  · funext i
    by_cases hi : i = j
    · exact hi.symm ▸ hzj
    have hi' := hδ i hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi'
    exact (mul_eq_zero.mp (by linarith : t*z i = 0)).resolve_left ht₀
  · exact (M.ghost_blocks hd he ht'.1 hc ht'.2 (j := j) (by linarith [mid j])
      (fun i hi => by linarith [mid i,hδ i hi])).elim

theorem has_ghost (hd : 2 ≤ d) : (ghostPairs v b).Nonempty := by
  by_contra! h
  have h₁ := M.zero_of_stable hd (z := fun _ => 1) (fun _ _ _ => rfl)
    (by intro e he; simp [h] at he)
  exact one_ne_zero (congrFun h₁ 0)

/-- Choose a supporting hyperplane for each ghost pair. The corresponding
linear forms separate all directions because the selected widths are rigid. -/
theorem four_ghost_pairs (hd : 2 ≤ d) : 4 ≤ (ghostPairs v b).card := by
  classical
  let G := ↥(ghostPairs v b)
  have sep (e : G) : ∃ f : StrongDual ℝ (Fin 4 → ℝ), ∀ a ∈ liveDomain v e.1, f a < f b := by
    apply geometric_hahn_banach_open_point (convex_liveDomain (by decide) M.unit e.1)
      (isOpen_liveDomain (by decide) M.unit e.1)
    intro hb
    exact hb.2.ne' (mem_ghostPairs.mp e.2).2.2
  choose f hf using sep
  let F : (Fin 4 → ℝ) →ₗ[ℝ] (G → ℝ) := LinearMap.pi fun e => (f e).toLinearMap
  have inj : Function.Injective F := by
    intro a c he
    apply sub_eq_zero.mp
    apply M.zero_of_stable hd (fun he => False.elim ((M.has_ghost hd).ne_empty he))
    intro e he' t ht
    let g : G := ⟨e, he'⟩
    have hfg : f g a = f g c := congrFun he g
    have hlt := hf g _ ht
    rw [map_add, map_smul, map_sub, hfg, sub_self, smul_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hd := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [G, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] using hd

end MinimumSix
end SphericalZones
