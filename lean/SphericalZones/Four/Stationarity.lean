/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stationarity of the radius bounds at a minimum -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open Filter Topology
variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {e : Signs 4}
    {x y : Vec d} {r : ℝ}

theorem force_zero_singleton {i : Fin 4} (h : Contact v b (singleMinus i) x 0 a)
    (hi : a i = 0) : force v b (singleMinus i) x 0 a = 0 := by
  have he (j) : coeff (singleMinus i) a j = a j := by
    by_cases hj : j = i <;> simp [coeff, singleMinus, hj, hi]
  have hr := h.signed_sum
  simp_rw [he] at hr
  have hs := h.sum
  simp only [add_zero] at hs
  simp only [force, he, Real.cos_zero, mul_one, Finset.sum_sub_distrib, ← Finset.sum_smul,
    hr, hs, one_smul, sub_self, smul_zero]

theorem UpperRate.reverse {V : Vec d} (h : UpperRate v b e V) :
    UpperRate v b (reverseSigns e) V := by
  simpa only [UpperRate, radius_neg_sign] using h

theorem Circuit.singleton_rate (h : Circuit v b p) (i : Fin 4) :
    UpperRate v b (singleMinus i) 0 := by
  obtain ⟨x, a, ha, hi, -⟩ := h.face_contact i
  have hf := force_zero_singleton ha hi
  have hz := (h.all_ghosts i).2
  have ha' : Contact v b (singleMinus i) x (radius v b (singleMinus i)) a := by rwa [hz]
  have he := ha'.upper_rate h.toSelected (fun _ => by rwa [hz])
  rwa [hz, hf] at he

theorem Circuit.rate_exists (h : Circuit v b p) (e : Signs 4) :
    ∃ V : Vec d, UpperRate v b e V := by
  by_cases hf : Feasible v b e
  · by_cases hz : radius v b e = 0
    · obtain ⟨i, hi⟩ := h.ghost_shape ⟨hf, hz⟩
      rcases hi with rfl | rfl
      · exact ⟨_, h.singleton_rate i⟩
      · exact ⟨_, (h.singleton_rate i).reverse⟩
    · obtain ⟨x, a, ha⟩ := contact_at_radius (by decide) h.unit h.pos hf
      exact ⟨_, ha.upper_rate h.toSelected fun he => (hz he).elim⟩
  · exact ⟨_, rate_infeasible h.toSelected hf⟩

theorem Selected.nonnegative_rate (h : Selected v b) (V : Signs 4 → Vec d)
    (hv : ∀ e, UpperRate v b e (V e)) (z : Vec d) :
    0 ≤ 2 * (∑ i, widthRate v b z i) + ∑ e, ⟪V e, z⟫ := by
  by_contra! hn
  let ε := -(2 * (∑ i, widthRate v b z i) + ∑ e, ⟪V e, z⟫) / 32
  have hε : 0 < ε := by unfold ε; linarith
  have hrate : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e,
      radius (movingPole v b z t) (movingWidth v b z t) e ≤
        radius v b e + t * (⟪V e, z⟫ + ε) := by
    rw [eventually_all]
    exact fun e => hv e z ε hε
  obtain ⟨t, h₁, h₂, ht⟩ := (hrate.and ((h.moving_admissible z).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
  have htmin := h.least (movingPole v b z t) (movingWidth v b z t) (h.moving_unit z t)
    (fun i => (h₂ i).1.le) (fun i => (h₂ i).2.le)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => h₁ e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card (Signs 4) = 16 by
      simp [Signs]] at hs
  have hw : ∑ i, movingWidth v b z t i = ∑ i, b i + t * ∑ i, widthRate v b z i := by
    simp only [movingWidth, Finset.sum_add_distrib, Finset.mul_sum]
  unfold total at htmin
  rw [hw] at htmin
  have hneg : 2 * (∑ i, widthRate v b z i) + (∑ e, ⟪V e, z⟫) + 16 * ε < 0 := by
    unfold ε
    linarith
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs, htmin, mul_neg_of_pos_of_neg ht hneg]

theorem Selected.stationary (h : Selected v b) (V : Signs 4 → Vec d)
    (hv : ∀ e, UpperRate v b e (V e)) (z : Vec d) :
    2 * (∑ i, widthRate v b z i) + ∑ e, ⟪V e, z⟫ = 0 := by
  have hn := h.nonnegative_rate V hv (-z)
  have hn' (i) : widthRate v b (-z) i = -widthRate v b z i := by
    simp [widthRate]
  simp_rw [hn', inner_neg_right, Finset.sum_neg_distrib] at hn
  exact le_antisymm (by linarith) (h.nonnegative_rate V hv z)

theorem Circuit.unique_rate (h : Circuit v b p) {U V : Vec d}
    (hu : UpperRate v b e U) (hv : UpperRate v b e V) : U = V := by
  classical
  choose G hG using h.rate_exists
  let z := U - V
  have he (W : Vec d) (hw : UpperRate v b e W) :
      2 * (∑ i, widthRate v b z i) +
        ((∑ f ∈ Finset.univ.erase e, ⟪G f, z⟫) + ⟪W, z⟫) = 0 := by
    let F := Function.update G e W
    have hf : ∀ f, UpperRate v b f (F f) := by
      intro f
      by_cases heq : f = e
      · simpa [F, heq] using hw
      · simpa [F, heq] using hG f
    have hstat := h.stationary F hf z
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)] at hstat
    have hsum : ∑ f ∈ Finset.univ.erase e, ⟪F f, z⟫ =
        ∑ f ∈ Finset.univ.erase e, ⟪G f, z⟫ := by
      apply Finset.sum_congr rfl
      intro f hfe
      simp [F, (Finset.mem_erase.mp hfe).1]
    rw [hsum, show F e = W by simp [F]] at hstat
    exact hstat
  have hz : ⟪z, z⟫ = 0 := by
    change ⟪U - V, z⟫ = 0
    rw [inner_sub_left]
    linarith only [he U hu, he V hv]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end SphericalZones.Four
