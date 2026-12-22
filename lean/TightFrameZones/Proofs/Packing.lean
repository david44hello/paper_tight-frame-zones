/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Pieces
public import TightFrameZones.Defs.Basis
import Mathlib.Tactic.Linarith

/-! # Section 4.2: several parent cells

Balls in distinct antipodal pairs of parent cells count disjoint, antipode-free sets of final sign
patterns (equation (10)). With Lemma 4.1 this gives the violation inequality, the dichotomy, and,
with the explicit piece on the side of the center, the single-zone loss (11). -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- Fibers of parent patterns that are distinct up to reversal on `S ≠ ∅` form a pair-free set. -/
theorem fiber_union_pairFree {m : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (e : Fin m → Signs n)
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i))) :
    ∀ f ∈ Finset.univ.biUnion (fun j => fiber S (e j)),
      reverseSigns f ∉ Finset.univ.biUnion (fun j => fiber S (e j)) := by
  intro f hf hrf
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter] at hf hrf
  obtain ⟨j, hj⟩ := hf
  obtain ⟨k, hk⟩ := hrf
  obtain ⟨i₀, hi₀⟩ := hS
  by_cases hjk : j = k
  · subst hjk
    have h1 := hj i₀ hi₀
    have h2 := hk i₀ hi₀
    simp only [reverseSigns] at h2
    rw [← h1] at h2
    cases hf : f i₀ <;> simp [hf] at h2
  · apply (hdist k j (Ne.symm hjk)).2
    intro i hi
    have h1 := hj i hi
    have h2 := hk i hi
    simp only [reverseSigns] at h2
    rw [← h2, h1]

/-- Equation (10) at the level of `total`. -/
theorem packing_le_total (hD : 2 ≤ D) (hn : 1 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    {β : Fin n → ℝ} (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {S : Finset (Fin n)}
    (hS : S.Nonempty) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D) (t : Fin m → ℝ)
    (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i))) :
    (∑ i, β i) + ∑ j, pieceSum u β (hits u β S (p j) (t j)) (p j) (t j) ≤ total u β := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun j => fiber S (e j)) := by
    intro j _ k _ hjk
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfj hfk
    simp only [fiber, Finset.mem_filter] at hfj hfk
    exact (hdist j k hjk).1 fun i hi => (hfj.2 i hi).symm.trans (hfk.2 i hi)
  have h1 : ∑ j, pieceSum u β (hits u β S (p j) (t j)) (p j) (t j) ≤
      ∑ j, ∑ f ∈ fiber S (e j), radius u β f :=
    Finset.sum_le_sum fun j _ =>
      pieceSum_le_fiber hD hn hu hb hL (hp j) (ht j).1 (ht j).2 (hA j)
  rw [← Finset.sum_biUnion hdisj] at h1
  have h2 := width_add_sum_radius_le u β _ (fiber_union_pairFree hS e hdist)
  linarith

theorem packing_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : S.Nonempty) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D) (t : Fin m → ℝ)
    (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i))) :
    PhiAtLeast u β ((∑ i, β i) + ∑ j, pieceSum u β (hits u β S (p j) (t j)) (p j) (t j)) :=
  phiAtLeast_of_le_total hD hn hu hb hL
    (packing_le_total hD hn hu hb hL hS e p t hp ht hA hdist)

/-- One ball: `B + R(A) ≤ Φ`. -/
theorem single_le_total (hD : 2 ≤ D) (hn : 1 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    {β : Fin n → ℝ} (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {S : Finset (Fin n)}
    (hS : S.Nonempty) {e : Signs n} {p : Vec D} {t : ℝ} (hp : ‖p‖ = 1) (ht : 0 < t)
    (htL : t < L) (hA : openCap p t ⊆ parentCell u β S e) :
    (∑ i, β i) + pieceSum u β (hits u β S p t) p t ≤ total u β := by
  have h := packing_le_total (m := 1) hD hn hu hb hL hS (fun _ => e) (fun _ => p) (fun _ => t)
    (fun _ => hp) (fun _ => ⟨ht, htL⟩) (fun _ => hA)
    (fun j k hjk => absurd (Subsingleton.elim j k) hjk)
  simpa using h

theorem total_lt_of_violation (hD : 2 ≤ D) (hn : 1 ≤ n) {u : Fin n → Vec D}
    (hu : ∀ i, ‖u i‖ = 1) {β : Fin n → ℝ} (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (hviol : ¬ componentBound u β) : total u β < L := by
  by_contra h
  exact hviol (componentBound_of_le_total hD hn hu hb hL (not_lt.mp h))

theorem sum_eq_inner_add_omitted (β : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ i, β i = ∑ i ∈ S, β i + omitted β S := by
  classical
  unfold omitted
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp

theorem packing_violation_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (S : Finset (Fin n)) (hS : S.Nonempty) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D)
    (t : Fin m → ℝ) (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (hviol : ¬ componentBound u β) :
    (∑ i ∈ S, β i) + (∑ j, t j) - L + omitted β S <
      ∑ j, (t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j)) := by
  have h1 := packing_le_total hD hn hu hb hL hS e p t hp ht hA hdist
  have h2 := total_lt_of_violation hD hn hu hb hL hviol
  rw [sum_eq_inner_add_omitted β S] at h1
  rw [Finset.sum_sub_distrib]
  linarith

theorem eq_singleton_of_card_le_one {s : Finset (Fin n)} {i : Fin n} (hs : s.card ≤ 1)
    (hi : i ∈ s) : s = {i} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
  exact Finset.card_le_one.mp hs j hj i hi

theorem packing_dichotomy_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D)
    (t : Fin m → ℝ) (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (hδ : 0 ≤ (∑ i ∈ S, β i) + (∑ j, t j) - L) (hviol : ¬ componentBound u β) :
    (∃ i j k, j ≠ k ∧ hits u β S (p j) (t j) = {i} ∧ hits u β S (p k) (t k) = {i}) ∨
      ∃ j, 2 ≤ (hits u β S (p j) (t j)).card ∧
        pieceSum u β (hits u β S (p j) (t j)) (p j) (t j) < t j := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hshare, hbig⟩ := hcon
  have hb0 : ∀ i, 0 ≤ β i := fun i => (hb i).le
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let W' : Fin m → Finset (Fin n) := fun j =>
    if (hits u β S (p j) (t j)).card ≤ 1 then hits u β S (p j) (t j) else ∅
  have hloss : ∀ j, t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j) ≤
      ∑ i ∈ W' j, β i := by
    intro j
    by_cases hc : (hits u β S (p j) (t j)).card ≤ 1
    · have h := lemma_4_1_loss_proved hD u hu β hb hL S hS (e j) (p j) (hp j) (t j) (ht j).1
        (ht j).2 (hA j) (Or.inl (by omega))
      simp only [W', hc, ↓reduceIte]
      unfold pos at h
      linarith [le_max_left (t j - ∑ i ∈ hits u β S (p j) (t j), β i) 0]
    · have h := hbig j (by omega)
      simp only [W', hc, ↓reduceIte, Finset.sum_empty]
      linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) W' := by
    intro j _ k _ hjk
    rw [Function.onFun, Finset.disjoint_left]
    intro i hij hik
    simp only [W'] at hij hik
    split_ifs at hij hik with hcj hck
    · exact hshare i j k hjk (eq_singleton_of_card_le_one hcj hij)
        (eq_singleton_of_card_le_one hck hik)
    all_goals simp at hij hik
  have hsub : Finset.univ.biUnion W' ⊆ Finset.univ.filter (· ∉ S) := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := hi
    simp only [W'] at hj
    split_ifs at hj
    · simpa using (mem_hits.mp hj).1
    · simp at hj
  have htot : ∑ j, (t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j)) ≤ omitted β S := by
    calc _ ≤ ∑ j, ∑ i ∈ W' j, β i := Finset.sum_le_sum fun j _ => hloss j
      _ = ∑ i ∈ Finset.univ.biUnion W', β i := (Finset.sum_biUnion hdisj).symm
      _ ≤ omitted β S :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hb0 i
  have hv := packing_violation_proved hD hn u hu β hb0 hL S hSne e p t hp ht hA hdist hviol
  linarith

/-! ## One ball, one cut -/

theorem abs_inner_le_one {x y : Vec D} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |⟪x, y⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rwa [hx, hy, one_mul] at h

/-- §4.2: one ball, one cut: the piece on the side of the center. -/
theorem near_side_piece_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (_hb : ∀ i, 0 ≤ β i) (_hL : ∀ i, β i ≤ L) (p : Vec D) (hp : ‖p‖ = 1)
    (t : ℝ) (_ht : 0 < t) (_htL : t < L) (i : Fin n) :
    pos (min t (min (L - β i) ((t - β i + arcsin |⟪u i, p⟫|) / 2))) ≤
      pieceRadius u β {i} p t (extendW {i} fun _ => decide (0 ≤ ⟪u i, p⟫)) := by
  unfold pos
  apply max_le _ (pieceRadius_nonneg _ _ _ _ _ _)
  set ρ := min t (min (L - β i) ((t - β i + arcsin |⟪u i, p⟫|) / 2)) with hρdef
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · exact hρ0.trans (pieceRadius_nonneg _ _ _ _ _ _)
  have hρt : ρ ≤ t := min_le_left _ _
  have hρL : ρ ≤ L - β i := (min_le_right _ _).trans (min_le_left _ _)
  have hρX : ρ ≤ (t - β i + arcsin |⟪u i, p⟫|) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ho : oriented u (extendW {i} fun _ => decide (0 ≤ ⟪u i, p⟫)) i = sidePole u p i := by
    simp [oriented, extendW, sidePole]
  have hσ : ‖sidePole u p i‖ = 1 := sidePole_unit hu i
  have hθ : angle p (sidePole u p i) = L - arcsin |⟪u i, p⟫| := by
    rw [angle_eq_L_sub_arcsin hp hσ, inner_sidePole_center]
  have hcond : ∀ x, (ρ ≤ arcsin ⟪sidePole u p i, x⟫ - β i) →
      ∀ j ∈ ({i} : Finset (Fin n)),
        ρ ≤ arcsin ⟪oriented u (extendW {i} fun _ => decide (0 ≤ ⟪u i, p⟫)) j, x⟫ - β j := by
    intro x hx j hj
    rw [Finset.mem_singleton.mp hj, ho]
    exact hx
  have hθ0 : 0 ≤ angle p (sidePole u p i) := angle_nonneg _ _
  rcases le_or_gt (t - ρ) (angle p (sidePole u p i)) with hℓ | hℓ
  · -- move from `p` toward the pole by `ℓ = t - ρ`
    have hneg : ‖-sidePole u p i‖ = 1 := by rw [norm_neg, hσ]
    have hpn : angle p (-sidePole u p i) = π - angle p (sidePole u p i) := angle_neg_right _ _
    obtain ⟨z, hz, hzv, hza⟩ := extend_meridian (a := angle p (-sidePole u p i) + (t - ρ)) hD hp
      hneg (by linarith) (by rw [hpn]; linarith)
    rw [hpn] at hza hzv
    have hzc : ⟪sidePole u p i, z⟫ = cos (angle p (sidePole u p i) - (t - ρ)) := by
      have h1 : cos (π - angle p (sidePole u p i) + (t - ρ)) =
          -cos (angle p (sidePole u p i) - (t - ρ)) := by
        rw [show π - angle p (sidePole u p i) + (t - ρ) =
          π - (angle p (sidePole u p i) - (t - ρ)) by ring, Real.cos_pi_sub]
      rw [inner_neg_left, h1] at hzv
      linarith
    have hzang : angle z (sidePole u p i) = angle p (sidePole u p i) - (t - ρ) := by
      have h1 : angle z (sidePole u p i) = arccos ⟪sidePole u p i, z⟫ := by
        simp [angle, hz, hσ, real_inner_comm]
      rw [h1, hzc, Real.arccos_cos (by linarith) (by linarith [angle_le_pi p (sidePole u p i)])]
    have hzarc := angle_eq_L_sub_arcsin hz hσ
    have hzp : angle p z = t - ρ := by rw [hza]; ring
    apply le_pieceRadius hρ0 ⟨hz, by linarith⟩ (by linarith)
    apply hcond z
    linarith
  · -- the pole itself lies in the ball
    have hσin : sidePole u p i ∈ openCap p t := ⟨hσ, by linarith⟩
    apply le_pieceRadius hρ0 hσin (by linarith)
    apply hcond
    rw [real_inner_self_eq_norm_sq, hσ, one_pow, Real.arcsin_one]
    show ρ ≤ π / 2 - β i
    exact hρL

/-- A cut zone meets the ball, so the center latitude is below `t + β_i`. -/
theorem latitude_lt {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) {β : Fin n → ℝ}
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) {S : Finset (Fin n)} {p : Vec D} (hp : ‖p‖ = 1)
    {t : ℝ} {i : Fin n} (hi : i ∈ hits u β S p t) :
    arcsin |⟪u i, p⟫| < t + β i := by
  obtain ⟨-, y, ⟨hy1, hyz⟩, hyc⟩ := mem_hits.mp hi
  have hσ : ‖sidePole u p i‖ = 1 := sidePole_unit hu i
  have hθ : angle p (sidePole u p i) = L - arcsin |⟪u i, p⟫| := by
    rw [angle_eq_L_sub_arcsin hp hσ, inner_sidePole_center]
  have htri := angle_le_angle_add_angle y p (sidePole u p i)
  have hyp : angle y p < t := by rw [angle_comm]; exact hyc.2
  have hys := angle_eq_L_sub_arcsin hyc.1 hσ
  have hle : ⟪sidePole u p i, y⟫ ≤ sin (β i) := by
    have h1 := le_abs_self ⟪sidePole u p i, y⟫
    rw [abs_inner_sidePole] at h1
    linarith
  have harc : arcsin ⟪sidePole u p i, y⟫ ≤ β i := by
    have h2 := Real.monotone_arcsin hle
    rwa [Real.arcsin_sin (by linarith [hb i, Real.pi_pos])
      (by have := hL i; unfold L at this; linarith)] at h2
  linarith

theorem pieceRadius_le_pieceSum_single {u : Fin n → Vec D} {β : Fin n → ℝ} {i : Fin n}
    {p : Vec D} {t : ℝ} :
    pieceRadius u β {i} p t (extendW {i} fun _ => decide (0 ≤ ⟪u i, p⟫)) ≤
      pieceSum u β {i} p t :=
  Finset.single_le_sum (f := fun s : ({i} : Finset (Fin n)) → Bool =>
      pieceRadius u β {i} p t (extendW {i} s))
    (fun _ _ => pieceRadius_nonneg _ _ _ _ _ _) (Finset.mem_univ _)

/-- The two per-ball bounds of (11) for a ball whose sole cut is zone `i`. -/
theorem single_ball_loss (hD : 2 ≤ D) (hn : 1 ≤ n) {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    {β : Fin n → ℝ} (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) {e : Signs n} {p : Vec D} {t : ℝ} (hp : ‖p‖ = 1) (ht : 0 < t)
    (htL : t < L) (hA : openCap p t ⊆ parentCell u β S e) (hviol : ¬ componentBound u β)
    {i : Fin n} (hi : hits u β S p t = {i}) :
    t - pieceSum u β (hits u β S p t) p t ≤ β i ∧
      t - pieceSum u β (hits u β S p t) p t ≤ (t + β i - arcsin |⟪u i, p⟫|) / 2 := by
  have hb0 : ∀ i, 0 ≤ β i := fun i => (hb i).le
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : i ∈ hits u β S p t := by rw [hi]; exact Finset.mem_singleton_self i
  have hlat := latitude_lt hu hb0 hL hp hmem
  have hloss := lemma_4_1_loss_proved hD u hu β hb hL S hS e p hp t ht htL hA
    (Or.inl (by rw [hi]; simp))
  rw [hi, Finset.sum_singleton] at hloss
  have htot := single_le_total hD hn hu hb0 hL hSne hp ht htL hA
  have hlt := total_lt_of_violation hD hn hu hb0 hL hviol
  have hβle : β i ≤ ∑ j, β j := Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i)
  rw [hi] at htot ⊢
  have hnear := (near_side_piece_proved hD u hu β hb0 hL p hp t ht htL i).trans
    pieceRadius_le_pieceSum_single
  unfold pos at hnear hloss
  refine ⟨by linarith [le_max_left (t - β i) 0], ?_⟩
  have hR : pieceSum u β {i} p t < L - β i := by linarith
  have hmin := (le_max_left _ _).trans hnear
  rcases min_le_iff.mp hmin with h1 | h1
  · linarith
  · rcases min_le_iff.mp h1 with h2 | h2
    · linarith
    · linarith

theorem single_loss_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D) (t : Fin m → ℝ)
    (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (_hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (hviol : ¬ componentBound u β) (i : Fin n) (_hi : i ∉ S) :
    ∑ j ∈ Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i}),
        (t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j)) ≤
      min ((Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i})).card * β i)
        (((Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i})).card * β i +
          ∑ j ∈ Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i}),
            (t j - arcsin |⟪u i, p j⟫|)) / 2) := by
  have hball : ∀ j ∈ Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i}),
      t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j) ≤ β i ∧
      t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j) ≤
        (t j + β i - arcsin |⟪u i, p j⟫|) / 2 := by
    intro j hj
    exact single_ball_loss hD hn hu hb hL hS (hp j) (ht j).1 (ht j).2 (hA j) hviol
      (Finset.mem_filter.mp hj).2
  apply le_min
  · calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i}), β i :=
          Finset.sum_le_sum fun j hj => (hball j hj).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i}),
            (β i + (t j - arcsin |⟪u i, p j⟫|)) / 2 :=
          Finset.sum_le_sum fun j hj => by linarith [(hball j hj).2]
      _ = _ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

theorem hit_latitude_lt_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (t : ℝ) (ht : 0 < t)
    (htL : t < L) (hA : openCap p t ⊆ parentCell u β S e) (hviol : ¬ componentBound u β)
    (i : Fin n) (hi : hits u β S p t = {i}) :
    arcsin |⟪u i, p⟫| < L := by
  have hb0 : ∀ i, 0 ≤ β i := fun i => (hb i).le
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : i ∈ hits u β S p t := by rw [hi]; exact Finset.mem_singleton_self i
  have hlat := latitude_lt hu hb0 hL hp hmem
  by_contra hge
  push Not at hge
  have htot := single_le_total hD hn hu hb0 hL hSne hp ht htL hA
  have hlt := total_lt_of_violation hD hn hu hb0 hL hviol
  have hβle : β i ≤ ∑ j, β j := Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i)
  rw [hi] at htot
  have hnear := (near_side_piece_proved hD u hu β hb0 hL p hp t ht htL i).trans
    pieceRadius_le_pieceSum_single
  have hmin : L - β i ≤ min t (min (L - β i) ((t - β i + arcsin |⟪u i, p⟫|) / 2)) :=
    le_min (by linarith) (le_min le_rfl (by linarith))
  unfold pos at hnear
  have := hmin.trans ((le_max_left _ _).trans hnear)
  linarith

end TightFrameZones
