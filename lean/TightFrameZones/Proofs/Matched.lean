/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Averages
public import TightFrameZones.Proofs.Centers
public import TightFrameZones.Proofs.Pairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Theorem 5.1 and two nearly parallel pairs (Sections 5.2 and 5.3)

Both are proved from the row `moment_mean` (the class means of the quadratic forms), taken as a
hypothesis `hmm`: inside each class of prescribed edge products the mean of `|s|_S²` is `X_τ`, and
the means of `|a|_S²` and `|b|_S²` are `Y_τ` and `Z_τ`. Jensen's inequality for the convex `f` and
the Cauchy–Schwarz step then bound the class means of the radii in the basis bound (12). -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

theorem quad_eq_sum {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ K.mulVec x = ∑ i, ∑ j, K i j * x i * x j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The class sums of the quadratic form of `(s_i w_i)_i`, from the row `moment_mean`. -/
theorem class_quad_sum
    (hmm : ∀ {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (K : Matrix (Fin d) (Fin d) ℝ),
      K.transpose = K → ∀ (w : Fin d → ℝ),
      (∑ s ∈ Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
          signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1),
        ∑ i, ∑ j, K i j * (w i * signVec s i) * (w j * signVec s j)) /
        (Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
          signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1)).card =
        moment M τ K w)
    {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.transpose = K) (w : Fin d → ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s => edgeProducts M s = τ),
      (fun i => signVec s i * w i) ⬝ᵥ K.mulVec (fun i => signVec s i * w i) =
      (2 ^ d / 2 ^ M.edges.card) * moment M τ K w := by
  have h := hmm M τ K hK w
  rw [class_filter_eq, class_card, div_eq_iff (by positivity)] at h
  rw [mul_comm, ← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [quad_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gram_transpose {d : ℕ} (v : Fin d → Vec D) : (gram v).transpose = gram v := by
  ext i j
  simp only [gram, Matrix.transpose_apply, Matrix.of_apply, real_inner_comm]

theorem gram_inv_transpose {d : ℕ} (v : Fin d → Vec D) :
    ((gram v)⁻¹).transpose = (gram v)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gram_transpose]

/-- `⨆_k β_{S,k} = b_S`. -/
theorem iSup_sub_eq_maxWidth (β : Fin n → ℝ) (S : Finset (Fin n)) :
    (⨆ i, sub β S i) = maxWidth β S := by
  have hg : Function.Surjective
      (fun i : Fin S.card => (⟨S.orderEmbOfFin rfl i, S.orderEmbOfFin_mem rfl i⟩ : S)) := by
    rintro ⟨x, hx⟩
    have hr : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, Subtype.ext hi⟩
  unfold maxWidth sub iSup
  rw [← hg.range_comp (fun i : S => β i)]
  rfl

theorem signVec_ne_zero {d : ℕ} (s : Signs d) (i : Fin d) : signVec s i ≠ 0 := by
  unfold signVec
  split_ifs <;> norm_num

/-- A quadratic form of the inverse Gram matrix at a vector with a nonzero entry is positive. -/
theorem form_pos {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (w : Fin d → ℝ) (i : Fin d) (hw : w i ≠ 0) :
    0 < w ⬝ᵥ (gram v)⁻¹.mulVec w := by
  have h := (sensitive_steps_proved v hv hind (fun _ => 0) (fun _ => le_rfl)
    (fun _ => show (0 : ℝ) < L by unfold L; positivity) (fun _ => true)).1 w i
  exact Real.sqrt_pos.mp ((abs_pos.mpr hw).trans_le h)

/-- The uniform weights on a class of size `N`. -/
theorem uniform_sum_one {ι : Type*} (I : Finset ι) (N : ℝ) (hN : 0 < N)
    (hI : (I.card : ℝ) = N) : ∑ _k ∈ I, (1 / N) = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, hI]
  field_simp

/-- Jensen's step on one class with the uniform law. -/
theorem class_step_farc {ι : Type*} (I : Finset ι) (N : ℝ) (hN : 0 < N)
    (hI : (I.card : ℝ) = N) (r q : ι → ℝ) (b e X : ℝ) (hq : ∀ k ∈ I, 1 ≤ q k)
    (hr : ∀ k ∈ I, farc (q k) - b ≤ r k) (hX : ∑ k ∈ I, q k ≤ N * X) :
    pos (farc X - b - e) * N ≤ ∑ k ∈ I, pos (r k - e) := by
  have hw1 := uniform_sum_one I N hN hI
  have hX' : ∑ k ∈ I, 1 / N * q k ≤ X := by
    rw [← Finset.mul_sum, div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
    linarith
  have h := avg_pos_farc I (fun _ => 1 / N) (fun _ _ => by positivity) hw1 r q (fun _ => b)
    (fun _ => e) X hq hr hX'
  have hb' : ∑ _k ∈ I, 1 / N * b = b := by rw [← Finset.sum_mul, hw1, one_mul]
  have he' : ∑ _k ∈ I, 1 / N * e = e := by rw [← Finset.sum_mul, hw1, one_mul]
  have hp' : ∑ k ∈ I, 1 / N * pos (r k - e) = (∑ k ∈ I, pos (r k - e)) / N := by
    rw [← Finset.mul_sum]
    ring
  rw [hb', he', hp', le_div_iff₀ hN] at h
  exact h

/-- The Cauchy–Schwarz step on one class with the uniform law. -/
theorem class_step_ratio {ι : Type*} (I : Finset ι) (N : ℝ) (hN : 0 < N)
    (hI : (I.card : ℝ) = N) (r y z : ι → ℝ) (e Y Z : ℝ) (hy : ∀ k ∈ I, 0 < y k)
    (hz : ∀ k ∈ I, 0 < z k) (hr : ∀ k ∈ I, pos (1 - √(y k)) / √(z k) ≤ r k)
    (hY : ∑ k ∈ I, y k ≤ N * Y) (hZ : ∑ k ∈ I, z k ≤ N * Z) :
    pos (pos (1 - √Y) ^ 2 / √Z - e) * N ≤ ∑ k ∈ I, pos (r k - e) := by
  have hw1 := uniform_sum_one I N hN hI
  have hmean : ∀ x : ι → ℝ, ∀ X : ℝ, ∑ k ∈ I, x k ≤ N * X → ∑ k ∈ I, 1 / N * x k ≤ X := by
    intro x X hx
    rw [← Finset.mul_sum, div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
    linarith
  have h := avg_pos_ratio I (fun _ => 1 / N) (fun _ _ => by positivity) hw1 r
    (fun k => pos (1 - √(y k))) (fun k => √(z k)) y z (fun _ => e) Y Z
    (fun _ _ => le_max_right _ _)
    (fun k _ => max_le (by linarith [Real.sqrt_nonneg (y k)]) zero_le_one)
    (fun _ _ => le_max_left _ _) (fun k hk => Real.sqrt_pos.mpr (hz k hk)) (fun _ _ => le_rfl)
    (fun k hk => (hy k hk).le) (fun k hk => (hz k hk).le) hr (hmean y Y hY) (hmean z Z hZ)
  have he' : ∑ _k ∈ I, 1 / N * e = e := by rw [← Finset.sum_mul, hw1, one_mul]
  have hp' : ∑ k ∈ I, 1 / N * pos (r k - e) = (∑ k ∈ I, pos (r k - e)) / N := by
    rw [← Finset.mul_sum]
    ring
  rw [he', hp', le_div_iff₀ hN] at h
  exact h

/-- Theorem 5.1, from the row `moment_mean`. -/
theorem theorem_5_1_of
    (hmm : ∀ {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (K : Matrix (Fin d) (Fin d) ℝ),
      K.transpose = K → ∀ (w : Fin d → ℝ),
      (∑ s ∈ Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
          signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1),
        ∑ i, ∑ j, K i j * (w i * signVec s i) * (w j * signVec s j)) /
        (Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
          signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1)).card =
        moment M τ K w)
    (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (hind : LinearIndependent ℝ (sub u S)) (hcase : n - poleRank u ≤ 3 ∨ FirstFailure u β)
    (M : Matching S.card) :
    PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (gram (sub u S))⁻¹ 1) - maxWidth β S - omitted β S))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => sin (sub β S k))) ^ 2 /
          Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => cos (sub β S k)) -
            omitted β S))) := by
  have hd1 : 1 ≤ S.card := by omega
  let k0 : Fin S.card := ⟨0, hd1⟩
  have hv : ∀ i, ‖sub u S i‖ = 1 := fun i => hu _
  have hγ0 : ∀ i, 0 ≤ sub β S i := fun i => (hb _).le
  have hγL : ∀ i, sub β S i ≤ L := fun i => (hL _).le
  have hγL' : ∀ i, sub β S i < L := fun i => hL _
  have hγpos : 0 < sub β S k0 := hb _
  have hγk0 : sub β S k0 < π / 2 := hγL' k0
  have hbase := basis_bound_proved hD u hu β hb hL hd hnd S hS hind hcase
  have hK := gram_inv_transpose (sub u S)
  have hN : (0 : ℝ) < 2 ^ S.card / 2 ^ M.edges.card := by positivity
  constructor
  · have hP : ∀ τ, pos (farc (moment M τ (gram (sub u S))⁻¹ 1) - maxWidth β S - omitted β S) *
        (2 ^ S.card / 2 ^ M.edges.card) ≤
        ∑ s ∈ Finset.univ.filter (fun s => edgeProducts M s = τ),
          pos (radius (sub u S) (sub β S) s - omitted β S) := by
      intro τ
      have hq1 := class_quad_sum hmm M τ _ hK 1
      simp only [Pi.one_apply, mul_one] at hq1
      refine class_step_farc _ _ hN (class_card M τ) _ _ _ _ _ (fun s _ => ?_) (fun s _ => ?_)
        hq1.le
      · exact (simple_center_proved hD (sub u S) hv hind hd1 (sub β S) hγ0 hγL s).1
      · have h := (simple_center_proved hD (sub u S) hv hind hd1 (sub β S) hγ0 hγL s).2.2
        rw [iSup_sub_eq_maxWidth] at h
        exact (le_max_left _ _).trans h
    have h := avgTau_le_half_sum hd1 M
      (fun s => pos (radius (sub u S) (sub β S) s - omitted β S)) _ hP
    exact hbase.weaken (by linarith)
  · have hP : ∀ τ,
        pos (pos (1 - Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => sin (sub β S k))) ^ 2 /
          Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => cos (sub β S k)) - omitted β S) *
        (2 ^ S.card / 2 ^ M.edges.card) ≤
        ∑ s ∈ Finset.univ.filter (fun s => edgeProducts M s = τ),
          pos (radius (sub u S) (sub β S) s - omitted β S) := by
      intro τ
      have hY := class_quad_sum hmm M τ _ hK fun k => sin (sub β S k)
      have hZ := class_quad_sum hmm M τ _ hK fun k => cos (sub β S k)
      refine class_step_ratio _ _ hN (class_card M τ) _ _ _ _ _ _ (fun s _ => ?_)
        (fun s _ => ?_) (fun s _ => ?_) hY.le hZ.le
      · exact form_pos (sub u S) hv hind _ k0 (mul_ne_zero (signVec_ne_zero s k0)
          (Real.sin_pos_of_pos_of_lt_pi hγpos (by linarith [Real.pi_pos])).ne')
      · exact form_pos (sub u S) hv hind _ k0 (mul_ne_zero (signVec_ne_zero s k0)
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγk0⟩).ne')
      · exact sensitive_bound_proved hD (sub u S) hv hind hd1 (sub β S) hγ0 hγL' s
    have h := avgTau_le_half_sum hd1 M
      (fun s => pos (radius (sub u S) (sub β S) s - omitted β S)) _ hP
    exact hbase.weaken (by linarith)

/-- §5.3, from the row `moment_mean`. -/
theorem two_pairs_of
    (hmm : ∀ {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (K : Matrix (Fin d) (Fin d) ℝ),
      K.transpose = K → ∀ (w : Fin d → ℝ),
      (∑ s ∈ Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
          signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1),
        ∑ i, ∑ j, K i j * (w i * signVec s i) * (w j * signVec s j)) /
        (Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
          signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1)).card =
        moment M τ K w)
    (hD : 2 ≤ D) (u : Fin 5 → Vec D) (hu : ∀ i, ‖u i‖ = 1) (hd : poleRank u = 4)
    (α : ℝ) (hα : 0 < α) (hαL : α < L) (S : Finset (Fin 5)) (hS : S.card = 4)
    (hind : LinearIndependent ℝ (sub u S)) (M : Matching S.card) (hM : M.edges.card = 2)
    (Xs : ℝ) (hXs : ∃ τ, Xs = moment M τ (gram (sub u S))⁻¹ 1)
    (_hmin : ∀ τ, Xs ≤ moment M τ (gram (sub u S))⁻¹ 1) :
    PhiAtLeast u (common 5 α) (5 * α + 2 * pos (farc Xs - 2 * α)) ∧
      2 * farc Xs + α ≤ 5 * α + 2 * pos (farc Xs - 2 * α) ∧
      (¬ componentBound u (common 5 α) →
        α < π / 10 ∧ 1 / sin ((L - α) / 2) ^ 2 < Xs) ∧
      1 / sin ((L - α) / 2) ^ 2 = 2 / (1 - sin α) := by
  obtain ⟨τ₀, hτ₀⟩ := hXs
  have hLdef : L = π / 2 := rfl
  have hS0 : S.Nonempty := Finset.card_pos.mp (by omega)
  have h51 := (theorem_5_1_of hmm hD u hu (common 5 α) (fun _ => hα) (fun _ => hαL)
    (by rw [hd]; norm_num) (by rw [hd]; norm_num) S (by rw [hS, hd]) hind
    (Or.inl (by rw [hd]; norm_num)) M).1
  have hsumβ : ∑ i, common 5 α i = 5 * α := by
    show ∑ _i : Fin 5, α = 5 * α
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmaxw : maxWidth (common 5 α) S = α := by
    obtain ⟨x, hx⟩ := hS0
    have : Nonempty S := ⟨⟨x, hx⟩⟩
    simp only [maxWidth, common]
    exact ciSup_const
  have homit : omitted (common 5 α) S = α := by
    unfold omitted common
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : Finset.univ.filter (· ∉ S) = Sᶜ := by
      ext i
      simp
    rw [h1, Finset.card_compl, Fintype.card_fin, hS]
    norm_num
  have h8 : (2 : ℝ) ^ (S.card - 1) = 8 := by
    rw [hS]
    norm_num
  have h4 : (2 : ℝ) ^ M.edges.card = 4 := by
    rw [hM]
    norm_num
  have hpart1 : PhiAtLeast u (common 5 α) (5 * α + 2 * pos (farc Xs - 2 * α)) := by
    refine h51.weaken ?_
    rw [hsumβ, hmaxw, homit, h8]
    unfold avgTau
    rw [h4]
    have hsingle := Finset.single_le_sum
      (f := fun τ => pos (farc (moment M τ (gram (sub u S))⁻¹ 1) - α - α))
      (fun τ _ => le_max_right _ _) (Finset.mem_univ τ₀)
    have he : pos (farc (moment M τ₀ (gram (sub u S))⁻¹ 1) - α - α) =
        pos (farc Xs - 2 * α) := by
      rw [← hτ₀]
      congr 1
      ring
    rw [he] at hsingle
    linarith
  have hpart2 : 2 * farc Xs + α ≤ 5 * α + 2 * pos (farc Xs - 2 * α) := by
    have := le_max_left (farc Xs - 2 * α) 0
    unfold pos
    linarith
  -- `X_* ≥ 1`: it is the mean of `|s|_S² ≥ 1` over its class.
  have hX1 : 1 ≤ Xs := by
    have hd1 : 1 ≤ S.card := by omega
    have hq1 := class_quad_sum hmm M τ₀ _ (gram_inv_transpose (sub u S)) 1
    simp only [Pi.one_apply, mul_one] at hq1
    have hge : ((Finset.univ.filter (fun s => edgeProducts M s = τ₀)).card : ℝ) ≤
        2 ^ S.card / 2 ^ M.edges.card * moment M τ₀ (gram (sub u S))⁻¹ 1 := by
      rw [← hq1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum fun s _ => (simple_center_proved hD (sub u S) (fun _ => hu _) hind
        hd1 (fun _ => α) (fun _ => hα.le) (fun _ => hαL.le) s).1
    rw [class_card] at hge
    have hN : (0 : ℝ) < 2 ^ S.card / 2 ^ M.edges.card := by positivity
    rw [hτ₀]
    nlinarith
  refine ⟨hpart1, hpart2, fun hviol => ?_, ?_⟩
  · have hlt : 5 * α + 2 * pos (farc Xs - 2 * α) < L := by
      by_contra hge
      push Not at hge
      exact hviol (componentBound_of_phiAtLeast (hpart1.weaken hge))
    have hpos0 : 0 ≤ pos (farc Xs - 2 * α) := le_max_right _ _
    refine ⟨by rw [hLdef] at hlt; linarith, ?_⟩
    set θ := (L - α) / 2 with hθ
    have hθ0 : 0 < θ := by rw [hθ]; linarith
    have hθ1 : θ ≤ π / 2 := by rw [hθ, hLdef]; linarith [Real.pi_pos]
    have hsθ : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have hXpos : 0 < Xs := by linarith
    have hfarc : farc Xs < θ := by rw [hθ]; linarith
    rw [farc_eq hXpos] at hfarc
    have hy0 : 0 < 1 / √Xs := by positivity
    have hy1 : 1 / √Xs ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hXpos)]
      exact Real.one_le_sqrt.mpr hX1
    have hsin : 1 / √Xs < sin θ := by
      have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin _) hθ1
        hfarc
      rwa [Real.sin_arcsin (by linarith) hy1] at h
    have hsq : 1 / Xs < sin θ ^ 2 := by
      have h := pow_lt_pow_left₀ hsin hy0.le (two_ne_zero)
      rwa [div_pow, one_pow, Real.sq_sqrt hXpos.le] at h
    rw [div_lt_iff₀ (pow_pos hsθ 2), mul_comm]
    rw [div_lt_iff₀ hXpos] at hsq
    exact hsq
  · have h1 : cos (L - α) = sin α := by
      rw [hLdef]
      exact Real.cos_pi_div_two_sub α
    have h2 : cos (L - α) = 1 - 2 * sin ((L - α) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((L - α) / 2)
      rw [show 2 * ((L - α) / 2) = L - α by ring, Real.cos_sq'] at h
      linarith
    have h3 : sin ((L - α) / 2) ^ 2 = (1 - sin α) / 2 := by linarith
    rw [h3, one_div_div]

/-- Theorem 5.1. -/
theorem theorem_5_1_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (hind : LinearIndependent ℝ (sub u S)) (hcase : n - poleRank u ≤ 3 ∨ FirstFailure u β)
    (M : Matching S.card) :
    PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (gram (sub u S))⁻¹ 1) - maxWidth β S - omitted β S))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => sin (sub β S k))) ^ 2 /
          Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => cos (sub β S k)) -
            omitted β S))) :=
  theorem_5_1_of moment_mean_proved hD u hu β hb hL hd hnd S hS hind hcase M

/-- §5.3: two nearly parallel pairs. -/
theorem two_pairs_proved (hD : 2 ≤ D) (u : Fin 5 → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hd : poleRank u = 4)
    (α : ℝ) (hα : 0 < α) (hαL : α < L) (S : Finset (Fin 5)) (hS : S.card = 4)
    (hind : LinearIndependent ℝ (sub u S)) (M : Matching S.card) (hM : M.edges.card = 2)
    (Xs : ℝ) (hXs : ∃ τ, Xs = moment M τ (gram (sub u S))⁻¹ 1)
    (_hmin : ∀ τ, Xs ≤ moment M τ (gram (sub u S))⁻¹ 1) :
    PhiAtLeast u (common 5 α) (5 * α + 2 * pos (farc Xs - 2 * α)) ∧
      2 * farc Xs + α ≤ 5 * α + 2 * pos (farc Xs - 2 * α) ∧
      (¬ componentBound u (common 5 α) →
        α < π / 10 ∧ 1 / sin ((L - α) / 2) ^ 2 < Xs) ∧
      1 / sin ((L - α) / 2) ^ 2 = 2 / (1 - sin α) :=
  two_pairs_of moment_mean_proved hD u hu hd α hα hαL S hS hind M hM Xs hXs _hmin

end TightFrameZones
