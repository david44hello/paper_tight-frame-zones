/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Matched
public import TightFrameZones.Proofs.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Theorem 6.2 and equation (24): averaging over bases

Volume sampling chooses a basis `S` of the spanning subfamily `R` with probability `p_S`,
independently of uniform signs on `R`. For each basis the bound (12) holds with the signs on `R`
restricted to `S`, and these restrictions are uniform. Averaging over the basis and over the signs
in each class of prescribed edge products, Lemma 6.1 and the class means of the row `moment_mean`
bound the mean quadratic forms by the moments of `K_R`; Jensen's inequality and the
Cauchy–Schwarz step then give (22) and (23). The mean omitted width is `ē` by the omission
probabilities. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- `PhiAtLeast` is preserved by averaging the bounds with weights summing to one. -/
theorem PhiAtLeast.of_average {ι : Type*} {u : Fin n → Vec D} {β : Fin n → ℝ} (I : Finset ι)
    (p Q : ι → ℝ) (B : ℝ) (hp : ∀ k ∈ I, 0 ≤ p k) (hp1 : ∑ k ∈ I, p k = 1)
    (h : ∀ k ∈ I, PhiAtLeast u β (B + Q k)) : PhiAtLeast u β (B + ∑ k ∈ I, p k * Q k) := by
  obtain ⟨k0, hk0⟩ : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI
    rw [hI, Finset.sum_empty] at hp1
    exact zero_ne_one hp1
  refine ⟨(h k0 hk0).1, fun C hC => ?_⟩
  have hle : ∑ k ∈ I, p k * (B + Q k) ≤
      ∑ k ∈ I, p k * ((∑ i, β i) + (∑ K ∈ C, inradius K) / 2) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ((h k hk).2 C hC) (hp k hk)
  rw [← Finset.sum_mul, hp1, one_mul] at hle
  have hsplit : ∑ k ∈ I, p k * (B + Q k) = B + ∑ k ∈ I, p k * Q k := by
    rw [Finset.sum_congr rfl fun k _ => mul_add (p k) B (Q k), Finset.sum_add_distrib,
      ← Finset.sum_mul, hp1, one_mul]
  linarith

/-! ## Sums over a class of signs times a law on bases -/

theorem joint_sum {α κ : Type*} (C : Finset α) (B : Finset κ) (p : κ → ℝ) (N : ℝ)
    (f : α → κ → ℝ) :
    ∑ x ∈ C ×ˢ B, p x.2 / N * f x.1 x.2 = (∑ s ∈ C, ∑ S ∈ B, p S * f s S) / N := by
  rw [Finset.sum_product, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem joint_sum_const {α κ : Type*} (C : Finset α) (B : Finset κ) (p : κ → ℝ) (N : ℝ)
    (hN : N ≠ 0) (hC : (C.card : ℝ) = N) (g : κ → ℝ) :
    ∑ x ∈ C ×ˢ B, p x.2 / N * g x.2 = ∑ S ∈ B, p S * g S := by
  rw [joint_sum C B p N (fun _ S => g S), Finset.sum_const, nsmul_eq_mul, hC,
    mul_div_cancel_left₀ _ hN]

theorem joint_weight {α κ : Type*} (C : Finset α) (B : Finset κ) (p : κ → ℝ) (N : ℝ)
    (hN : N ≠ 0) (hC : (C.card : ℝ) = N) (hB : ∑ S ∈ B, p S = 1) :
    ∑ x ∈ C ×ˢ B, p x.2 / N = 1 := by
  have h := joint_sum_const C B p N hN hC (fun _ => 1)
  simp only [mul_one] at h
  rw [h, hB]

/-! ## Symmetry of `F` and `K_R`; `f` everywhere -/

theorem frameMatrix_transpose {m : ℕ} (V : Fin m → Vec D) :
    (frameMatrix V).transpose = frameMatrix V := by
  rw [frameMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem kernelK_transpose {m : ℕ} (V : Fin m → Vec D) : (kernelK V).transpose = kernelK V := by
  have hF : ((frameMatrix V)⁻¹).transpose = (frameMatrix V)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, frameMatrix_transpose]
  simp only [kernelK, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose, hF, Matrix.mul_assoc]

/-- `f(t) = arcsin (1/√t)` for every real `t` (both sides vanish for `t ≤ 0`). -/
theorem farc_eq_all (t : ℝ) : farc t = arcsin (1 / √t) := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h1 : √t = 0 := Real.sqrt_eq_zero'.mpr ht.le
    have h2 : cos (-(1 / 2 : ℝ) * π) = 0 := by
      rw [show -(1 / 2 : ℝ) * π = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    rw [farc, h1, div_zero, Real.rpow_def_of_neg ht, h2, mul_zero]
  · subst ht
    rw [farc, Real.sqrt_zero, div_zero, Real.zero_rpow (by norm_num)]
  · exact farc_eq ht

/-! ## Bases listed through `R` -/

/-- `e_S = ∑_{i ∉ R} β_i + ∑_{k ∈ R \ S} β_k` for a subset `S` of the indices of `R`. -/
def omitR (β : Fin n → ℝ) (R : Finset (Fin n)) (S : Finset (Fin R.card)) : ℝ :=
  omitted β R + ∑ k ∈ Finset.univ.filter (· ∉ S), sub β R k

/-- `[r_{s|S}(S) - e_S]_+` for signs `s` on `R`. -/
def basisPos (u : Fin n → Vec D) (β : Fin n → ℝ) (R : Finset (Fin n))
    (S : Finset (Fin R.card)) (s : Signs R.card) : ℝ :=
  pos (radius (sub (sub u R) S) (sub (sub β R) S) (fun k => s (S.orderEmbOfFin rfl k)) -
    omitR β R S)

/-- `|x_S|_S² = x_S^T G_S⁻¹ x_S`. -/
def subForm {m : ℕ} (V : Fin m → Vec D) (x : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)

/-- The `d`-subsets of positive volume-sampling probability. -/
def bases {m : ℕ} (V : Fin m → Vec D) : Finset (Finset (Fin m)) :=
  (Finset.powersetCard D (Finset.univ : Finset (Fin m))).filter fun S => 0 < volProb V S

/-- The unlisted zones of a basis listed through `R` have total width `e_S`. -/
theorem omitted_list_le (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (R : Finset (Fin n))
    (S : Finset (Fin R.card)) :
    ∑ i ∈ Finset.univ.filter (· ∉ Finset.univ.image
      (fun k => R.orderEmbOfFin rfl (S.orderEmbOfFin rfl k))), β i ≤ omitR β R S := by
  have hsub : Finset.univ.filter (· ∉ Finset.univ.image
      (fun k => R.orderEmbOfFin rfl (S.orderEmbOfFin rfl k))) ⊆
      Finset.univ.filter (· ∉ R) ∪
        (Finset.univ.filter (· ∉ S)).map (R.orderEmbOfFin rfl).toEmbedding := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      at hi
    rw [Finset.mem_union]
    by_cases hiR : i ∈ R
    · right
      have hr : i ∈ Set.range (R.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hiR
      obtain ⟨k, rfl⟩ := hr
      rw [Finset.mem_map]
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hkS
      have hk : k ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hkS
      obtain ⟨j, rfl⟩ := hk
      exact hi j rfl
    · left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiR
  have hdisj : Disjoint (Finset.univ.filter (· ∉ R))
      ((Finset.univ.filter (· ∉ S)).map (R.orderEmbOfFin rfl).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi2
    exact hi1 (R.orderEmbOfFin_mem rfl k)
  calc _ ≤ ∑ i ∈ Finset.univ.filter (· ∉ R) ∪
          (Finset.univ.filter (· ∉ S)).map (R.orderEmbOfFin rfl).toEmbedding, β i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hb i
    _ = omitR β R S := by
        rw [Finset.sum_union hdisj, Finset.sum_map]
        rfl

/-- Equation (12) for a basis `S` listed through `R`, written with uniform signs on `R`. -/
theorem basis_listed (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hcase : n - D ≤ 3 ∨ FirstFailure u β)
    (R : Finset (Fin n)) (S : Finset (Fin R.card)) (hS : S.card = D) :
    PhiAtLeast u β ((∑ i, β i) +
      2 ^ (D - 1) / 2 ^ R.card * ∑ s : Signs R.card, basisPos u β R S s) := by
  have h : PhiAtLeast u β ((∑ i, β i) + (∑ t : Signs S.card,
      pos (radius (sub (sub u R) S) (sub (sub β R) S) t - omitR β R S)) / 2) :=
    basis_core hD u hu β hb hL (fun k => R.orderEmbOfFin rfl (S.orderEmbOfFin rfl k))
      ((R.orderEmbOfFin rfl).injective.comp (S.orderEmbOfFin rfl).injective) (by omega)
      (by rw [hS]; exact hcase) (omitR β R S) (omitted_list_le β (fun i => (hb i).le) R S)
  refine h.weaken (le_of_eq ?_)
  have hres := sum_restrict (S.orderEmbOfFin rfl).injective
    (fun t => pos (radius (sub (sub u R) S) (sub (sub β R) S) t - omitR β R S))
  have h2D : (2 : ℝ) ^ S.card = 2 ^ (D - 1) * 2 := by
    rw [hS, ← pow_succ]
    congr 1
    omega
  rw [hres, h2D]
  unfold basisPos
  ring

theorem pos_one_sub_sqrt_le (y : ℝ) : pos (1 - √y) ≤ 1 :=
  max_le (by linarith [Real.sqrt_nonneg y]) zero_le_one

theorem sin_sub_ne_zero (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L)
    (R : Finset (Fin n)) (k : Fin R.card) : sin (sub β R k) ≠ 0 := by
  have h0 : 0 < sub β R k := hb _
  have h1 : sub β R k < π / 2 := hL _
  exact (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'

theorem cos_sub_ne_zero (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L)
    (R : Finset (Fin n)) (k : Fin R.card) : cos (sub β R k) ≠ 0 := by
  have h0 : 0 < sub β R k := hb _
  have h1 : sub β R k < π / 2 := hL _
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩).ne'

/-- Theorem 6.2. -/
theorem theorem_6_2_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (_hnd : D < n)
    (_hspan : Submodule.span ℝ (Set.range u) = ⊤) (hcase : n - D ≤ 3 ∨ FirstFailure u β)
    (R : Finset (Fin n)) (hR : Submodule.span ℝ (Set.range (sub u R)) = ⊤)
    (M : Matching R.card) :
    PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (kernelK (sub u R)) 1) -
          (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
            volProb (sub u R) S * maxWidth (sub β R) S) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (kernelK (sub u R)) fun k => sin (sub β R k))) ^ 2 /
            Real.sqrt (moment M τ (kernelK (sub u R)) fun k => cos (sub β R k)) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))) := by
  have hvs := volume_sampling_probs_proved (sub u R) hR
  have h61 := lemma_6_1_proved (sub u R) hR
  have hom := omission_probability_proved (sub u R) hR
  have hK := kernelK_transpose (sub u R)
  -- The law on bases.
  have hBsub : bases (sub u R) ⊆ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)) :=
    Finset.filter_subset _ _
  have hBmem : ∀ S ∈ bases (sub u R), S.card = D ∧ LinearIndependent ℝ (sub (sub u R) S) := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
    exact ⟨(Finset.mem_powersetCard.mp hS1).2, ((hvs.2 S hS1).2).mp hS2⟩
  have hBp : ∀ S ∈ bases (sub u R), 0 ≤ volProb (sub u R) S :=
    fun S hS => (Finset.mem_filter.mp hS).2.le
  have hsumB : ∀ g : Finset (Fin R.card) → ℝ,
      ∑ S ∈ bases (sub u R), volProb (sub u R) S * g S =
        ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
          volProb (sub u R) S * g S := by
    intro g
    refine Finset.sum_subset hBsub fun S hS hnot => ?_
    have h0 := (hvs.2 S hS).1
    have hn : ¬ 0 < volProb (sub u R) S := fun h => hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
    rw [le_antisymm (not_lt.mp hn) h0, zero_mul]
  have hB1 : ∑ S ∈ bases (sub u R), volProb (sub u R) S = 1 := by
    have h := hsumB fun _ => 1
    simp only [mul_one] at h
    rw [h]
    exact hvs.1
  have hm1 : 1 ≤ R.card := by
    obtain ⟨S₀, hS₀⟩ : (bases (sub u R)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty] at hB1
      exact zero_ne_one hB1
    have h1 := (hBmem S₀ hS₀).1
    have h2 : S₀.card ≤ R.card := by simpa using Finset.card_le_univ S₀
    omega
  -- The mean omitted width.
  have hebar : ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
      volProb (sub u R) S * omitR β R S =
      omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
        (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k := by
    unfold omitR
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, hvs.1, one_mul]
    congr 1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (hom k).2, ← (hom k).1, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  -- Averaging (12) over the law on bases and the classes of signs.
  have key : ∀ P : (M.edges → Bool) → ℝ,
      (∀ τ, P τ * (2 ^ R.card / 2 ^ M.edges.card) ≤
        ∑ s ∈ Finset.univ.filter (fun s => edgeProducts M s = τ),
          ∑ S ∈ bases (sub u R), volProb (sub u R) S * basisPos u β R S s) →
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M P) := by
    intro P hP
    have havg := avgTau_le_half_sum hm1 M
      (fun s => ∑ S ∈ bases (sub u R), volProb (sub u R) S * basisPos u β R S s) P hP
    have hphi := PhiAtLeast.of_average (bases (sub u R)) (fun S => volProb (sub u R) S)
      (fun S => 2 ^ (D - 1) / 2 ^ R.card * ∑ s : Signs R.card, basisPos u β R S s)
      (∑ i, β i) hBp hB1 fun S hS => basis_listed hD u hu β hb hL hcase R S (hBmem S hS).1
    refine hphi.weaken ?_
    have hswap : ∑ S ∈ bases (sub u R), volProb (sub u R) S *
        (2 ^ (D - 1) / 2 ^ R.card * ∑ s : Signs R.card, basisPos u β R S s) =
        2 ^ (D - 1) / 2 ^ R.card * ∑ s : Signs R.card,
          ∑ S ∈ bases (sub u R), volProb (sub u R) S * basisPos u β R S s := by
      calc ∑ S ∈ bases (sub u R), volProb (sub u R) S *
            (2 ^ (D - 1) / 2 ^ R.card * ∑ s : Signs R.card, basisPos u β R S s)
          = ∑ S ∈ bases (sub u R), ∑ s : Signs R.card,
              2 ^ (D - 1) / 2 ^ R.card * (volProb (sub u R) S * basisPos u β R S s) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : Signs R.card, ∑ S ∈ bases (sub u R),
              2 ^ (D - 1) / 2 ^ R.card * (volProb (sub u R) S * basisPos u β R S s) :=
            Finset.sum_comm
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    rw [hswap]
    have hc : 0 ≤ (2 : ℝ) ^ (D - 1) / 2 ^ R.card := by positivity
    have h2m : (2 : ℝ) ^ R.card = 2 ^ (R.card - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have hmul := mul_le_mul_of_nonneg_left havg hc
    have hid : (2 : ℝ) ^ (D - 1) / 2 ^ R.card * (2 ^ (R.card - 1) * avgTau M P) =
        2 ^ (D - 1) * avgTau M P / 2 := by
      rw [h2m]
      field_simp
    have hid2 : (2 : ℝ) ^ (D - 1) / 2 ^ R.card *
        ((∑ s : Signs R.card, ∑ S ∈ bases (sub u R),
          volProb (sub u R) S * basisPos u β R S s) / 2) =
        (2 ^ (D - 1) / 2 ^ R.card * ∑ s : Signs R.card, ∑ S ∈ bases (sub u R),
          volProb (sub u R) S * basisPos u β R S s) / 2 := by ring
    rw [hid, hid2] at hmul
    linarith
  constructor
  · -- (22): Jensen's step on each class.
    refine key _ fun τ => ?_
    beta_reduce
    have hCN := class_card M τ
    have hq1 := class_quad_sum moment_mean_proved M τ _ hK 1
    simp only [Pi.one_apply, mul_one] at hq1
    set N : ℝ := 2 ^ R.card / 2 ^ M.edges.card with hNdef
    set C := Finset.univ.filter (fun s => edgeProducts M s = τ) with hCdef
    have hNp : 0 < N := by positivity
    have hw : ∀ x ∈ C ×ˢ bases (sub u R), 0 ≤ volProb (sub u R) x.2 / N :=
      fun x hx => div_nonneg (hBp x.2 (Finset.mem_product.mp hx).2) hNp.le
    have hw1 := joint_weight C (bases (sub u R)) (fun S => volProb (sub u R) S) N hNp.ne' hCN hB1
    have hq : ∀ x ∈ C ×ˢ bases (sub u R), 1 ≤ subForm (sub u R) (signVec x.1) x.2 := by
      intro x hx
      obtain ⟨hcard, hind⟩ := hBmem x.2 (Finset.mem_product.mp hx).2
      exact (simple_center_proved hD (sub (sub u R) x.2) (fun _ => hu _) hind (by omega)
        (sub (sub β R) x.2) (fun _ => (hb _).le) (fun _ => (hL _).le)
        (fun k => x.1 (x.2.orderEmbOfFin rfl k))).1
    have hr : ∀ x ∈ C ×ˢ bases (sub u R),
        farc (subForm (sub u R) (signVec x.1) x.2) - maxWidth (sub β R) x.2 ≤
        radius (sub (sub u R) x.2) (sub (sub β R) x.2)
          (fun k => x.1 (x.2.orderEmbOfFin rfl k)) := by
      intro x hx
      obtain ⟨hcard, hind⟩ := hBmem x.2 (Finset.mem_product.mp hx).2
      have h := (simple_center_proved hD (sub (sub u R) x.2) (fun _ => hu _) hind (by omega)
        (sub (sub β R) x.2) (fun _ => (hb _).le) (fun _ => (hL _).le)
        (fun k => x.1 (x.2.orderEmbOfFin rfl k))).2.2
      rw [iSup_sub_eq_maxWidth] at h
      exact (le_max_left _ _).trans h
    have hX : ∑ x ∈ C ×ˢ bases (sub u R), volProb (sub u R) x.2 / N *
        subForm (sub u R) (signVec x.1) x.2 ≤ moment M τ (kernelK (sub u R)) 1 := by
      rw [joint_sum C (bases (sub u R)) (fun S => volProb (sub u R) S) N
        (fun s S => subForm (sub u R) (signVec s) S), div_le_iff₀ hNp]
      have hin : ∀ s ∈ C, ∑ S ∈ bases (sub u R), volProb (sub u R) S *
          subForm (sub u R) (signVec s) S ≤
          signVec s ⬝ᵥ (kernelK (sub u R)).mulVec (signVec s) := by
        intro s _
        rw [hsumB]
        exact h61.1 (signVec s)
      calc _ ≤ ∑ s ∈ C, signVec s ⬝ᵥ (kernelK (sub u R)).mulVec (signVec s) :=
            Finset.sum_le_sum hin
        _ = N * moment M τ (kernelK (sub u R)) 1 := hq1
        _ = moment M τ (kernelK (sub u R)) 1 * N := mul_comm _ _
    have h := avg_pos_farc (C ×ˢ bases (sub u R)) (fun x => volProb (sub u R) x.2 / N) hw hw1
      (fun x => radius (sub (sub u R) x.2) (sub (sub β R) x.2)
        (fun k => x.1 (x.2.orderEmbOfFin rfl k)))
      (fun x => subForm (sub u R) (signVec x.1) x.2)
      (fun x => maxWidth (sub β R) x.2) (fun x => omitR β R x.2)
      (moment M τ (kernelK (sub u R)) 1) hq hr hX
    have hb' := joint_sum_const C (bases (sub u R)) (fun S => volProb (sub u R) S) N hNp.ne'
      hCN (fun S => maxWidth (sub β R) S)
    have he' := joint_sum_const C (bases (sub u R)) (fun S => volProb (sub u R) S) N hNp.ne'
      hCN (fun S => omitR β R S)
    have hp' := joint_sum C (bases (sub u R)) (fun S => volProb (sub u R) S) N
      (fun s S => basisPos u β R S s)
    rw [hb', he', hsumB, hsumB, hebar] at h
    have hfin := h.trans (le_of_eq hp')
    rw [le_div_iff₀ hNp] at hfin
    exact hfin
  · -- (23): the Cauchy–Schwarz step on each class.
    refine key _ fun τ => ?_
    beta_reduce
    have hCN := class_card M τ
    have hY := class_quad_sum moment_mean_proved M τ _ hK fun k => sin (sub β R k)
    have hZ := class_quad_sum moment_mean_proved M τ _ hK fun k => cos (sub β R k)
    set N : ℝ := 2 ^ R.card / 2 ^ M.edges.card with hNdef
    set C := Finset.univ.filter (fun s => edgeProducts M s = τ) with hCdef
    have hNp : 0 < N := by positivity
    have hw : ∀ x ∈ C ×ˢ bases (sub u R), 0 ≤ volProb (sub u R) x.2 / N :=
      fun x hx => div_nonneg (hBp x.2 (Finset.mem_product.mp hx).2) hNp.le
    have hw1 := joint_weight C (bases (sub u R)) (fun S => volProb (sub u R) S) N hNp.ne' hCN hB1
    have hform : ∀ x ∈ C ×ˢ bases (sub u R), ∀ f : ℝ → ℝ, (∀ k, f (sub β R k) ≠ 0) →
        0 < subForm (sub u R) (fun k => signVec x.1 k * f (sub β R k)) x.2 := by
      intro x hx f hf
      obtain ⟨hcard, hind⟩ := hBmem x.2 (Finset.mem_product.mp hx).2
      exact form_pos (sub (sub u R) x.2) (fun _ => hu _) hind _ ⟨0, by omega⟩
        (mul_ne_zero (signVec_ne_zero _ _) (hf _))
    have hsin := sin_sub_ne_zero β hb hL R
    have hcos := cos_sub_ne_zero β hb hL R
    have hr : ∀ x ∈ C ×ˢ bases (sub u R),
        pos (1 - √(subForm (sub u R) (fun k => signVec x.1 k * sin (sub β R k)) x.2)) /
          √(subForm (sub u R) (fun k => signVec x.1 k * cos (sub β R k)) x.2) ≤
        radius (sub (sub u R) x.2) (sub (sub β R) x.2)
          (fun k => x.1 (x.2.orderEmbOfFin rfl k)) := by
      intro x hx
      obtain ⟨hcard, hind⟩ := hBmem x.2 (Finset.mem_product.mp hx).2
      exact sensitive_bound_proved hD (sub (sub u R) x.2) (fun _ => hu _) hind (by omega)
        (sub (sub β R) x.2) (fun _ => (hb _).le) (fun _ => hL _)
        (fun k => x.1 (x.2.orderEmbOfFin rfl k))
    have hmeans : ∀ f : ℝ → ℝ, ∑ s ∈ C,
        (fun i => signVec s i * f (sub β R i)) ⬝ᵥ (kernelK (sub u R)).mulVec
          (fun i => signVec s i * f (sub β R i)) = N * moment M τ (kernelK (sub u R))
            (fun k => f (sub β R k)) →
        ∑ x ∈ C ×ˢ bases (sub u R), volProb (sub u R) x.2 / N *
          subForm (sub u R) (fun k => signVec x.1 k * f (sub β R k)) x.2 ≤
          moment M τ (kernelK (sub u R)) (fun k => f (sub β R k)) := by
      intro f hf
      rw [joint_sum C (bases (sub u R)) (fun S => volProb (sub u R) S) N
        (fun s S => subForm (sub u R) (fun k => signVec s k * f (sub β R k)) S),
        div_le_iff₀ hNp]
      have hin : ∀ s ∈ C, ∑ S ∈ bases (sub u R), volProb (sub u R) S *
          subForm (sub u R) (fun k => signVec s k * f (sub β R k)) S ≤
          (fun i => signVec s i * f (sub β R i)) ⬝ᵥ (kernelK (sub u R)).mulVec
            (fun i => signVec s i * f (sub β R i)) := by
        intro s _
        rw [hsumB]
        exact h61.1 _
      calc _ ≤ _ := Finset.sum_le_sum hin
        _ = N * moment M τ (kernelK (sub u R)) (fun k => f (sub β R k)) := hf
        _ = _ := mul_comm _ _
    have h := avg_pos_ratio (C ×ˢ bases (sub u R)) (fun x => volProb (sub u R) x.2 / N) hw hw1
      (fun x => radius (sub (sub u R) x.2) (sub (sub β R) x.2)
        (fun k => x.1 (x.2.orderEmbOfFin rfl k)))
      (fun x => pos (1 - √(subForm (sub u R) (fun k => signVec x.1 k * sin (sub β R k)) x.2)))
      (fun x => √(subForm (sub u R) (fun k => signVec x.1 k * cos (sub β R k)) x.2))
      (fun x => subForm (sub u R) (fun k => signVec x.1 k * sin (sub β R k)) x.2)
      (fun x => subForm (sub u R) (fun k => signVec x.1 k * cos (sub β R k)) x.2)
      (fun x => omitR β R x.2)
      (moment M τ (kernelK (sub u R)) fun k => sin (sub β R k))
      (moment M τ (kernelK (sub u R)) fun k => cos (sub β R k))
      (fun _ _ => le_max_right _ _) (fun _ _ => pos_one_sub_sqrt_le _)
      (fun _ _ => le_max_left _ _)
      (fun x hx => Real.sqrt_pos.mpr (hform x hx cos hcos)) (fun _ _ => le_rfl)
      (fun x hx => (hform x hx sin hsin).le) (fun x hx => (hform x hx cos hcos).le) hr
      (hmeans sin hY) (hmeans cos hZ)
    have he' := joint_sum_const C (bases (sub u R)) (fun S => volProb (sub u R) S) N hNp.ne'
      hCN (fun S => omitR β R S)
    have hp' := joint_sum C (bases (sub u R)) (fun S => volProb (sub u R) S) N
      (fun s S => basisPos u β R S s)
    rw [he', hsumB, hebar] at h
    have hfin := h.trans (le_of_eq hp')
    rw [le_div_iff₀ hNp] at hfin
    exact hfin

/-- Equation (24): the full frame, the empty matching and a common half-width. -/
theorem plain_bound_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hnd : D < n) (α : ℝ) (hα : 0 < α)
    (hαL : α < L) (hcase : n - D ≤ 3 ∨ FirstFailure u (common n α)) :
    PhiAtLeast u (common n α) (n * α + 2 ^ (D - 1) *
      pos (arcsin (1 / Real.sqrt ((((n : ℝ) - D) + 1) * (frameMatrix u)⁻¹.trace)) -
        (((n : ℝ) - D) + 1) * α)) := by
  set R : Finset (Fin n) := Finset.univ with hRdef
  have hbij : Function.Bijective (R.orderEmbOfFin rfl) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨(R.orderEmbOfFin rfl).injective, by simp [hRdef]⟩
  have hR : Submodule.span ℝ (Set.range (sub u R)) = ⊤ := by
    have hrange : Set.range (sub u R) = Set.range u := hbij.surjective.range_comp u
    rw [hrange]
    exact hspan
  have hRcard : (R.card : ℝ) = n := by simp [hRdef]
  have hDm : D ≤ R.card := by simp [hRdef]; omega
  have hframe : frameMatrix (sub u R) = frameMatrix u := by
    ext a b
    simp only [frameMatrix, poleMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, sub]
    exact (Equiv.ofBijective _ hbij).sum_comp (fun i => u i a * u i b)
  have hvs := volume_sampling_probs_proved (sub u R) hR
  have h61 := lemma_6_1_proved (sub u R) hR
  have hom := omission_probability_proved (sub u R) hR
  let M0 := Matching.empty R.card
  have hE : IsEmpty M0.edges := ⟨fun e => Finset.notMem_empty _ e.2⟩
  have h62 := (theorem_6_2_proved hD u hu (common n α) (fun _ => hα) (fun _ => hαL) hnd hspan
    hcase R hR M0).1
  refine h62.weaken (le_of_eq ?_)
  -- the pieces of the bound
  have hsum : ∑ i, common n α i = n * α := by
    show ∑ _i : Fin n, α = n * α
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have havg : ∀ f : (M0.edges → Bool) → ℝ, avgTau M0 f = f (fun e => isEmptyElim e) := by
    intro f
    unfold avgTau
    rw [Fintype.sum_subsingleton f (fun e => isEmptyElim e)]
    have h0 : M0.edges.card = 0 := Finset.card_empty
    rw [h0, pow_zero, div_one]
  have hmom : ∀ τ : M0.edges → Bool, moment M0 τ (kernelK (sub u R)) 1 =
      (kernelK (sub u R)).trace := by
    intro τ
    simp [moment, Matrix.trace]
  have htr : (kernelK (sub u R)).trace = (((n : ℝ) - D) + 1) * (frameMatrix u)⁻¹.trace := by
    rw [h61.2.2, hRcard, hframe]
  have hbbar : ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
      volProb (sub u R) S * maxWidth (sub (common n α) R) S = α := by
    have h : ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
        volProb (sub u R) S * maxWidth (sub (common n α) R) S = volProb (sub u R) S * α := by
      intro S hS
      have hcard := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
      have : Nonempty S := ⟨⟨x, hx⟩⟩
      congr 1
      show (⨆ _ : S, α) = α
      exact ciSup_const
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, hvs.1, one_mul]
  have hsumdot : ∑ k : Fin R.card, (1 - (fun l => sub u R k l) ⬝ᵥ
      (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) = (n : ℝ) - D := by
    have h1 : ∀ k : Fin R.card, (1 - (fun l => sub u R k l) ⬝ᵥ
        (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) =
        ∑ S ∈ (Finset.powersetCard D (Finset.univ : Finset (Fin R.card))).filter (k ∉ ·),
          volProb (sub u R) S := fun k => ((hom k).1.trans (hom k).2).symm
    rw [Finset.sum_congr rfl fun k _ => h1 k]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
        ∑ k : Fin R.card, (if k ∉ S then volProb (sub u R) S else 0) =
          volProb (sub u R) S * ((n : ℝ) - D) := by
      intro S hS
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (· ∉ S)).card = R.card - D := by
        have : Finset.univ.filter (· ∉ S) = Sᶜ := by
          ext
          simp
        rw [this, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
      rw [hc, Nat.cast_sub hDm, hRcard]
      ring
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, hvs.1, one_mul]
  have hconst : ∀ k, sub (common n α) R k = α := fun _ => rfl
  have homit0 : omitted (common n α) R = 0 := by
    unfold omitted
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [hRdef] at hi
  have hebar : omitted (common n α) R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
      (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub (common n α) R k =
      ((n : ℝ) - D) * α := by
    simp only [hconst]
    rw [homit0, zero_add, ← Finset.sum_mul, hsumdot]
  rw [hsum, havg, hmom, htr, farc_eq_all, hbbar, hebar]
  ring_nf

end TightFrameZones
