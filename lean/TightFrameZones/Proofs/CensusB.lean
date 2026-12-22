/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-! # Census rows: orbit sizes, two centers, the dependent pair, witness (5), the weighted plane matrix -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### Orbit sizes of sign patterns under permutations -/

/-- The sign pattern that is `true` exactly on `s`. -/
private def indic (s : Finset (Fin n)) : Signs n := fun i => decide (i ∈ s)

private lemma card_indic (s : Finset (Fin n)) :
    (Finset.univ.filter fun i => indic s i = true).card = s.card := by
  congr 1
  ext i
  simp [indic]

/-- Two sign patterns with the same number of `true` entries differ by a permutation. -/
private lemma exists_perm_of_card {f g : Signs n}
    (h : (Finset.univ.filter fun i => f i = true).card =
      (Finset.univ.filter fun i => g i = true).card) :
    ∃ σ : Equiv.Perm (Fin n), f = g ∘ σ := by
  have hc : ∀ f : Signs n, (Finset.univ.filter fun i => f i = false) =
      (Finset.univ.filter fun i => f i = true)ᶜ := by
    intro f
    ext i
    simp
  -- The fibres over `true` and over `false` have equal sizes.
  have hfib : ∀ b : Bool, Fintype.card {i // f i = b} = Fintype.card {i // g i = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases b
    · rw [hc, hc, Finset.card_compl, Finset.card_compl, h]
    · exact h
  refine ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hfib b), ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-- A permutation keeps the number of `true` entries. -/
private lemma card_comp_perm (f : Signs n) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i => (f ∘ σ) i = true).card =
      (Finset.univ.filter fun i => f i = true).card :=
  Finset.card_equiv σ (by simp)

/-- Reversing all signs turns `k` entries `true` into `n - k`. -/
private lemma card_reverse (f : Signs n) :
    (Finset.univ.filter fun i => reverseSigns f i = true).card =
      n - (Finset.univ.filter fun i => f i = true).card := by
  have h : (Finset.univ.filter fun i => reverseSigns f i = true) =
      (Finset.univ.filter fun i => f i = true)ᶜ := by
    ext i
    simp [reverseSigns]
  rw [h, Finset.card_compl, Fintype.card_fin]

/-- There are `n.choose k` sign patterns with exactly `k` entries `true`. -/
private lemma card_signs_with (k : ℕ) :
    (Finset.univ.filter fun f : Signs n =>
      (Finset.univ.filter fun i => f i = true).card = k).card = n.choose k := by
  have h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card = n.choose k := by simp
  rw [← h]
  refine Finset.card_nbij' (fun f => Finset.univ.filter fun i => f i = true) indic
    (fun f hf => ?_) (fun s hs => ?_) (fun f _ => ?_) (fun s _ => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hf
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hf.2⟩
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    rw [Finset.mem_coe, Finset.mem_filter, card_indic]
    exact ⟨Finset.mem_univ _, hs.2⟩
  · funext i
    simp [indic]
  · ext i
    simp [indic]

theorem simplex_orbit_size_proved (e : Signs n) :
    (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ).card =
        n.choose (Finset.univ.filter fun i => e i = true).card ∧
      (2 * (Finset.univ.filter fun i => e i = true).card ≠ n →
        ∀ σ τ : Equiv.Perm (Fin n), reverseSigns (e ∘ σ) ≠ e ∘ τ) ∧
      (2 * (Finset.univ.filter fun i => e i = true).card = n →
        ∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin n), reverseSigns (e ∘ σ) = e ∘ τ) := by
  have hle : (Finset.univ.filter fun i => e i = true).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  refine ⟨?_, fun hne σ τ h => ?_, fun heq σ => ?_⟩
  · -- the orbit is the set of patterns with the same number of `true` entries
    rw [← card_signs_with]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      exact card_comp_perm e σ
    · exact exists_perm_of_card
  · -- reversal changes the count `k` into `n - k ≠ k`
    have h1 := congrArg (fun f : Signs n => (Finset.univ.filter fun i => f i = true).card) h
    simp only [card_reverse, card_comp_perm] at h1
    omega
  · -- reversal keeps the count `k = n - k`
    refine exists_perm_of_card ?_
    rw [card_reverse, card_comp_perm]
    omega

/-! ### Two orthogonal centers -/

/-- `|a + c| + |a - c| = 2 max(|a|, |c|)`. -/
private lemma abs_add_add_abs_sub (a c : ℝ) : |a + c| + |a - c| = 2 * max |a| |c| := by
  rcases le_total |a| |c| with h | h
  · rw [max_eq_right h]
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      rcases abs_cases (a + c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (a - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  · rw [max_eq_left h]
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      rcases abs_cases (a + c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (a - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

theorem two_centers_identity_proved (b b' : Vec D) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hbb : ⟪b, b'⟫ = 0)
    (h φ : ℝ) (hh : 0 ≤ h) (hh' : h ≤ π / 2) :
    |⟪cos φ • b + sin φ • b', cos h • b + sin h • b'⟫| +
        |⟪cos φ • b + sin φ • b', cos h • b - sin h • b'⟫| =
      2 * max (cos h * |cos φ|) (sin h * |sin φ|) := by
  have hb'b : ⟪b', b⟫ = 0 := by rw [real_inner_comm]; exact hbb
  have hb2 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hb'2 : ⟪b', b'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb']; norm_num
  -- the two inner products are `cos h cos φ ± sin h sin φ`
  have h1 : ⟪cos φ • b + sin φ • b', cos h • b + sin h • b'⟫ =
      cos h * cos φ + sin h * sin φ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb2, hb'2, hbb, hb'b]
    ring
  have h2 : ⟪cos φ • b + sin φ • b', cos h • b - sin h • b'⟫ =
      cos h * cos φ - sin h * sin φ := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hb2, hb'2, hbb, hb'b]
    ring
  have hc : 0 ≤ cos h := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hh'⟩
  have hs : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi hh (by linarith [pi_pos])
  rw [h1, h2, abs_add_add_abs_sub, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hs]

/-! ### The dependent example of Lemma 6.1 -/

/-- The Gram matrix of an orthonormal subfamily is the identity. -/
private lemma gram_sub_eq_one {m : ℕ} (V : Fin m → Vec D) (S : Finset (Fin m))
    (h : ∀ a ∈ S, ∀ b ∈ S, ⟪V a, V b⟫ = if a = b then 1 else 0) : gram (sub V S) = 1 := by
  ext i j
  simp only [gram, sub, Matrix.of_apply]
  rw [h _ (S.orderEmbOfFin_mem rfl i) _ (S.orderEmbOfFin_mem rfl j), Matrix.one_apply]
  simp only [(S.orderEmbOfFin rfl).injective.eq_iff]

/-- An orthonormal subfamily is linearly independent. -/
private lemma linInd_sub {m : ℕ} (V : Fin m → Vec D) (S : Finset (Fin m))
    (h : ∀ a ∈ S, ∀ b ∈ S, ⟪V a, V b⟫ = if a = b then 1 else 0) :
    LinearIndependent ℝ (sub V S) := by
  refine Orthonormal.linearIndependent (orthonormal_iff_ite.mpr fun i j => ?_)
  have := congrFun (congrFun (gram_sub_eq_one V S h) i) j
  simpa [gram, Matrix.one_apply] using this

/-- The trace of the adjugate of the `2 × 2` all-ones matrix is `2`. -/
private lemma trace_adjugate_ones {k : ℕ} (hk : k = 2) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : ∀ i j, A i j = 1) : (Matrix.adjugate A).trace = 2 := by
  subst hk
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp [hA]
  norm_num

section Example

variable (V : Fin 3 → Vec 2) (hV0 : V 0 = EuclideanSpace.single 0 1)
  (hV1 : V 1 = EuclideanSpace.single 0 1) (hV2 : V 2 = EuclideanSpace.single 1 1)
include hV0 hV1 hV2

private lemma example_inner (a b : Fin 3) :
    ⟪V a, V b⟫ = if (a = 2 ↔ b = 2) then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [hV0, hV1, hV2, EuclideanSpace.inner_single_left]

private lemma example_frame : frameMatrix V = Matrix.diagonal ![2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameMatrix, poleMatrix, Matrix.mul_apply, Fin.sum_univ_three, hV0, hV1, hV2,
      one_add_one_eq_two]

private lemma example_frame_inv : (frameMatrix V)⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
  rw [example_frame V hV0 hV1 hV2]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> norm_num

private lemma example_det : (frameMatrix V).det = 2 := by
  rw [example_frame V hV0 hV1 hV2, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

private lemma example_trace : (kernelK V).trace = 3 := by
  rw [kernelK, example_frame_inv V hV0 hV1 hV2, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_one]
  simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply, poleMatrix,
    hV0, hV1, hV2, Matrix.diagonal_apply]
  norm_num

/-- On the bases `{0,2}` and `{1,2}` the Gram matrix is the identity. -/
private lemma example_basis (S : Finset (Fin 3)) (hS : S = {0, 2} ∨ S = {1, 2}) :
    LinearIndependent ℝ (sub V S) ∧
      volProb V S * (gram (sub V S))⁻¹.trace = 1 := by
  have h : ∀ a ∈ S, ∀ b ∈ S, ⟪V a, V b⟫ = if a = b then 1 else 0 := by
    intro a ha b hb
    rw [example_inner V hV0 hV1 hV2]
    rcases hS with rfl | rfl <;> simp at ha hb <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  have hcard : S.card = 2 := by rcases hS with rfl | rfl <;> rfl
  refine ⟨linInd_sub V S h, ?_⟩
  rw [volProb, gram_sub_eq_one V S h, Matrix.det_one, inv_one, Matrix.trace_one,
    example_det V hV0 hV1 hV2, Fintype.card_fin, hcard]
  norm_num

omit hV2 in
/-- On the pair `{0,1}` both poles are `e₁`. -/
private lemma example_pair_eq (k : Fin ({0, 1} : Finset (Fin 3)).card) :
    sub V {0, 1} k = EuclideanSpace.single 0 1 := by
  have hk := Finset.orderEmbOfFin_mem ({0, 1} : Finset (Fin 3)) rfl k
  simp only [sub]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with hk | hk <;> rw [hk] <;> assumption

omit hV2 in
private lemma example_pair_dep : ¬ LinearIndependent ℝ (sub V {0, 1}) := by
  intro hli
  have hne : (⟨0, by decide⟩ : Fin ({0, 1} : Finset (Fin 3)).card) ≠ ⟨1, by decide⟩ := by
    simp
  exact hne (hli.injective (by rw [example_pair_eq V hV0 hV1, example_pair_eq V hV0 hV1]))

omit hV2 in
private lemma example_pair_adj :
    (Matrix.adjugate (gram (sub V {0, 1}))).trace = 2 :=
  trace_adjugate_ones (k := ({0, 1} : Finset (Fin 3)).card) rfl _ fun i j => by
    simp only [gram, Matrix.of_apply, example_pair_eq V hV0 hV1]
    simp

end Example

open Classical in
theorem lemma_6_1_example_dependent_proved :
    (kernelK (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] : Fin 3 → Vec 2)).trace -
      ∑ S ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))).filter (fun S =>
          LinearIndependent ℝ (sub (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
            EuclideanSpace.single 1 1] : Fin 3 → Vec 2) S)),
        volProb (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1] : Fin 3 → Vec 2) S *
          (gram (sub (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
            EuclideanSpace.single 1 1] : Fin 3 → Vec 2) S))⁻¹.trace = 1 ∧
      (Matrix.adjugate (gram (sub (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1] : Fin 3 → Vec 2) {0, 1}))).trace /
        (frameMatrix (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1] : Fin 3 → Vec 2)).det = 1 := by
  set V : Fin 3 → Vec 2 :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have hV0 : V 0 = EuclideanSpace.single 0 1 := rfl
  have hV1 : V 1 = EuclideanSpace.single 0 1 := rfl
  have hV2 : V 2 = EuclideanSpace.single 1 1 := rfl
  have h02 := example_basis V hV0 hV1 hV2 {0, 2} (Or.inl rfl)
  have h12 := example_basis V hV0 hV1 hV2 {1, 2} (Or.inr rfl)
  -- the `2`-subsets of `{0,1,2}`: only `{0,1}` is dependent
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  refine ⟨?_, ?_⟩
  · rw [hpow, Finset.sum_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [example_pair_dep V hV0 hV1, h02.1, h12.1, ↓reduceIte, h02.2, h12.2,
      example_trace V hV0 hV1 hV2]
    norm_num
  · rw [example_pair_adj V hV0 hV1, example_det V hV0 hV1 hV2]
    norm_num

/-! ### The witness inequality (eq. (5)) -/

private theorem signVec_mul_self (e : Signs n) (i : Fin n) : signVec e i * signVec e i = 1 := by
  unfold signVec
  split <;> norm_num

/-- If every signed product with `z` is at least `c`, then `[c]_+ ≤ ‖z‖ sin(α + r_s)`. -/
private theorem witness_bound (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    {α : ℝ} (hα : 0 ≤ α) (hαL : α ≤ L) (e : Signs n) (z : Vec D) (c : ℝ)
    (hz : ∀ i, c ≤ ⟪oriented u e i, z⟫) :
    pos c ≤ ‖z‖ * sin (α + radius u (common n α) e) := by
  set θ := α + radius u (common n α) e
  have hr0 := radius_nonneg u (common n α) e
  have hθL : θ ≤ L := by
    have := radius_add_le (u := u) (e := e) (β := common n α) (fun _ => hαL) ⟨0, hn⟩
    simp only [common] at this
    linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hsin : 0 ≤ sin θ :=
    sin_nonneg_of_nonneg_of_le_pi hθ0 (hθL.trans (by unfold L; linarith [pi_pos]))
  refine max_le ?_ (mul_nonneg (norm_nonneg _) hsin)
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (mul_nonneg (norm_nonneg _) hsin)
  set i0 : Fin n := ⟨0, hn⟩
  -- `z ≠ 0`, and the unit vector `x = z / ‖z‖` has signed products at least `y = c / ‖z‖`
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := hz i0
    simp at this
    linarith
  have hℓ : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set x : Vec D := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    simp only [x, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hℓ.ne'
  have hxo (i : Fin n) : ⟪x, oriented u e i⟫ = ‖z‖⁻¹ * ⟪oriented u e i, z⟫ := by
    simp only [x]
    rw [real_inner_smul_left, real_inner_comm z (oriented u e i)]
  set y := c / ‖z‖
  have hy (i : Fin n) : y ≤ ⟪x, oriented u e i⟫ := by
    rw [hxo, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hz i) hℓ.le
  have hy0 : 0 < y := div_pos hc hℓ
  have hy1 : y ≤ 1 := by
    refine (hy i0).trans ?_
    have := real_inner_le_norm x (oriented u e i0)
    rwa [hx, oriented_unit hu, mul_one] at this
  -- the cap of radius `arcsin y - α` about `x` fits
  have hfit : Fits u (common n α) e x (arcsin y - α) := by
    refine ⟨hx, fun i => ?_⟩
    have hang : angle x (oriented u e i) ≤ π / 2 - arcsin y := by
      rw [← arccos_eq_pi_div_two_sub_arcsin]
      unfold angle
      rw [hx, oriented_unit hu, mul_one, div_one]
      exact arccos_le_arccos (hy i)
    simp only [common, L]
    linarith
  have harc : arcsin y ≤ θ := by
    have := le_radius_of_fits hn hfit
    linarith
  have hyθ : y ≤ sin θ := by
    calc y = sin (arcsin y) := (sin_arcsin (by linarith) hy1).symm
      _ ≤ sin θ := sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin y) hθL harc
  calc c = ‖z‖ * y := by simp only [y]; field_simp
    _ ≤ ‖z‖ * sin θ := mul_le_mul_of_nonneg_left hyθ hℓ.le

/-- The proposed center `z_s = F⁻¹ U s`, as a vector of `Vec D`. -/
private def center (u : Fin n → Vec D) (e : Signs n) : Vec D :=
  WithLp.toLp 2 (((frameMatrix u)⁻¹ * poleMatrix u).mulVec (signVec e))

/-- `u_i^T z_s = (s - P s)_i`. -/
private theorem inner_center (u : Fin n → Vec D) (e : Signs n) (i : Fin n) :
    ⟪u i, center u e⟫ = signVec e i - (kernelProjection u).mulVec (signVec e) i := by
  have hA : (poleMatrix u).transpose * (frameMatrix u)⁻¹ * poleMatrix u =
      (poleMatrix u).transpose * ((frameMatrix u)⁻¹ * poleMatrix u) := Matrix.mul_assoc _ _ _
  rw [kernelProjection, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_sub_cancel, hA,
    ← Matrix.mulVec_mulVec]
  simp [center, PiLp.inner_apply, Matrix.mulVec, dotProduct, poleMatrix, mul_comm]

private theorem inner_oriented (u : Fin n → Vec D) (e : Signs n) (i : Fin n) (z : Vec D) :
    ⟪oriented u e i, z⟫ = signVec e i * ⟪u i, z⟫ := by
  by_cases h : e i <;> simp [oriented, signVec, h]

private theorem signVec_mul_le_abs (e : Signs n) (i : Fin n) (a : ℝ) :
    signVec e i * a ≤ |a| := by
  by_cases h : e i <;> simp [signVec, h, le_abs_self, neg_le_abs]

private theorem abs_le_supNorm (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ supNorm v :=
  le_ciSup (f := fun j => |v j|) (Set.finite_range _).bddAbove i

/-- `s_i u_i^T z_s = 1 - s_i (P s)_i ≥ 1 - ‖P s‖_∞`. -/
private theorem signed_center (u : Fin n → Vec D) (e : Signs n) (i : Fin n) :
    1 - supNorm ((kernelProjection u).mulVec (signVec e)) ≤ ⟪oriented u e i, center u e⟫ := by
  rw [inner_oriented, inner_center, mul_sub, signVec_mul_self]
  linarith [signVec_mul_le_abs e i ((kernelProjection u).mulVec (signVec e) i),
    abs_le_supNorm ((kernelProjection u).mulVec (signVec e)) i]

theorem witness_inequality_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hn : 1 ≤ n) (α : ℝ) (hα : 0 ≤ α)
    (hαL : α ≤ L) (e : Signs n) :
    1 - supNorm ((kernelProjection u).mulVec (signVec e)) ≤
      Real.sqrt (∑ k, ((frameMatrix u)⁻¹.mulVec ((poleMatrix u).mulVec (signVec e))) k ^ 2) *
        sin (α + radius u (common n α) e) := by
  -- the dimension and spanning hypotheses are not needed for this inequality
  have _ := hD
  have _ := hspan
  -- `‖z_s‖` is the square root on the right
  have hnorm : ‖center u e‖ =
      √(∑ k, ((frameMatrix u)⁻¹.mulVec ((poleMatrix u).mulVec (signVec e))) k ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Matrix.mulVec_mulVec]
    rfl
  rw [← hnorm]
  exact (le_max_left _ _).trans (witness_bound hn u hu hα hαL e (center u e) _ (signed_center u e))

/-! ### The weighted plane example -/

/-- `∑_{k<N} cos(2πk/N) = 0` and `∑_{k<N} sin(2πk/N) = 0` for `N ≥ 2`: roots of unity. -/
private lemma sum_cos_sin_two_pi (N : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range N, cos (2 * ((k : ℝ) * π / N)) = 0 ∧
      ∑ k ∈ Finset.range N, sin (2 * ((k : ℝ) * π / N)) = 0 := by
  have hsum := (Complex.isPrimitiveRoot_exp N (by omega)).geom_sum_eq_zero (by omega)
  have hterm (k : ℕ) : Complex.exp (2 * π * Complex.I / N) ^ k =
      Complex.exp (((2 * ((k : ℝ) * π / N) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hterm] at hsum
  constructor
  · have := congrArg Complex.re hsum
    rw [Complex.re_sum] at this
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.zero_re] using this
  · have := congrArg Complex.im hsum
    rw [Complex.im_sum] at this
    simpa only [Complex.exp_ofReal_mul_I_im, Complex.zero_im] using this

/-- The three trigonometric sums over the `N` angles `kπ/N`. -/
private lemma sum_trig (N : ℕ) (hN : 2 ≤ N) :
    ∑ i : Fin N, cos (((i : ℕ) : ℝ) * π / N) ^ 2 = N / 2 ∧
      ∑ i : Fin N, sin (((i : ℕ) : ℝ) * π / N) ^ 2 = N / 2 ∧
      ∑ i : Fin N, cos (((i : ℕ) : ℝ) * π / N) * sin (((i : ℕ) : ℝ) * π / N) = 0 := by
  obtain ⟨hc, hs⟩ := sum_cos_sin_two_pi N hN
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => cos ((k : ℝ) * π / N) ^ 2),
    Fin.sum_univ_eq_sum_range (fun k : ℕ => sin ((k : ℝ) * π / N) ^ 2),
    Fin.sum_univ_eq_sum_range (fun k : ℕ => cos ((k : ℝ) * π / N) * sin ((k : ℝ) * π / N))]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [cos_sq]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hc, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  · simp_rw [sin_sq_eq_half_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hc, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  · have h (x : ℝ) : cos x * sin x = sin (2 * x) / 2 := by rw [sin_two_mul]; ring
    simp_rw [h]
    rw [← Finset.sum_div, hs]
    simp

/-- Pull a common scalar out of a sum of products. -/
private lemma sum_scale {N : ℕ} (c : ℝ) (x y : Fin N → ℝ) :
    ∑ i, c * x i * (c * y i) = c ^ 2 * ∑ i, x i * y i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem plane_weighted_proved (n : ℕ) (hn : 3 ≤ n) (ε δ : ℝ) :
    frameMatrix (fun i : Fin n => (if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ) •
      (if (i : ℕ) < n - 1 then
        !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
      else !₂[0, 0, 1])) =
      Matrix.diagonal ![((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2,
        ((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2, δ ^ 2] := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 2 ≤ N := by omega
  obtain ⟨h1, h2, h3⟩ := sum_trig N hN
  have hcast : ((N + 1 : ℕ) : ℝ) - 1 = N := by push_cast; ring
  simp only [hcast, Nat.add_sub_cancel]
  -- split off the last pole `δ e₃`; the first `N` poles are `c (cos θ_k, sin θ_k, 0)`
  ext a b
  simp only [frameMatrix, poleMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last,
    lt_self_iff_false]
  have h3' : ∑ i : Fin N, sin (((i : ℕ) : ℝ) * π / N) * cos (((i : ℕ) : ℝ) * π / N) = 0 := by
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  fin_cases a <;> fin_cases b <;> simp
  · rw [sum_scale]
    simp only [← sq, h1]
    ring
  · rw [sum_scale, h3, mul_zero]
  · rw [sum_scale, h3', mul_zero]
  · rw [sum_scale]
    simp only [← sq, h2]
    ring
  · ring

end TightFrameZones
