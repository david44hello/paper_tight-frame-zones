/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Packing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proposition 4.2: explicit lower bounds for the pieces of a cut ball

For a cut set `W` with independent tangents `v_i` and a sign choice `s`, the unit tangent
`v* = λ_s ∑_j (H⁻¹σ)_j v_j` meets every `v_i` at `⟪v_i, v*⟫ = λ_s σ_i`. Walking from the center `p`
towards `v*` by the angle `r - ρ` reaches a point whose clearances are all at least `ρ`; the chord
bound of the concave sine turns this into the explicit radius of Proposition 4.2. For equators the
Rayleigh bound `σᵀH⁻¹σ ≤ k/λ_min` gives the uniform bound, and three orthogonal equators give
more than `1.8 r`. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Elementary facts -/

/-- On `[0, r] ⊆ [0, π]` the sine lies above its chord from `0`. -/
theorem div_mul_sin_le_sin {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hℓr : ℓ ≤ r) (hrπ : r ≤ π) (hr : 0 < r) :
    ℓ / r * sin r ≤ sin ℓ := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (show r ∈ Icc 0 π from ⟨hr.le, hrπ⟩)
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩) (div_nonneg hℓ hr.le)
    (sub_nonneg.mpr ((div_le_one hr).mpr hℓr)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at h
  rwa [div_mul_cancel₀ ℓ hr.ne'] at h

theorem norm_eq_one_of_sq {x : Vec D} (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  have := norm_nonneg x
  nlinarith

/-- `(t r - b)/(1 + t)` increases with `t ≥ 0` when `r + b ≥ 0`, and decreases with `b`. -/
theorem frac_le {t T r b c : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hrb : 0 ≤ r + b) (hc : c ≤ b) :
    (t * r - b) / (1 + t) ≤ (T * r - c) / (1 + T) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hrb (sub_nonneg.2 htT),
    mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 1 + t)]

theorem sign_sq (b : Bool) : (if b then (1 : ℝ) else -1) ^ 2 = 1 := by
  cases b <;> norm_num

theorem pos_iInf_le {ι : Type*} [Finite ι] (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ρ, 0 < ρ → (∀ i, ρ ≤ f i) → ρ ≤ c) : pos (⨅ i, f i) ≤ c := by
  unfold pos
  refine max_le ?_ hc
  rcases le_or_gt (⨅ i, f i) 0 with h0 | h0
  · exact h0.trans hc
  · exact h _ h0 fun i => ciInf_le (Set.finite_range f).bddBelow i

/-! ## Rotating the center towards a tangent -/

theorem rot_norm {p w : Vec D} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hwp : ⟪w, p⟫ = 0) (ℓ : ℝ) :
    ‖cos ℓ • p + sin ℓ • w‖ = 1 := by
  have hpw : ⟪p, w⟫ = 0 := by rw [real_inner_comm]; exact hwp
  apply norm_eq_one_of_sq
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq p, real_inner_self_eq_norm_sq w, hp, hw, hpw, hwp]
  nlinarith [sin_sq_add_cos_sq ℓ]

theorem angle_rot {p w : Vec D} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hwp : ⟪w, p⟫ = 0) {ℓ : ℝ}
    (h0 : 0 ≤ ℓ) (hπ : ℓ ≤ π) : angle p (cos ℓ • p + sin ℓ • w) = ℓ := by
  have hpw : ⟪p, w⟫ = 0 := by rw [real_inner_comm]; exact hwp
  unfold angle
  rw [rot_norm hp hw hwp, hp]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, hpw, one_pow,
    mul_one, mul_zero, add_zero, div_one]
  exact arccos_cos h0 hπ

/-! ## Gram matrices -/

theorem gram_quad {ι : Type*} [Fintype ι] (w : ι → Vec D) (y : ι → ℝ) :
    y ⬝ᵥ (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ).mulVec y =
      ⟪∑ j, y j • w j, ∑ j, y j • w j⟫ := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) w y y
  rw [star_trivial] at h
  exact h

theorem gram_mulVec_apply {ι : Type*} [Fintype ι] (w : ι → Vec D) (y : ι → ℝ) (i : ι) :
    ((Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ).mulVec y) i =
      ⟪w i, ∑ j, y j • w j⟫ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem gram_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → Vec D}
    (hw : LinearIndependent ℝ w) : (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ).det ≠ 0 :=
  Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hw

theorem gram_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → Vec D}
    (hw : LinearIndependent ℝ w) (σ : ι → ℝ) :
    (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ).mulVec
      ((Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ)⁻¹.mulVec σ) = σ := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (gram_det_ne_zero hw)), Matrix.one_mulVec]

/-- `σᵀ H⁻¹ σ > 0` for the Gram matrix `H` of independent vectors and `σ ≠ 0`. -/
theorem gram_quad_inv_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → Vec D}
    (hw : LinearIndependent ℝ w) {σ : ι → ℝ} (hσ : σ ≠ 0) :
    0 < σ ⬝ᵥ (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ)⁻¹.mulVec σ := by
  have hHy := gram_mul_inv hw σ
  set H : Matrix ι ι ℝ := Matrix.of fun j k => ⟪w j, w k⟫ with hH
  set y : ι → ℝ := H⁻¹.mulVec σ with hy
  have hq : y ⬝ᵥ H.mulVec y = ⟪∑ j, y j • w j, ∑ j, y j • w j⟫ := gram_quad w y
  rw [hHy] at hq
  rw [dotProduct_comm, hq, real_inner_self_eq_norm_sq]
  refine pow_pos (norm_pos_iff.mpr fun hz => hσ ?_) 2
  have h0 : y = 0 := funext (Fintype.linearIndependent_iff.mp hw y hz)
  rw [← hHy, h0, Matrix.mulVec_zero]

/-- The unit tangent `v* = λ ∑_j (H⁻¹σ)_j v_j` with `λ = (σᵀH⁻¹σ)^(-1/2)`. -/
theorem exists_tangent {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Vec D} {p : Vec D}
    (hind : LinearIndependent ℝ v) (hvp : ∀ i, ⟪v i, p⟫ = 0) {σ : ι → ℝ} (hσ : σ ≠ 0) :
    ∃ w : Vec D, ‖w‖ = 1 ∧ ⟪w, p⟫ = 0 ∧ ∀ i, ⟪v i, w⟫ =
      (σ ⬝ᵥ (Matrix.of fun j k => ⟪v j, v k⟫ : Matrix ι ι ℝ)⁻¹.mulVec σ) ^ (-(1 / 2 : ℝ)) *
        σ i := by
  have hHy := gram_mul_inv hind σ
  have hQ0 := gram_quad_inv_pos hind hσ
  set H : Matrix ι ι ℝ := Matrix.of fun j k => ⟪v j, v k⟫ with hH
  set y : ι → ℝ := H⁻¹.mulVec σ with hy
  set Q : ℝ := σ ⬝ᵥ y with hQ
  set z : Vec D := ∑ j, y j • v j with hz
  have hzz : ⟪z, z⟫ = Q := by
    have h : y ⬝ᵥ H.mulVec y = ⟪z, z⟫ := gram_quad v y
    rw [← h, hHy, dotProduct_comm]
  have hzv : ∀ i, ⟪v i, z⟫ = σ i := by
    intro i
    have h : (H.mulVec y) i = ⟪v i, z⟫ := gram_mulVec_apply v y i
    rw [← h, hHy]
  have hzp : ⟪z, p⟫ = 0 := by
    rw [hz, sum_inner]
    exact Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_left, hvp j, mul_zero]
  have hlam : Q ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 / 2 : ℝ)) * Q = 1 := by
    rw [← Real.rpow_add hQ0, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one,
      inv_mul_cancel₀ hQ0.ne']
  refine ⟨Q ^ (-(1 / 2 : ℝ)) • z, ?_, ?_, ?_⟩
  · apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hzz,
      ← mul_assoc]
    exact hlam
  · rw [real_inner_smul_left, hzp, mul_zero]
  · intro i
    rw [real_inner_smul_right, hzv i]

/-! ## The Rayleigh bound -/

theorem lamMin_mul_le {ι : Type*} [Fintype ι] (w : ι → Vec D) (y : ι → ℝ)
    (hy : 0 < ∑ i, y i ^ 2) :
    lamMin (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ) * ∑ i, y i ^ 2 ≤
      y ⬝ᵥ (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ).mulVec y := by
  set H : Matrix ι ι ℝ := Matrix.of fun j k => ⟪w j, w k⟫ with hH
  set N := ∑ i, y i ^ 2 with hNdef
  set c : ℝ := (Real.sqrt N)⁻¹ with hc
  have hc2 : c ^ 2 * N = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hy.le, inv_mul_cancel₀ hy.ne']
  have hx : ∑ i, (c • y) i ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    exact hc2
  have hbdd : BddBelow (Set.range fun x : {x : ι → ℝ // ∑ i, x i ^ 2 = 1} =>
      x.1 ⬝ᵥ H.mulVec x.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    change 0 ≤ x.1 ⬝ᵥ H.mulVec x.1
    have h : x.1 ⬝ᵥ H.mulVec x.1 = ⟪∑ j, x.1 j • w j, ∑ j, x.1 j • w j⟫ := gram_quad w x.1
    rw [h]
    exact real_inner_self_nonneg
  have hle := ciInf_le hbdd ⟨c • y, hx⟩
  have hcy : (c • y) ⬝ᵥ H.mulVec (c • y) = c ^ 2 * (y ⬝ᵥ H.mulVec y) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  have hlam : lamMin H ≤ c ^ 2 * (y ⬝ᵥ H.mulVec y) := by
    unfold lamMin
    exact hle.trans_eq hcy
  calc lamMin H * N ≤ c ^ 2 * (y ⬝ᵥ H.mulVec y) * N := mul_le_mul_of_nonneg_right hlam hy.le
    _ = y ⬝ᵥ H.mulVec y := by rw [mul_comm (c ^ 2), mul_assoc, hc2, mul_one]

/-- `√(λ_min(H)/k) ≤ (σᵀH⁻¹σ)^(-1/2)` for a sign vector `σ` of length `k`. -/
theorem sqrt_lamMin_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → Vec D}
    (hw : LinearIndependent ℝ w) {σ : ι → ℝ} (hσ : ∀ j, σ j ^ 2 = 1) {k : ℕ}
    (hk : Fintype.card ι = k) (hk0 : 0 < k) :
    Real.sqrt (lamMin (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ) / k) ≤
      (σ ⬝ᵥ (Matrix.of fun j k => ⟪w j, w k⟫ : Matrix ι ι ℝ)⁻¹.mulVec σ) ^
        (-(1 / 2 : ℝ)) := by
  obtain ⟨j₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hk]; exact hk0)
  have hσ0 : σ ≠ 0 := fun h => by
    have := hσ j₀
    rw [h, Pi.zero_apply] at this
    norm_num at this
  have hQ0 := gram_quad_inv_pos hw hσ0
  have hHy := gram_mul_inv hw σ
  set H : Matrix ι ι ℝ := Matrix.of fun j k => ⟪w j, w k⟫ with hH
  set y : ι → ℝ := H⁻¹.mulVec σ with hy
  set Q : ℝ := σ ⬝ᵥ y with hQ
  have hlam : Q ^ (-(1 / 2 : ℝ)) = Real.sqrt (1 / Q) := by
    rw [Real.rpow_neg hQ0.le, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  rw [hlam]
  rcases le_or_gt (lamMin H) 0 with hm | hm
  · rw [Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hm (Nat.cast_nonneg k))]
    exact Real.sqrt_nonneg _
  apply Real.sqrt_le_sqrt
  have hy0 : y ≠ 0 := by
    intro h
    apply hσ0
    rw [← hHy, h, Matrix.mulVec_zero]
  have hN : 0 < ∑ i, y i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
      (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i))
  have h1 : lamMin H * ∑ i, y i ^ 2 ≤ Q := by
    have h : lamMin H * ∑ i, y i ^ 2 ≤ y ⬝ᵥ H.mulVec y := lamMin_mul_le w y hN
    rw [hHy, dotProduct_comm] at h
    exact h
  have h2 : Q ^ 2 ≤ k * ∑ i, y i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ σ y
    have hs : ∑ i, σ i ^ 2 = k := by simp [hσ, hk]
    rw [hs] at h
    exact h
  rw [div_le_div_iff₀ (by exact_mod_cast hk0) hQ0]
  have h3 : lamMin H * Q * ∑ i, y i ^ 2 ≤ k * ∑ i, y i ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hQ0.le]
  have h4 := le_of_mul_le_mul_right h3 hN
  linarith

theorem lamMin_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    lamMin (1 : Matrix ι ι ℝ) = 1 := by
  have hconst : ∀ x : {x : ι → ℝ // ∑ i, x i ^ 2 = 1},
      x.1 ⬝ᵥ (1 : Matrix ι ι ℝ).mulVec x.1 = 1 := by
    intro x
    rw [Matrix.one_mulVec]
    have h := x.2
    simp only [sq] at h
    exact h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsq : ∀ i, (Pi.single i₀ (1 : ℝ) : ι → ℝ) i ^ 2 =
      (Pi.single i₀ (1 : ℝ) : ι → ℝ) i := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · simp
    · simp [h]
  have : Nonempty {x : ι → ℝ // ∑ i, x i ^ 2 = 1} :=
    ⟨⟨Pi.single i₀ 1, by simp only [hsq]; simp⟩⟩
  unfold lamMin
  simp only [hconst]
  exact ciInf_const

/-! ## The piece bound for an abstract cut set -/

/-- The core of Proposition 4.2: given the unit tangent `w`, every `ρ > 0` below all the ratios
is a piece radius. -/
theorem core_piece {W : Finset (Fin n)} {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    {β : Fin n → ℝ} (hb : ∀ i, 0 ≤ β i) {p : Vec D} (hp : ‖p‖ = 1) {r : ℝ} (hr : 0 < r)
    (hrL : r < L) {a : Fin n → ℝ} {v : Fin n → Vec D} (hW : W.Nonempty)
    (ha : ∀ i ∈ W, 0 ≤ a i ∧ a i < L) (hv : ∀ i ∈ W, ‖v i‖ = 1 ∧ ⟪v i, p⟫ = 0)
    (hdec : ∀ i ∈ W, u i = sin (a i) • p + cos (a i) • v i)
    (hlat : ∀ i ∈ W, a i < r + β i) {s : W → Bool} {lam : ℝ} (hlam : 0 ≤ lam) {w : Vec D}
    (hw : ‖w‖ = 1) (hwp : ⟪w, p⟫ = 0)
    (hwv : ∀ i : W, ⟪v i, w⟫ = lam * (if s i then 1 else -1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρi : ∀ i : W, ρ ≤ (sin r / r * lam * cos (a i) * r +
      (if s i then sin (a i) * cos r else -sin (a i)) - β i) /
        (1 + sin r / r * lam * cos (a i))) :
    ρ ≤ pieceRadius u β W p r (extendW W s) := by
  have hrπ : r ≤ π := by unfold L at hrL; linarith [pi_pos]
  have hsr : 0 ≤ sin r / r := div_nonneg (sin_nonneg_of_nonneg_of_le_pi hr.le hrπ) hr.le
  have hcut : ∀ i ∈ W, 0 ≤ sin (a i) ∧ sin (a i) ≤ a i ∧ 0 ≤ cos (a i) := by
    intro i hi
    obtain ⟨h0, hL'⟩ := ha i hi
    unfold L at hL'
    exact ⟨sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]), sin_le h0,
      cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hL'.le⟩⟩
  have hmul : ∀ i : W, ρ * (1 + sin r / r * lam * cos (a i)) ≤ sin r / r * lam * cos (a i) * r +
      (if s i then sin (a i) * cos r else -sin (a i)) - β i := by
    intro i
    have hT : 0 ≤ sin r / r * lam * cos (a i) :=
      mul_nonneg (mul_nonneg hsr hlam) (hcut i i.2).2.2
    exact (le_div_iff₀ (by linarith)).mp (hρi i)
  have hρr : ρ < r := by
    obtain ⟨i₀, hi₀⟩ := hW
    have h : ρ * (1 + sin r / r * lam * cos (a i₀)) ≤ sin r / r * lam * cos (a i₀) * r +
        (if s ⟨i₀, hi₀⟩ then sin (a i₀) * cos r else -sin (a i₀)) - β i₀ := hmul ⟨i₀, hi₀⟩
    obtain ⟨hs0, hsa, hc0⟩ := hcut i₀ hi₀
    have hT : 0 ≤ sin r / r * lam * cos (a i₀) := mul_nonneg (mul_nonneg hsr hlam) hc0
    have hc : (if s ⟨i₀, hi₀⟩ then sin (a i₀) * cos r else -sin (a i₀)) < r + β i₀ := by
      have := hlat i₀ hi₀
      split_ifs
      · nlinarith [cos_le_one r]
      · linarith
    generalize sin r / r * lam * cos (a i₀) = T at h hT
    nlinarith
  have hℓ0 : 0 ≤ r - ρ := by linarith
  have hℓr : r - ρ < r := by linarith
  have hx1 : ‖cos (r - ρ) • p + sin (r - ρ) • w‖ = 1 := rot_norm hp hw hwp _
  have hang : angle p (cos (r - ρ) • p + sin (r - ρ) • w) = r - ρ :=
    angle_rot hp hw hwp hℓ0 (by linarith)
  have hsinℓ : (r - ρ) / r * sin r ≤ sin (r - ρ) := div_mul_sin_le_sin hℓ0 hℓr.le hrπ hr
  have hcosℓ : cos r ≤ cos (r - ρ) := cos_le_cos_of_nonneg_of_le_pi hℓ0 hrπ hℓr.le
  have hpw : ⟪p, w⟫ = 0 := by rw [real_inner_comm]; exact hwp
  refine le_pieceRadius (x := cos (r - ρ) • p + sin (r - ρ) • w) hρ
    ⟨hx1, by rw [hang]; exact hℓr⟩ (by rw [hang]; linarith) fun i hi => ?_
  obtain ⟨hs0, hsa, hc0⟩ := hcut i hi
  have hvp := (hv i hi).2
  have hux : ⟪u i, cos (r - ρ) • p + sin (r - ρ) • w⟫ =
      sin (a i) * cos (r - ρ) + cos (a i) * sin (r - ρ) * ⟪v i, w⟫ := by
    rw [hdec i hi]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp, hpw, hvp]
    ring
  have hTl : sin r / r * lam * cos (a i) * (r - ρ) ≤ lam * cos (a i) * sin (r - ρ) := by
    calc sin r / r * lam * cos (a i) * (r - ρ) = lam * cos (a i) * ((r - ρ) / r * sin r) := by
          ring
      _ ≤ lam * cos (a i) * sin (r - ρ) :=
          mul_le_mul_of_nonneg_left hsinℓ (mul_nonneg hlam hc0)
  have hmi : ρ * (1 + sin r / r * lam * cos (a i)) ≤ sin r / r * lam * cos (a i) * r +
      (if s ⟨i, hi⟩ then sin (a i) * cos r else -sin (a i)) - β i := hmul ⟨i, hi⟩
  have hwvi : ⟪v i, w⟫ = lam * (if s ⟨i, hi⟩ then 1 else -1) := hwv ⟨i, hi⟩
  have hext : extendW W s i = s ⟨i, hi⟩ := by simp [extendW, hi]
  have hkey : β i + ρ ≤ ⟪oriented u (extendW W s) i, cos (r - ρ) • p + sin (r - ρ) • w⟫ := by
    unfold SphericalZones.oriented
    rw [hext]
    split_ifs at hmi hwvi ⊢ with hs
    · rw [hux, hwvi]
      have := mul_le_mul_of_nonneg_left hcosℓ hs0
      nlinarith
    · rw [inner_neg_left, hux, hwvi]
      have := mul_le_of_le_one_right hs0 (cos_le_one (r - ρ))
      nlinarith
  have hy1 := (le_abs_self _).trans (abs_inner_le_one (oriented_unit hu (extendW W s) i) hx1)
  have hy0 : 0 ≤ ⟪oriented u (extendW W s) i, cos (r - ρ) • p + sin (r - ρ) • w⟫ := by
    linarith [hb i]
  have harc := sin_le (arcsin_nonneg.mpr hy0)
  rw [sin_arcsin (by linarith) hy1] at harc
  linarith

/-- Proposition 4.2 for an abstract cut set `W` with the latitude bound `a_i < r + β_i`. -/
theorem prop42_general {W : Finset (Fin n)} (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r)
    (hrL : r < L) (a : Fin n → ℝ) (v : Fin n → Vec D) (hW : W.Nonempty)
    (ha : ∀ i ∈ W, 0 ≤ a i ∧ a i < L) (hv : ∀ i ∈ W, ‖v i‖ = 1 ∧ ⟪v i, p⟫ = 0)
    (hdec : ∀ i ∈ W, u i = sin (a i) • p + cos (a i) • v i)
    (hind : LinearIndependent ℝ (fun i : W => v i)) (hlat : ∀ i ∈ W, a i < r + β i)
    (s : W → Bool) :
    pos (⨅ i : W,
        (sin r / r * ((fun j => if s j then (1 : ℝ) else -1) ⬝ᵥ
            (Matrix.of fun j k : W => ⟪v j, v k⟫)⁻¹.mulVec
              (fun j => if s j then (1 : ℝ) else -1)) ^ (-(1 / 2 : ℝ)) * cos (a i) * r +
          (if s i then sin (a i) * cos r else -sin (a i)) - β i) /
        (1 + sin r / r * ((fun j => if s j then (1 : ℝ) else -1) ⬝ᵥ
            (Matrix.of fun j k : W => ⟪v j, v k⟫)⁻¹.mulVec
              (fun j => if s j then (1 : ℝ) else -1)) ^ (-(1 / 2 : ℝ)) * cos (a i))) ≤
      pieceRadius u β W p r (extendW W s) := by
  have hσ0 : (fun j => if s j then (1 : ℝ) else -1) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hW
    intro h
    have h1 := congrFun h ⟨i₀, hi₀⟩
    simp only [Pi.zero_apply] at h1
    split_ifs at h1 <;> norm_num at h1
  obtain ⟨w, hw1, hwp, hwv⟩ :=
    exists_tangent (v := fun i : W => v i) hind (fun i => (hv i i.2).2) hσ0
  apply pos_iInf_le _ (pieceRadius_nonneg _ _ _ _ _ _)
  intro ρ hρ hρi
  exact core_piece hu hb hp hr hrL hW ha hv hdec hlat
    (Real.rpow_nonneg (gram_quad_inv_pos hind hσ0).le _) hw1 hwp hwv hρ hρi

/-- The equator bound for an abstract cut set `W`. -/
theorem equators_general {W : Finset (Fin n)} (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r)
    (hrL : r < L) (hW : W.Nonempty) (hperp : ∀ i ∈ W, ⟪u i, p⟫ = 0)
    (hind : LinearIndependent ℝ (fun i : W => u i)) (b : ℝ) (hβb : ∀ i ∈ W, β i ≤ b) :
    2 ^ W.card *
        pos (sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : W => ⟪u j, u k⟫) /
          W.card) * r - b) /
        (1 + sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : W => ⟪u j, u k⟫) /
          W.card)) ≤
      pieceSum u β W p r := by
  obtain ⟨i₀, hi₀⟩ := id hW
  have : Nonempty W := ⟨⟨i₀, hi₀⟩⟩
  have hb0 : 0 ≤ b := (hb i₀).trans (hβb i₀ hi₀)
  have hrπ : r ≤ π := by unfold L at hrL; linarith [pi_pos]
  have hsr : 0 ≤ sin r / r := div_nonneg (sin_nonneg_of_nonneg_of_le_pi hr.le hrπ) hr.le
  set t := sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : W => ⟪u j, u k⟫) / W.card)
    with htdef
  have ht0 : 0 ≤ t := mul_nonneg hsr (Real.sqrt_nonneg _)
  have hpiece : ∀ s : W → Bool,
      pos (t * r - b) / (1 + t) ≤ pieceRadius u β W p r (extendW W s) := by
    intro s
    have hgen := prop42_general u hu β hb p hp r hr hrL (fun _ => 0) u hW
      (fun i _ => ⟨le_refl 0, by show (0 : ℝ) < L; unfold L; positivity⟩)
      (fun i hi => ⟨hu i, hperp i hi⟩) (fun i _ => by simp) hind
      (fun i _ => by show (0 : ℝ) < r + β i; linarith [hb i]) s
    refine le_trans ?_ hgen
    have hT : t ≤ sin r / r * ((fun j => if s j then (1 : ℝ) else -1) ⬝ᵥ
        (Matrix.of fun j k : W => ⟪u j, u k⟫)⁻¹.mulVec
          (fun j => if s j then (1 : ℝ) else -1)) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (sqrt_lamMin_le (w := fun i : W => u i) hind
        (fun j => sign_sq (s j)) (Fintype.card_coe W) (Finset.card_pos.mpr hW)) hsr
    unfold pos
    rcases le_or_gt (t * r - b) 0 with hneg | hpos
    · rw [max_eq_right hneg, zero_div]
      exact le_max_right _ _
    · rw [max_eq_left hpos.le]
      refine le_trans ?_ (le_max_left _ _)
      refine le_ciInf fun i => ?_
      simp only [cos_zero, sin_zero, mul_one, zero_mul, neg_zero, ite_self, add_zero]
      exact frac_le ht0 hT (by linarith) (hβb i i.2)
  have hcard : (Finset.univ : Finset (W → Bool)).card = 2 ^ W.card := by simp
  unfold pieceSum
  calc 2 ^ W.card * pos (t * r - b) / (1 + t) = ∑ _s : W → Bool, pos (t * r - b) / (1 + t) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ s : W → Bool, pieceRadius u β W p r (extendW W s) :=
        Finset.sum_le_sum fun s _ => hpiece s

/-! ## The paper's statements -/

/-- Proposition 4.2: for cutting poles `u_i = p sin a_i + v_i cos a_i` with independent unit
tangents `v_i`, each piece radius is at least
`[min_i (t_{i,s} r + c_{i,s_i} - β_i)/(1 + t_{i,s})]_+`. -/
theorem proposition_4_2_proved (_hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (_hA : openCap p r ⊆ parentCell u β S e) (a : Fin n → ℝ) (v : Fin n → Vec D)
    (hW : (hits u β S p r).Nonempty)
    (ha : ∀ i ∈ hits u β S p r, 0 ≤ a i ∧ a i < L)
    (hv : ∀ i ∈ hits u β S p r, ‖v i‖ = 1 ∧ ⟪v i, p⟫ = 0)
    (hdec : ∀ i ∈ hits u β S p r, u i = sin (a i) • p + cos (a i) • v i)
    (hind : LinearIndependent ℝ (fun i : hits u β S p r => v i))
    (s : hits u β S p r → Bool) :
    pos (⨅ i : hits u β S p r,
        (sin r / r * ((fun j => if s j then (1 : ℝ) else -1) ⬝ᵥ
            (Matrix.of fun j k : hits u β S p r => ⟪v j, v k⟫)⁻¹.mulVec
              (fun j => if s j then (1 : ℝ) else -1)) ^ (-(1 / 2 : ℝ)) * cos (a i) * r +
          (if s i then sin (a i) * cos r else -sin (a i)) - β i) /
        (1 + sin r / r * ((fun j => if s j then (1 : ℝ) else -1) ⬝ᵥ
            (Matrix.of fun j k : hits u β S p r => ⟪v j, v k⟫)⁻¹.mulVec
              (fun j => if s j then (1 : ℝ) else -1)) ^ (-(1 / 2 : ℝ)) * cos (a i))) ≤
      pieceRadius u β (hits u β S p r) p r (extendW (hits u β S p r) s) := by
  refine prop42_general u hu β hb p hp r hr hrL a v hW ha hv hdec hind (fun i hi => ?_) s
  obtain ⟨ha0, haL⟩ := ha i hi
  have haπ : a i ≤ π / 2 := by unfold L at haL; linarith
  have hsa : 0 ≤ sin (a i) := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [pi_pos])
  have hup : ⟪u i, p⟫ = sin (a i) := by
    rw [hdec i hi, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hp, (hv i hi).2]
    ring
  have h := latitude_lt hu hb hL hp hi
  rwa [hup, abs_of_nonneg hsa, arcsin_sin (by linarith [pi_pos]) haπ] at h

/-- Proposition 4.2, second assertion: if the cutting equators pass through `p` and `β_i ≤ b`,
then `R(A) ≥ 2^k [t r - b]_+ / (1 + t)` with `t = (sin r / r) √(λ_min(H)/k)`. -/
theorem proposition_4_2_equators_proved (_hD : 2 ≤ D) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (_hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (_hA : openCap p r ⊆ parentCell u β S e) (hW : (hits u β S p r).Nonempty)
    (hperp : ∀ i ∈ hits u β S p r, ⟪u i, p⟫ = 0)
    (hind : LinearIndependent ℝ (fun i : hits u β S p r => u i))
    (b : ℝ) (hβb : ∀ i ∈ hits u β S p r, β i ≤ b) :
    2 ^ (hits u β S p r).card *
        pos (sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) /
          (hits u β S p r).card) * r - b) /
        (1 + sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) /
          (hits u β S p r).card)) ≤
      pieceSum u β (hits u β S p r) p r :=
  equators_general u hu β hb p hp r hr hrL hW hperp hind b hβb

/-- After Proposition 4.2: three zones meeting `A` with equators through `p` at right angles,
`r ≤ π/6` and half-widths at most `r/5` give `t ≥ √3/π > 0.55` and pieces of total inradius
more than `1.8 r`. -/
theorem three_orthogonal_cuts_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hr6 : r ≤ π / 6)
    (hA : openCap p r ⊆ parentCell u β S e) (hk : (hits u β S p r).card = 3)
    (hperp : ∀ i ∈ hits u β S p r, ⟪u i, p⟫ = 0)
    (horth : ∀ i ∈ hits u β S p r, ∀ j ∈ hits u β S p r, i ≠ j → ⟪u i, u j⟫ = 0)
    (hβ : ∀ i ∈ hits u β S p r, β i ≤ r / 5) :
    Real.sqrt 3 / π ≤ sin r / r * Real.sqrt (1 / 3) ∧ 0.55 < Real.sqrt 3 / π ∧
      1.8 * r < pieceSum u β (hits u β S p r) p r := by
  have hrL : r < L := by unfold L; linarith [pi_pos]
  have hW : (hits u β S p r).Nonempty := Finset.card_pos.mp (by rw [hk]; norm_num)
  have hH : (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) = 1 := by
    ext j k
    rw [Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, hu, one_pow]
    · rw [Matrix.one_apply_ne hjk]
      exact horth j j.2 k k.2 fun h => hjk (Subtype.ext h)
  have hind : LinearIndependent ℝ (fun i : hits u β S p r => u i) := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    change (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫).det ≠ 0
    rw [hH, Matrix.det_one]
    exact one_ne_zero
  have hlam : lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) = 1 := by
    rw [hH]
    have := hW.to_subtype
    exact lamMin_one
  -- the chord of the sine from `0` to `π/6`
  have hsin : 3 / π ≤ sin r / r := by
    have h := div_mul_sin_le_sin hr.le hr6 (by linarith [pi_pos]) (by positivity : (0 : ℝ) < π / 6)
    rw [sin_pi_div_six] at h
    rw [le_div_iff₀ hr]
    have hπ := pi_pos.ne'
    calc 3 / π * r = r / (π / 6) * (1 / 2) := by field_simp; ring
      _ ≤ sin r := h
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div (zero_le_one : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have h1 : Real.sqrt 3 / π ≤ sin r / r * Real.sqrt (1 / 3) := by
    rw [hsq]
    calc Real.sqrt 3 / π = 3 / π * (1 / Real.sqrt 3) := by
          rw [div_mul_div_comm, mul_one, div_eq_div_iff pi_pos.ne' (by positivity)]
          linear_combination π * h33
      _ ≤ sin r / r * (1 / Real.sqrt 3) := mul_le_mul_of_nonneg_right hsin (by positivity)
  have h2 : (0.55 : ℝ) < Real.sqrt 3 / π := by
    rw [lt_div_iff₀ pi_pos]
    have hpi := pi_lt_d4
    have h3 : (1.732 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  refine ⟨h1, h2, ?_⟩
  have hmain := proposition_4_2_equators_proved hD u hu β hb hL S e p hp r hr hrL hA hW hperp hind
    (r / 5) hβ
  have hk3 : ((hits u β S p r).card : ℝ) = 3 := by rw [hk]; norm_num
  rw [hlam, hk3, hk] at hmain
  set t := sin r / r * Real.sqrt (1 / 3) with htdef
  have ht : (0.55 : ℝ) < t := lt_of_lt_of_le h2 h1
  have hprod := mul_lt_mul_of_pos_left ht hr
  have hpos : pos (t * r - r / 5) = t * r - r / 5 := max_eq_left (by linarith)
  rw [hpos] at hmain
  refine lt_of_lt_of_le ?_ hmain
  rw [lt_div_iff₀ (by linarith)]
  norm_num
  nlinarith

end TightFrameZones
