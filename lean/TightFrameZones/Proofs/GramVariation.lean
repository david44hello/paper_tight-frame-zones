/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Frame
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Piecewise

/-! # Theorem 3.1: continuity of `h_s`, and admissible Gram variations

`maxClearance_continuous_proved`: the maximal signed clearance is a supremum over a fixed compact
sphere of a jointly continuous function, hence continuous.

`gram_variation_admissible_proved`: write `G = Mᵀ M` and `H = Mᵀ diag(λ) M` (simultaneous
diagonalization, from two spectral decompositions); then `G + tH` is the Gram matrix of the
columns of `diag(√(1 + tλ)) M`, which are unit vectors depending continuously on `t`. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones Filter Topology
open scoped RealInnerProductSpace BigOperators
open scoped Matrix

variable {D n : ℕ}

/-! ## Continuity of `h_s` -/

/-- A pole, oriented by a fixed sign, depends continuously on the family of poles. -/
private lemma gv_continuous_oriented (e : Signs n) (i : Fin n) :
    Continuous fun u : Fin n → Vec D => oriented u e i := by
  unfold oriented
  exact continuous_if_const _ (fun _ => continuous_apply i) fun _ => (continuous_apply i).neg

/-- The signed clearance is jointly continuous in the poles, the half-widths and the point. -/
private lemma gv_continuous_clearance (e : Signs n) :
    Continuous fun q : ((Fin n → Vec D) × (Fin n → ℝ)) × Vec D =>
      clearance q.1.1 q.1.2 e q.2 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp only [clearance, Real.iInf_of_isEmpty]
    exact continuous_const
  · let f : Fin n → ((Fin n → Vec D) × (Fin n → ℝ)) × Vec D → ℝ := fun i q =>
      arcsin ⟪oriented q.1.1 e i, q.2⟫ - q.1.2 i
    have hf : (fun q : ((Fin n → Vec D) × (Fin n → ℝ)) × Vec D =>
        clearance q.1.1 q.1.2 e q.2) =
          fun q => Finset.univ.inf' Finset.univ_nonempty (f · q) := by
      funext q
      rw [Finset.inf'_univ_eq_ciInf]
      rfl
    rw [hf]
    refine Continuous.finset_inf'_apply _ fun i _ => ?_
    have h1 : Continuous fun q : ((Fin n → Vec D) × (Fin n → ℝ)) × Vec D => oriented q.1.1 e i :=
      (gv_continuous_oriented e i).comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous fun q : ((Fin n → Vec D) × (Fin n → ℝ)) × Vec D => q.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    exact (Real.continuous_arcsin.comp (h1.inner continuous_snd)).sub h2

/-- The unit sphere, written with the norm, is compact. -/
private lemma gv_isCompact_unit : IsCompact {x : Vec D | ‖x‖ = 1} := by
  have h : {x : Vec D | ‖x‖ = 1} = Metric.sphere 0 1 := by
    ext x
    simp
  rw [h]
  exact isCompact_sphere 0 1

theorem maxClearance_continuous_proved (e : Signs n) :
    Continuous fun p : (Fin n → Vec D) × (Fin n → ℝ) => maxClearance p.1 p.2 e := by
  have h : (fun p : (Fin n → Vec D) × (Fin n → ℝ) => maxClearance p.1 p.2 e) =
      fun p => sSup ((fun x => clearance p.1 p.2 e x) '' {x : Vec D | ‖x‖ = 1}) := by
    funext p
    rw [Set.image_eq_range]
    rfl
  have key : ∀ F : (Fin n → Vec D) × (Fin n → ℝ) → Vec D → ℝ,
      Continuous (fun q : ((Fin n → Vec D) × (Fin n → ℝ)) × Vec D => F q.1 q.2) →
        Continuous fun p => sSup (F p '' {x : Vec D | ‖x‖ = 1}) :=
    fun F hF => gv_isCompact_unit.continuous_sSup hF
  rw [h]
  exact key (fun p x => clearance p.1 p.2 e x) (gv_continuous_clearance e)

/-! ## Gram variations -/

/-- Cancel a one-sided inverse inside a right-associated product. -/
private lemma gv_cancel {A B : Matrix (Fin n) (Fin n) ℝ} (h : A * B = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) : A * (B * X) = X := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The real spectral theorem in transpose form: `S = V diag(μ) Vᵀ` with `V` orthogonal. -/
private lemma gv_spectral {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      S = V * Matrix.diagonal hS.eigenvalues * Vᵀ := by
  have h1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have h2 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have h3 := hS.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp] at h1 h2 h3
  exact ⟨hS.eigenvectorUnitary, h1, h2, h3⟩

/-- Simultaneous diagonalization from the factored data: `G = Q diag(d) Qᵀ`, `R² = diag(d)`,
`R⁻¹ = Ri`; then `M = Vᵀ R Qᵀ` with `Ri Qᵀ H Q Ri = V diag(λ) Vᵀ`. -/
private lemma gv_factor_of {G H Q R Ri : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ : Q * Qᵀ = 1) (hGd : G = Q * Matrix.diagonal d * Qᵀ) (hRR : R * R = Matrix.diagonal d)
    (hRRi : R * Ri = 1) (hRiR : Ri * R = 1) (hRt : Rᵀ = R) (hRit : Riᵀ = Ri) (hH : Hᵀ = H) :
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Mᵀ * M = G ∧ Mᵀ * Matrix.diagonal lam * M = H := by
  have hK : (Ri * Qᵀ * H * Q * Ri).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hRit, hH, Matrix.mul_assoc]
  obtain ⟨V, -, hV, hKV⟩ := gv_spectral hK
  obtain ⟨lam, hlam⟩ :
      ∃ lam : Fin n → ℝ, Ri * Qᵀ * H * Q * Ri = V * Matrix.diagonal lam * Vᵀ := ⟨_, hKV⟩
  refine ⟨Vᵀ * R * Qᵀ, lam, ?_, ?_⟩
  · rw [hGd]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hRt, Matrix.mul_assoc,
      gv_cancel hV]
    rw [← Matrix.mul_assoc R R, hRR]
  · calc (Vᵀ * R * Qᵀ)ᵀ * Matrix.diagonal lam * (Vᵀ * R * Qᵀ)
        = Q * R * (V * Matrix.diagonal lam * Vᵀ) * R * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hRt, Matrix.mul_assoc]
      _ = Q * R * (Ri * Qᵀ * H * Q * Ri) * R * Qᵀ := by rw [hlam]
      _ = H := by
          simp only [Matrix.mul_assoc, gv_cancel hRRi, gv_cancel hQ, gv_cancel hRiR, hQ,
            Matrix.mul_one]

/-- Simultaneous diagonalization: `G = Mᵀ M` and `H = Mᵀ diag(λ) M`. -/
private lemma gv_factor {G H : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hH : H.IsSymm) :
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Mᵀ * M = G ∧ Mᵀ * Matrix.diagonal lam * M = H := by
  obtain ⟨Q, -, hQ, hGQ⟩ := gv_spectral hG.isHermitian
  obtain ⟨d, hd, hGd⟩ :
      ∃ d : Fin n → ℝ, (∀ k, 0 < d k) ∧ G = Q * Matrix.diagonal d * Qᵀ :=
    ⟨_, hG.eigenvalues_pos, hGQ⟩
  have hsq : ∀ k, √(d k) ≠ 0 := fun k => (Real.sqrt_pos.2 (hd k)).ne'
  refine gv_factor_of (R := Matrix.diagonal fun k => √(d k))
    (Ri := Matrix.diagonal fun k => (√(d k))⁻¹) hQ hGd ?_ ?_ ?_
    (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _) hH
  · rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun k => Real.mul_self_sqrt (hd k).le)
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun k => mul_inv_cancel₀ (hsq k))
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun k => inv_mul_cancel₀ (hsq k))

/-- The varied family: the columns of `diag(√(1 + tλ)) M`. -/
private def gv_family (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    Vec n :=
  WithLp.toLp 2 fun k => √(1 + t * lam k) * M k i

private lemma gv_continuous_family (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Continuous (gv_family M lam) := by
  unfold gv_family
  refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact ((continuous_const.add (continuous_id.mul continuous_const)).sqrt).mul continuous_const

/-- For `t` near `0`, every `1 + tλ_k` is nonnegative. -/
private lemma gv_eventually_nonneg (lam : Fin n → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, 0 ≤ 1 + t * lam k := by
  refine Filter.eventually_all.2 fun k => ?_
  have hc : Continuous fun t : ℝ => 1 + t * lam k :=
    continuous_const.add (continuous_id.mul continuous_const)
  have h0 : (0 : ℝ) < 1 + 0 * lam k := by simp
  exact ((hc.tendsto 0).eventually (lt_mem_nhds h0)).mono fun t ht => ht.le

/-- Inner products of the varied family. -/
private lemma gv_inner_family (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) {t : ℝ}
    (ht : ∀ k, 0 ≤ 1 + t * lam k) (i j : Fin n) :
    ⟪gv_family M lam t i, gv_family M lam t j⟫ =
      (Mᵀ * M) i j + t * (Mᵀ * Matrix.diagonal lam * M) i j := by
  simp only [gv_family]
  rw [EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mul_diagonal, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (M k i * M k j) * Real.mul_self_sqrt (ht k)

theorem gram_variation_admissible_proved (G H : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (hG1 : ∀ i, G i i = 1) (hH : H.IsSymm) (hH0 : ∀ i, H i i = 0) :
    ∃ U : ℝ → (Fin n → Vec n), ContinuousAt U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, ‖U t i‖ = 1) ∧ gram (U t) = G + t • H := by
  obtain ⟨M, lam, hM1, hM2⟩ := gv_factor hG hH
  refine ⟨gv_family M lam, (gv_continuous_family M lam).continuousAt, ?_⟩
  filter_upwards [gv_eventually_nonneg lam] with t ht
  have hinner : ∀ i j, ⟪gv_family M lam t i, gv_family M lam t j⟫ = G i j + t * H i j := by
    intro i j
    rw [gv_inner_family M lam ht, hM1, hM2]
  refine ⟨fun i => ?_, ?_⟩
  · have h := hinner i i
    rw [hG1, hH0, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · ext i j
    rw [gram, Matrix.of_apply, hinner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

end TightFrameZones
