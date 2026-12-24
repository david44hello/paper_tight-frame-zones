/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Frame
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Matrix.Mul

/-! # Theorem 3.1, the Gram variation: the calculus steps

The local inverse of `f(t) = ∑ a_i sin(β_i + t)`, the one-sided derivative of a sum of smooth
bounds and positive parts, and the separation step that makes a weighted sum of rank-one
matrices diagonal. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set Filter Topology Asymptotics
open scoped BigOperators

/-! ## The local inverse of `f_s` -/

/-- `f(t) = ∑ a_i sin(β_i + t)`. -/
private def sinSum {n : ℕ} (a β : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, a i * sin (β i + t)

/-- `f'(t) = ∑ a_i cos(β_i + t)`. -/
private def cosSum {n : ℕ} (a β : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, a i * cos (β i + t)

private theorem sinSum_hasStrictDerivAt {n : ℕ} (a β : Fin n → ℝ) (t : ℝ) :
    HasStrictDerivAt (sinSum a β) (cosSum a β t) t := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasStrictDerivAt (fun t => a i * sin (β i + t)) (a i * cos (β i + t)) t := by
    intro i _
    have h1 : HasStrictDerivAt (fun t => β i + t) 1 t :=
      (hasStrictDerivAt_id (x := t)).const_add (β i)
    have h2 := ((Real.hasStrictDerivAt_sin (β i + t)).comp t h1).const_mul (a i)
    simpa [Function.comp_def] using h2
  show HasStrictDerivAt (fun t => ∑ i, a i * sin (β i + t)) (∑ i, a i * cos (β i + t)) t
  exact HasStrictDerivAt.fun_sum h

private theorem cosSum_continuous {n : ℕ} (a β : Fin n → ℝ) : Continuous (cosSum a β) := by
  show Continuous fun t => ∑ i, a i * cos (β i + t)
  exact continuous_finsetSum _ fun i _ => by fun_prop

/-- Inverting `f_s` locally: a local inverse `b` with `b(1) = r`, its strict derivative, the
local upper-bound property and the derivative along `√(1 + τc)`. -/
theorem local_inverse_bound_proved {n : ℕ} (a β : Fin n → ℝ) (r : ℝ)
    (hf : ∑ i, a i * sin (β i + r) = 1) (hf' : 0 < ∑ i, a i * cos (β i + r)) :
    ∃ b : ℝ → ℝ, b 1 = r ∧
      (∀ᶠ y in 𝓝 (1 : ℝ), ∑ i, a i * sin (β i + b y) = y) ∧
      (∀ᶠ t in 𝓝 r, b (∑ i, a i * sin (β i + t)) = t) ∧
      HasStrictDerivAt b (∑ i, a i * cos (β i + r))⁻¹ 1 ∧
      (∀ c : ℝ, HasDerivAt (fun τ => b (Real.sqrt (1 + τ * c)))
        (c / (2 * ∑ i, a i * cos (β i + r))) 0) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (1, r), ∑ i, a i * sin (β i + p.2) ≤ p.1 → p.2 ≤ b p.1 := by
  have hs := sinSum_hasStrictDerivAt a β r
  have hpos' : 0 < cosSum a β r := hf'
  have hne : cosSum a β r ≠ 0 := hpos'.ne'
  have hf1 : sinSum a β r = 1 := hf
  set b := hs.localInverse (sinSum a β) (cosSum a β r) r hne with hb_def
  have hleft : ∀ᶠ t in 𝓝 r, b (sinSum a β t) = t := hs.eventually_left_inverse hne
  have hright : ∀ᶠ y in 𝓝 (1 : ℝ), sinSum a β (b y) = y := by
    have h := hs.eventually_right_inverse hne
    rwa [hf1] at h
  have hb1 : b 1 = r := by
    have h := hleft.self_of_nhds
    rwa [hf1] at h
  have hder : HasStrictDerivAt b (cosSum a β r)⁻¹ 1 := by
    have h := hs.to_localInverse hne
    rwa [hf1] at h
  have hderb : HasDerivAt b (cosSum a β r)⁻¹ 1 := hder.hasDerivAt
  refine ⟨b, hb1, hright, hleft, hder, fun c => ?_, ?_⟩
  · -- the chain rule along `τ ↦ √(1 + τ c)`
    have hin : HasDerivAt (fun τ : ℝ => 1 + τ * c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
    have hg : HasDerivAt (fun τ : ℝ => Real.sqrt (1 + τ * c))
        (c / (2 * Real.sqrt (1 + 0 * c))) 0 := hin.sqrt (by norm_num)
    have hderb' : HasDerivAt b (cosSum a β r)⁻¹ (Real.sqrt (1 + 0 * c)) := by
      rw [show (1 : ℝ) + 0 * c = 1 by ring, Real.sqrt_one]
      exact hderb
    have hcomp := hderb'.comp 0 hg
    have hval : (cosSum a β r)⁻¹ * (c / (2 * Real.sqrt (1 + 0 * c))) =
        c / (2 * ∑ i, a i * cos (β i + r)) := by
      rw [show (1 : ℝ) + 0 * c = 1 by ring, Real.sqrt_one, mul_one]
      change (cosSum a β r)⁻¹ * (c / 2) = c / (2 * cosSum a β r)
      field_simp
    rw [← hval]
    exact hcomp
  · -- `f` is strictly increasing near `r`, and `b` stays there
    have hpos : ∀ᶠ t in 𝓝 r, 0 < cosSum a β t :=
      ((cosSum_continuous a β).tendsto r).eventually (lt_mem_nhds hpos')
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpos
    have hmono : StrictMonoOn (sinSum a β) (Ioo (r - ε) (r + ε)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · exact fun t _ => (sinSum_hasStrictDerivAt a β t).hasDerivAt.continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        rw [(sinSum_hasStrictDerivAt a β t).hasDerivAt.deriv]
        apply hball
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [ht.1, ht.2]
    have hIr : ∀ᶠ t in 𝓝 r, t ∈ Ioo (r - ε) (r + ε) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hbI : ∀ᶠ y in 𝓝 (1 : ℝ), b y ∈ Ioo (r - ε) (r + ε) := by
      have hI : Ioo (r - ε) (r + ε) ∈ 𝓝 (b 1) := by
        rw [hb1]
        exact Ioo_mem_nhds (by linarith) (by linarith)
      exact hderb.continuousAt.preimage_mem_nhds hI
    rw [nhds_prod_eq]
    filter_upwards [(hbI.and hright).prod_mk hIr] with p hp hle
    obtain ⟨⟨hbp, hfb⟩, hp2⟩ := hp
    have hle' : sinSum a β p.2 ≤ sinSum a β (b p.1) := by
      rw [hfb]
      exact hle
    exact (hmono.le_iff_le hp2 hbp).1 hle'

/-! ## The one-sided derivative of the bound sum -/

/-- `[·]_+` is `1`-Lipschitz. -/
private theorem pos_sub_pos_le (x y : ℝ) : |pos x - pos y| ≤ |x - y| :=
  abs_max_sub_max_le_abs x y 0

/-- The right derivative of `[φ]_+` at a zero of `φ` is `[φ'(0)]_+`. -/
private theorem pos_hasDerivWithinAt {φ : ℝ → ℝ} {c : ℝ} (hφ : HasDerivAt φ c 0)
    (h0 : φ 0 = 0) : HasDerivWithinAt (fun τ => pos (φ τ)) (pos c) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have hφo := (hasDerivAt_iff_isLittleO.1 hφ).mono (nhdsWithin_le_nhds (s := Ici 0))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hφo
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : (0 : ℝ) ≤ τ := hτ
  have hpos0 : pos 0 = 0 := max_self 0
  have hhom : τ * pos c = pos (τ * c) := by
    unfold pos
    rw [mul_max_of_nonneg _ _ hτ0, mul_zero]
  simp only [h0, hpos0, sub_zero, smul_eq_mul, one_mul, Real.norm_eq_abs]
  rw [hhom]
  exact pos_sub_pos_le _ _

/-- The stationarity of the bound sum along one direction. -/
theorem stationarity_box_proved {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Finset ι)
    (φ : ι → ℝ → ℝ) (c : ι → ℝ)
    (hφ : ∀ s, HasDerivAt (φ s) (c s) 0) (hZ : ∀ s ∈ Z, φ s 0 = 0) :
    HasDerivWithinAt (fun τ => ∑ s, if s ∈ Z then pos (φ s τ) else φ s τ)
        (∑ s, if s ∈ Z then pos (c s) else c s) (Ici 0) 0 ∧
      IsGreatest {x | ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
        x = ∑ s, t s * c s} (∑ s, if s ∈ Z then pos (c s) else c s) ∧
      ∀ Ψ : ℝ → ℝ, (∀ᶠ τ in 𝓝 (0 : ℝ), Ψ 0 ≤ Ψ τ) →
        (∀ᶠ τ in 𝓝 (0 : ℝ), Ψ τ ≤ ∑ s, if s ∈ Z then pos (φ s τ) else φ s τ) →
        Ψ 0 = (∑ s, if s ∈ Z then pos (φ s 0) else φ s 0) →
        0 ≤ ∑ s, (if s ∈ Z then pos (c s) else c s) ∧
          ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
            0 ≤ ∑ s, t s * c s := by
  have hder : HasDerivWithinAt (fun τ => ∑ s, if s ∈ Z then pos (φ s τ) else φ s τ)
      (∑ s, if s ∈ Z then pos (c s) else c s) (Ici 0) 0 := by
    apply HasDerivWithinAt.fun_sum
    intro s _
    by_cases hs : s ∈ Z
    · simp only [hs, ↓reduceIte]
      exact pos_hasDerivWithinAt (hφ s) (hZ s hs)
    · simp only [hs, ↓reduceIte]
      exact (hφ s).hasDerivWithinAt
  -- the box maximizer
  let t₀ : ι → ℝ := fun s => if s ∈ Z then (if 0 < c s then 1 else 0) else 1
  have ht₀1 : ∀ s, s ∉ Z → t₀ s = 1 := fun s hs => by simp [t₀, hs]
  have ht₀Z : ∀ s ∈ Z, 0 ≤ t₀ s ∧ t₀ s ≤ 1 := fun s hs => by
    by_cases hc : 0 < c s <;> simp [t₀, hs, hc]
  have ht₀sum : ∑ s, t₀ s * c s = ∑ s, if s ∈ Z then pos (c s) else c s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ Z
    · by_cases hc : 0 < c s
      · simp [t₀, hs, hc, pos, max_eq_left hc.le]
      · simp [t₀, hs, hc, pos, max_eq_right (not_lt.mp hc)]
    · simp [t₀, hs]
  have hgreat : IsGreatest {x | ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧
      (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧ x = ∑ s, t s * c s}
      (∑ s, if s ∈ Z then pos (c s) else c s) := by
    refine ⟨⟨t₀, ht₀1, ht₀Z, ht₀sum.symm⟩, ?_⟩
    rintro x ⟨t, ht1, htZ, rfl⟩
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : s ∈ Z
    · simp only [hs, ↓reduceIte, pos]
      obtain ⟨h0, h1⟩ := htZ s hs
      rcases le_or_gt 0 (c s) with hc | hc
      · rw [max_eq_left hc]
        nlinarith
      · rw [max_eq_right hc.le]
        nlinarith
    · simp [hs, ht1 s hs]
  refine ⟨hder, hgreat, fun Ψ hmin hdom heq => ?_⟩
  -- nonnegativity of the right derivative at a local minimum
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hder
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne h1 (Ne.symm h2)
    · intro h
      exact ⟨h.le, h.ne'⟩
  rw [hset] at hslope
  have hM0 : 0 ≤ ∑ s, (if s ∈ Z then pos (c s) else c s) := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [hmin.filter_mono nhdsWithin_le_nhds, hdom.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with τ h1 h2 h3
    have hτ : (0 : ℝ) < τ := h3
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith)
    show 0 ≤ (∑ s, if s ∈ Z then pos (φ s τ) else φ s τ) -
      (∑ s, if s ∈ Z then pos (φ s 0) else φ s 0)
    linarith
  exact ⟨hM0, t₀, ht₀1, ht₀Z, by rw [ht₀sum]; exact hM0⟩

/-! ## Separation: a diagonal weighted sum of rank-one matrices -/

/-- The weighted sum `∑_s t_s q_s v_si v_sj`. -/
private def wsum {ι κ : Type*} [Fintype ι] (q : ι → ℝ) (v : ι → κ → ℝ) (t : ι → ℝ)
    (i j : κ) : ℝ :=
  ∑ s, t s * q s * v s i * v s j

/-- Its off-diagonal energy `∑_{i ≠ j} M_ij²`. -/
private def offEnergy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (q : ι → ℝ)
    (v : ι → κ → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else wsum q v t i j ^ 2

/-- The off-diagonal pairing `∑_{i ≠ j} M_ij M'_ij`. -/
private def offPair {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (q : ι → ℝ)
    (v : ι → κ → ℝ) (t t' : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else wsum q v t i j * wsum q v t' i j

/-- The box of weights: `1` off `Z`, in `[0, 1]` on `Z`. -/
private def weightBox {ι : Type*} (Z : Finset ι) : Set (ι → ℝ) :=
  {t | (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1)}

private theorem wsum_symm {ι κ : Type*} [Fintype ι] (q : ι → ℝ) (v : ι → κ → ℝ)
    (t : ι → ℝ) (i j : κ) : wsum q v t i j = wsum q v t j i :=
  Finset.sum_congr rfl fun s _ => by ring

private theorem wsum_line {ι κ : Type*} [Fintype ι] (q : ι → ℝ) (v : ι → κ → ℝ)
    (t t' : ι → ℝ) (lam : ℝ) (i j : κ) :
    wsum q v (fun s => t s + lam * (t' s - t s)) i j =
      wsum q v t i j + lam * (wsum q v t' i j - wsum q v t i j) := by
  simp only [wsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem quad_form {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℝ)
    (v : ι → κ → ℝ) (t : ι → ℝ) (H : Matrix κ κ ℝ) :
    ∑ s, t s * q s * (v s ⬝ᵥ H.mulVec (v s)) = ∑ i, ∑ j, H i j * wsum q v t i j := by
  calc ∑ s, t s * q s * (v s ⬝ᵥ H.mulVec (v s))
      = ∑ s, ∑ i, ∑ j, H i j * (t s * q s * v s i * v s j) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ s, ∑ j, H i j * (t s * q s * v s i * v s j) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ s, H i j * (t s * q s * v s i * v s j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, H i j * wsum q v t i j := by
        simp only [wsum, Finset.mul_sum]

private theorem offEnergy_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (q : ι → ℝ) (v : ι → κ → ℝ) (t : ι → ℝ) : 0 ≤ offEnergy q v t :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

private theorem energy_line {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (q : ι → ℝ) (v : ι → κ → ℝ) (t t' : ι → ℝ) (lam : ℝ) :
    offEnergy q v (fun s => t s + lam * (t' s - t s)) =
      offEnergy q v t + 2 * lam * (offPair q v t t' - offEnergy q v t) +
        lam ^ 2 * ∑ i, ∑ j, if i = j then (0 : ℝ) else
          (wsum q v t' i j - wsum q v t i j) ^ 2 := by
  have key : ∀ i j, (if i = j then (0 : ℝ) else
      (wsum q v t i j + lam * (wsum q v t' i j - wsum q v t i j)) ^ 2) =
      (if i = j then 0 else wsum q v t i j ^ 2) +
        2 * lam * ((if i = j then 0 else wsum q v t i j * wsum q v t' i j) -
          (if i = j then 0 else wsum q v t i j ^ 2)) +
        lam ^ 2 * (if i = j then 0 else (wsum q v t' i j - wsum q v t i j) ^ 2) := by
    intro i j
    split_ifs <;> ring
  calc offEnergy q v (fun s => t s + lam * (t' s - t s))
      = ∑ i, ∑ j, ((if i = j then 0 else wsum q v t i j ^ 2) +
          2 * lam * ((if i = j then 0 else wsum q v t i j * wsum q v t' i j) -
            (if i = j then 0 else wsum q v t i j ^ 2)) +
          lam ^ 2 * (if i = j then 0 else (wsum q v t' i j - wsum q v t i j) ^ 2)) := by
        simp only [offEnergy, wsum_line]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, offEnergy,
          offPair]

/-- The separation step: one box weight makes `∑_s t_s q_s v_s v_sᵀ` diagonal. -/
theorem offdiag_stationary_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Finset ι) (q : ι → ℝ) (v : ι → κ → ℝ)
    (h : ∀ H : Matrix κ κ ℝ, H.IsSymm → (∀ i, H i i = 0) →
      ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
        0 ≤ ∑ s, t s * q s * (v s ⬝ᵥ H.mulVec (v s))) :
    ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
      ∀ i j, i ≠ j → ∑ s, t s * q s * v s i * v s j = 0 := by
  classical
  have hBc : IsCompact (weightBox Z) := by
    have hB : weightBox Z = Icc (fun s => if s ∈ Z then (0 : ℝ) else 1) (fun _ => 1) := by
      ext t
      simp only [weightBox, mem_ofPred_eq, mem_Icc, Pi.le_def]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun s => ?_, fun s => ?_⟩
        · by_cases hs : s ∈ Z
          · simp [hs, (h2 s hs).1]
          · simp [hs, h1 s hs]
        · by_cases hs : s ∈ Z
          · exact (h2 s hs).2
          · exact (h1 s hs).le
      · rintro ⟨h1, h2⟩
        refine ⟨fun s hs => le_antisymm (h2 s) (by simpa [hs] using h1 s),
          fun s hs => ⟨by simpa [hs] using h1 s, h2 s⟩⟩
    rw [hB]
    exact isCompact_Icc
  have hBne : (weightBox Z).Nonempty :=
    ⟨fun _ => 1, fun _ _ => rfl, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hcont : Continuous (offEnergy q v) := by
    unfold offEnergy wsum
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    by_cases hij : i = j
    · have hzero : (fun t : ι → ℝ => if i = j then (0 : ℝ) else
          (∑ s, t s * q s * v s i * v s j) ^ 2) = fun _ => 0 :=
        funext fun _ => ite_eq_left hij
      rw [hzero]
      exact continuous_const
    · simp only [hij, ↓reduceIte]
      fun_prop
  obtain ⟨t, htB, hmin⟩ := hBc.exists_isMinOn hBne hcont.continuousOn
  have htB' : (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) := htB
  refine ⟨t, htB'.1, htB'.2, ?_⟩
  have hE0 : offEnergy q v t = 0 := by
    by_contra hne
    have hEpos : 0 < offEnergy q v t := lt_of_le_of_ne (offEnergy_nonneg q v t) (Ne.symm hne)
    -- the separating direction `H = -offdiag(M_t)`
    let H : Matrix κ κ ℝ := Matrix.of fun i j => if i = j then 0 else -wsum q v t i j
    have hHsymm : H.IsSymm := Matrix.IsSymm.ext fun i j => by
      by_cases hij : i = j
      · subst hij
        rfl
      · simp only [H, Matrix.of_apply, ite_eq_right (Ne.symm hij), ite_eq_right hij,
          wsum_symm q v t j i]
    have hH0 : ∀ i, H i i = 0 := fun i => by simp [H]
    obtain ⟨t', ht'1, ht'Z, ht'⟩ := h H hHsymm hH0
    rw [quad_form] at ht'
    have hHP : ∑ i, ∑ j, H i j * wsum q v t' i j = -offPair q v t t' := by
      simp only [offPair, H, Matrix.of_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hpair : offPair q v t t' ≤ 0 := by linarith
    -- move toward `t'` by `λ = E / (K + E)`
    have hK0 : 0 ≤ ∑ i, ∑ j, if i = j then (0 : ℝ) else
        (wsum q v t' i j - wsum q v t i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    set K := ∑ i, ∑ j, if i = j then (0 : ℝ) else
      (wsum q v t' i j - wsum q v t i j) ^ 2 with hK
    set E := offEnergy q v t with hE
    have hKE : 0 < K + E := by linarith
    set lam := E / (K + E) with hlam
    have hlam0 : 0 < lam := div_pos hEpos hKE
    have hlam1 : lam ≤ 1 := (div_le_one hKE).2 (by linarith)
    have hlamK : lam * K ≤ E := by
      rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hKE]
      nlinarith [sq_nonneg E]
    have htlB : (fun s => t s + lam * (t' s - t s)) ∈ weightBox Z := by
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · simp [htB'.1 s hs, ht'1 s hs]
      · obtain ⟨a0, a1⟩ := htB'.2 s hs
        obtain ⟨b0, b1⟩ := ht'Z s hs
        constructor <;> nlinarith
    have hline := energy_line q v t t' lam
    have hlt : offEnergy q v (fun s => t s + lam * (t' s - t s)) < E := by
      rw [hline]
      nlinarith [mul_le_mul_of_nonneg_left hlamK hlam0.le, mul_pos hlam0 hEpos,
        mul_nonpos_of_nonneg_of_nonpos hlam0.le hpair]
    exact absurd (isMinOn_iff.mp hmin _ htlB) (not_le.mpr hlt)
  intro i j hij
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity)).1 hE0 i (Finset.mem_univ _)
  have hij2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
    split_ifs <;> positivity)).1 hrow j (Finset.mem_univ _)
  simp only [hij, ↓reduceIte] at hij2
  exact (pow_eq_zero_iff two_ne_zero).1 hij2

end TightFrameZones
