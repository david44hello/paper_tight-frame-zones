/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith

/-! # Theorem 2.2, first assertion: `Φ ≥ n arcsin([1 - D]_+ / √T)` -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### Sums over all sign patterns -/

private theorem signVec_mul_self (e : Signs n) (i : Fin n) : signVec e i * signVec e i = 1 := by
  unfold signVec
  split <;> norm_num

/-- Flip the sign at `i`. -/
private def flipAt (i : Fin n) (e : Signs n) : Signs n := Function.update e i (!e i)

private theorem flipAt_involutive (i : Fin n) : Function.Involutive (flipAt i) := by
  intro e
  funext k
  by_cases h : k = i
  · subst h
    simp [flipAt]
  · simp [flipAt, h]

private theorem signVec_flipAt_self (i : Fin n) (e : Signs n) :
    signVec (flipAt i e) i = -signVec e i := by
  unfold signVec flipAt
  cases e i <;> simp

private theorem signVec_flipAt_ne {i j : Fin n} (h : j ≠ i) (e : Signs n) :
    signVec (flipAt i e) j = signVec e j := by
  simp [signVec, flipAt, h]

/-- `∑_s s_i s_j = 2^n δ_ij`. -/
private theorem sum_signs_mul (i j : Fin n) :
    ∑ e : Signs n, signVec e i * signVec e j = if i = j then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [signVec_mul_self, Signs]
  · have hflip : ∑ e : Signs n, signVec e i * signVec e j =
        ∑ e : Signs n, signVec (flipAt i e) i * signVec (flipAt i e) j :=
      (Equiv.sum_comp ((flipAt_involutive i).toPerm _) _).symm
    have hneg : ∑ e : Signs n, signVec (flipAt i e) i * signVec (flipAt i e) j =
        -∑ e : Signs n, signVec e i * signVec e j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [signVec_flipAt_self, signVec_flipAt_ne (Ne.symm h)]
      ring
    linarith

/-- `∑_s (∑_i a_i s_i)² = 2^n ∑_i a_i²`. -/
private theorem sum_signs_sq (a : Fin n → ℝ) :
    ∑ e : Signs n, (∑ i, a i * signVec e i) ^ 2 = 2 ^ n * ∑ i, a i ^ 2 := by
  calc ∑ e : Signs n, (∑ i, a i * signVec e i) ^ 2
      = ∑ e : Signs n, ∑ i, ∑ j, a i * a j * (signVec e i * signVec e j) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, a i * a j * ∑ e : Signs n, signVec e i * signVec e j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = 2 ^ n * ∑ i, a i ^ 2 := by
        simp only [sum_signs_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- Cauchy–Schwarz: `(∑_i a_i s_i)² ≤ n ∑_i a_i²`. -/
private theorem sq_sum_signs_le (a : Fin n → ℝ) (e : Signs n) :
    (∑ i, a i * signVec e i) ^ 2 ≤ n * ∑ i, a i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => a i * signVec e i)
  simpa [mul_pow, sq (signVec e _), signVec_mul_self] using h

/-- `[1 - mean d]_+ ≤ mean [1 - d]_+`. -/
private theorem pos_mean_le (d : Signs n → ℝ) :
    pos (1 - (∑ e, d e) / 2 ^ n) ≤ (∑ e, pos (1 - d e)) / 2 ^ n := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hc : ∑ _e : Signs n, (1 : ℝ) = 2 ^ n := by simp [Signs]
  have hmean : 1 - (∑ e, d e) / 2 ^ n = (∑ e, (1 - d e)) / 2 ^ n := by
    rw [Finset.sum_sub_distrib, hc]
    field_simp
  refine max_le ?_ (div_nonneg (Finset.sum_nonneg fun e _ => le_max_right _ _) hN.le)
  rw [hmean]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => le_max_left _ _) hN.le

/-- `4 n³ ≤ (2^n)²` for `n ≥ 4`, i.e. `2^(n-1) ≥ n^(3/2)`. -/
private theorem four_mul_cube_le (hn : 4 ≤ n) : 4 * n ^ 3 ≤ (2 ^ n) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m, mul_pow]
    nlinarith

/-! ### The witness (eq. (5)) -/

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

/-! ### Jensen for the sine (the unnumbered step after eq. (5)) -/

/-- Concavity of `sin` on `[0, L]`, with the remaining weight on `α`. -/
private theorem sum_sin_le {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e ≤ 1) {α : ℝ} (hα : 0 ≤ α) (hαL : α ≤ L) (hr : ∀ e, 0 ≤ r e)
    (hrL : ∀ e, α + r e ≤ L) :
    ∑ e, w e * sin (α + r e) ≤ sin (α + ∑ e, w e * r e) := by
  have hLπ : L ≤ π := by unfold L; linarith [pi_pos]
  let W : Option ι → ℝ := fun o => o.elim (1 - ∑ e, w e) w
  let p : Option ι → ℝ := fun o => o.elim α (fun e => α + r e)
  have hW : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ W o := by
    rintro (_ | e) _
    · simp only [W, Option.elim_none]
      linarith
    · exact hw e
  have hW1 : ∑ o, W o = 1 := by
    simp only [Fintype.sum_option, W, Option.elim_none, Option.elim_some]
    ring
  have hp : ∀ o ∈ (Finset.univ : Finset (Option ι)), p o ∈ Icc 0 π := by
    rintro (_ | e) _
    · exact ⟨hα, hαL.trans hLπ⟩
    · exact ⟨by simp only [p, Option.elim_some]; linarith [hr e],
        (hrL e).trans hLπ⟩
  have hJ := strictConcaveOn_sin_Icc.concaveOn.le_map_sum hW hW1 hp
  simp only [Fintype.sum_option, W, p, Option.elim_none, Option.elim_some, smul_eq_mul] at hJ
  have harg : (1 - ∑ e, w e) * α + ∑ e, w e * (α + r e) = α + ∑ e, w e * r e := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [harg] at hJ
  have hsα : 0 ≤ (1 - ∑ e, w e) * sin α :=
    mul_nonneg (by linarith) (sin_nonneg_of_nonneg_of_le_pi hα (hαL.trans hLπ))
  linarith

/-! ### The center `z_s = F⁻¹ U s` -/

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

/-- `‖z_s‖² = ∑_k (∑_i M_ki s_i)²` with `M = F⁻¹ U`. -/
private theorem norm_center_sq (u : Fin n → Vec D) (e : Signs n) :
    ‖center u e‖ ^ 2 =
      ∑ k, (∑ i, ((frameMatrix u)⁻¹ * poleMatrix u) k i * signVec e i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- `∑_{k,i} M_ki² = tr F⁻¹` when `F` is invertible. -/
private theorem frobenius_eq_trace (u : Fin n → Vec D) (h : IsUnit (frameMatrix u).det) :
    ∑ k, ∑ i, ((frameMatrix u)⁻¹ * poleMatrix u) k i ^ 2 = (frameMatrix u)⁻¹.trace := by
  set G := (frameMatrix u)⁻¹
  set M := G * poleMatrix u
  have hMM : M * M.transpose = G.transpose := by
    calc M * M.transpose = G * (poleMatrix u * (poleMatrix u).transpose) * G.transpose := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G.transpose := by
          rw [show poleMatrix u * (poleMatrix u).transpose = frameMatrix u from rfl,
            Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
  rw [← Matrix.trace_transpose G, ← hMM]
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- `∑_s ℓ_s² = 2^n T`. -/
private theorem sum_norm_center_sq (u : Fin n → Vec D) (h : IsUnit (frameMatrix u).det) :
    ∑ e : Signs n, ‖center u e‖ ^ 2 = 2 ^ n * (frameMatrix u)⁻¹.trace := by
  simp only [norm_center_sq]
  rw [Finset.sum_comm, ← frobenius_eq_trace u h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => sum_signs_sq _

/-- `ℓ_s² ≤ n T`. -/
private theorem norm_center_sq_le (u : Fin n → Vec D) (h : IsUnit (frameMatrix u).det)
    (e : Signs n) : ‖center u e‖ ^ 2 ≤ n * (frameMatrix u)⁻¹.trace := by
  rw [norm_center_sq, ← frobenius_eq_trace u h, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => sq_sum_signs_le _ e

/-- The frame operator `F = U U^T` is invertible when the poles span. -/
private theorem isUnit_det_frame (u : Fin n → Vec D)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) : IsUnit (frameMatrix u).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- `v^T F v = ‖U^T v‖² = 0`, so `U^T v = 0`
  set w := (poleMatrix u).transpose.mulVec v
  have hvw : v ⬝ᵥ (frameMatrix u).mulVec v = w ⬝ᵥ w := by
    rw [frameMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hw : w = 0 := dotProduct_self_eq_zero.mp (by rw [← hvw, hv, dotProduct_zero])
  -- so `x = v` is orthogonal to every pole, hence to their span `Vec D`
  set x : Vec D := WithLp.toLp 2 v
  have hux (i : Fin n) : ⟪x, u i⟫ = 0 := by
    have := congrFun hw i
    simpa [w, x, Matrix.mulVec, dotProduct, poleMatrix, PiLp.inner_apply, mul_comm] using this
  have hf : innerₛₗ ℝ x = 0 :=
    LinearMap.ext_on_range hspan fun i => by simp [innerₛₗ_apply_apply, hux i]
  have hx : x = 0 := by simpa using LinearMap.congr_fun hf x
  exact hv0 (by simpa [x] using congrArg WithLp.ofLp hx)

/-! ### The weights `w_s = ℓ_s / (2^n √T)` -/

private theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

/-- `∑_s ℓ_s ≤ 2^n √T`. -/
private theorem sum_norm_center_le (u : Fin n → Vec D) (h : IsUnit (frameMatrix u).det) :
    ∑ e : Signs n, ‖center u e‖ ≤ 2 ^ n * √(frameMatrix u)⁻¹.trace := by
  have hT : 0 ≤ (frameMatrix u)⁻¹.trace := by
    rw [← frobenius_eq_trace u h]
    positivity
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun e : Signs n => ‖center u e‖)
  rw [sum_norm_center_sq u h, Finset.card_univ] at hcs
  have hcard : (Fintype.card (Signs n) : ℝ) = 2 ^ n := by simp [Signs]
  rw [hcard] at hcs
  refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
  rw [mul_pow, sq_sqrt hT]
  linarith

/-- `2 n ℓ_s ≤ 2^n √T`, i.e. `w_s ≤ 1/(2n)`. -/
private theorem two_n_norm_center_le (hn : 4 ≤ n) (u : Fin n → Vec D)
    (h : IsUnit (frameMatrix u).det) (e : Signs n) :
    2 * n * ‖center u e‖ ≤ 2 ^ n * √(frameMatrix u)⁻¹.trace := by
  have hT : 0 ≤ (frameMatrix u)⁻¹.trace := by
    rw [← frobenius_eq_trace u h]
    positivity
  have h4 : (4 * n ^ 3 : ℝ) ≤ (2 ^ n) ^ 2 := by exact_mod_cast four_mul_cube_le hn
  have hℓ := norm_center_sq_le u h e
  refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hT]
  calc (2 : ℝ) ^ 2 * n ^ 2 * ‖center u e‖ ^ 2 = 4 * n ^ 2 * ‖center u e‖ ^ 2 := by norm_num
    _ ≤ 4 * n ^ 2 * (n * (frameMatrix u)⁻¹.trace) :=
        mul_le_mul_of_nonneg_left hℓ (by positivity)
    _ = 4 * n ^ 3 * (frameMatrix u)⁻¹.trace := by ring
    _ ≤ (2 ^ n) ^ 2 * (frameMatrix u)⁻¹.trace := mul_le_mul_of_nonneg_right h4 hT

/-! ### Theorem 2.2, first assertion -/

/-- `n arcsin([1 - D]_+ / √T) ≤ total`. -/
private theorem arcsin_bound_le_total (hn : 4 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hdet : IsUnit (frameMatrix u).det) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    n * arcsin (pos (1 - meanSupError u) / √(frameMatrix u)⁻¹.trace) ≤
      total u (common n α) := by
  have hn1 : 1 ≤ n := by omega
  set T := (frameMatrix u)⁻¹.trace
  set y0 := pos (1 - meanSupError u) / √T
  set r : Signs n → ℝ := fun e => radius u (common n α) e
  have htot : total u (common n α) = n * α + (∑ e, r e) / 2 := by
    simp [total, common, r]
  have hnα : 0 ≤ (n : ℝ) * α := by positivity
  have hr0 (e : Signs n) : 0 ≤ r e := radius_nonneg _ _ _
  -- trivial case: the arcsine is not positive
  rcases le_or_gt y0 0 with hy0 | hy0
  · have : (n : ℝ) * arcsin y0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (arcsin_nonpos.mpr hy0)
    rw [htot]
    have : 0 ≤ (∑ e, r e) / 2 := div_nonneg (Finset.sum_nonneg fun e _ => hr0 e) (by norm_num)
    linarith
  -- then `√T > 0`
  have hsT : 0 < √T := by
    by_contra hs
    have hs0 : √T = 0 := le_antisymm (not_lt.mp hs) (sqrt_nonneg T)
    simp [y0, hs0] at hy0
  -- the weights
  set c := (2 : ℝ) ^ n * √T
  have hc : 0 < c := by positivity
  set ℓ : Signs n → ℝ := fun e => ‖center u e‖
  set w : Signs n → ℝ := fun e => ℓ e / c
  have hw0 (e : Signs n) : 0 ≤ w e := div_nonneg (norm_nonneg _) hc.le
  have hw1 : ∑ e, w e ≤ 1 := by
    simp only [w, ← Finset.sum_div]
    exact (div_le_one hc).mpr (sum_norm_center_le u hdet)
  have hwn (e : Signs n) : w e ≤ 1 / (2 * n) := by
    have hnpos : (0 : ℝ) < 2 * n := by positivity
    rw [div_le_div_iff₀ hc hnpos, one_mul, mul_comm]
    exact two_n_norm_center_le hn u hdet e
  -- (5), averaged: `y0 ≤ ∑_s w_s sin(α + r_s)`
  have hwit (e : Signs n) :
      pos (1 - supNorm ((kernelProjection u).mulVec (signVec e))) ≤ ℓ e * sin (α + r e) :=
    witness_bound hn1 u hu hα hαL e (center u e) _ (signed_center u e)
  have havg : y0 ≤ ∑ e, w e * sin (α + r e) := by
    have h1 := (pos_mean_le (fun e => supNorm ((kernelProjection u).mulVec (signVec e)))).trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => hwit e) (by positivity))
    have h2 : ∑ e, w e * sin (α + r e) = ((∑ e, ℓ e * sin (α + r e)) / 2 ^ n) / √T := by
      rw [div_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by simp only [w]; ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 hsT.le
  -- Jensen
  have hrL (e : Signs n) : α + r e ≤ L := by
    have := radius_add_le (u := u) (e := e) (β := common n α) (fun _ => hαL) ⟨0, hn1⟩
    simp only [common] at this
    simp only [r]
    linarith
  set m := α + ∑ e, w e * r e
  have hsin : y0 ≤ sin m := havg.trans (sum_sin_le w r hw0 hw1 hα hαL hr0 hrL)
  have hm0 : 0 ≤ m := by
    have := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => mul_nonneg (hw0 e) (hr0 e)
    linarith
  have harc : arcsin y0 ≤ m := by
    by_cases hmL : m ≤ π / 2
    · calc arcsin y0 ≤ arcsin (sin m) := arcsin_le_arcsin hsin
        _ = m := arcsin_sin (by linarith [pi_pos]) hmL
    · exact (arcsin_le_pi_div_two y0).trans (le_of_not_ge hmL)
  -- `m ≤ α + (∑ r_s)/(2n) = total / n`
  have hmn : m ≤ α + (∑ e, r e) / (2 * n) := by
    have : ∑ e, w e * r e ≤ ∑ e, 1 / (2 * n) * r e :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hwn e) (hr0 e)
    rw [← Finset.mul_sum] at this
    simp only [m]
    rw [show (∑ e, r e) / (2 * n) = 1 / (2 * n) * ∑ e, r e by ring]
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [htot]
  calc (n : ℝ) * arcsin y0 ≤ n * (α + (∑ e, r e) / (2 * n)) :=
        mul_le_mul_of_nonneg_left (harc.trans hmn) hnpos.le
    _ = n * α + (∑ e, r e) / 2 := by field_simp

theorem theorem_2_2_phi_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hn : 4 ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
      (n * arcsin (pos (1 - meanSupError u) / Real.sqrt (frameMatrix u)⁻¹.trace)) :=
  phiAtLeast_of_le_total hD (by omega) hu (fun _ => hα) (fun _ => hαL)
    (arcsin_bound_le_total hn u hu (isUnit_det_frame u hspan) α hα hαL)

end TightFrameZones
