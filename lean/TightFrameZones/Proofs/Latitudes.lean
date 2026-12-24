/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TightFrameZones.Proofs.Clearance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Section 4.2: latitudes, two centers and hit counts -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### Small facts about unit vectors and `arcsin` -/

/-- The inner product in coordinates. -/
private lemma inner_coord (x y : Vec D) : ⟪x, y⟫ = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

/-- `y ≤ arcsin y` on `[0, 1]`. -/
private lemma le_arcsin_self {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y ≤ arcsin y := by
  have h := Real.sin_le (Real.arcsin_nonneg.mpr h0)
  rwa [Real.sin_arcsin (by linarith) h1] at h

/-- `|⟪x, y⟫| ≤ 1` for unit vectors. -/
private lemma abs_inner_le_one {x y : Vec D} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |⟪x, y⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rwa [hx, hy, one_mul] at h

/-- The absolute inner product of unit vectors is at most its `arcsin`. -/
private lemma abs_inner_le_arcsin {x y : Vec D} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪x, y⟫| ≤ arcsin |⟪x, y⟫| :=
  le_arcsin_self (abs_nonneg _) (abs_inner_le_one hx hy)

/-! ### `δ ≥ 0` -/

/-- Summing over a subfamily is summing over `S`. -/
private lemma sum_sub (f : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ k, sub f S k = ∑ i ∈ S, f i := by
  rw [← Finset.sum_coe_sort S]
  exact (S.orderIsoOfFin rfl).toEquiv.sum_comp (fun i : S => f i)

/-- A point of clearance `c` fits the ball of radius `c`. -/
private lemma fits_of_clearance {m : ℕ} {v : Fin m → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (b : Fin m → ℝ) (e : Signs m) {x : Vec D} (hx : ‖x‖ = 1) {c : ℝ}
    (hc : clearance v b e x = c) : Fits v b e x c := by
  refine ⟨hx, fun i => ?_⟩
  have hle : clearance v b e x ≤ arcsin ⟪oriented v e i, x⟫ - b i :=
    ciInf_le (Set.finite_range _).bddBelow i
  have hang : angle x (oriented v e i) = π / 2 - arcsin ⟪oriented v e i, x⟫ := by
    rw [InnerProductGeometry.angle, hx, oriented_unit hv e i, mul_one, div_one, real_inner_comm,
      Real.arccos_eq_pi_div_two_sub_arcsin]
  rw [hang]
  unfold L
  linarith

theorem delta_nonneg_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 1 ≤ S.card) (hsub : componentBound (sub u S) (sub β S)) :
    (∀ s : Signs S.card, 0 < radius (sub u S) (sub β S) s →
      ∃ x : Vec D, Fits (sub u S) (sub β S) s x (radius (sub u S) (sub β S) s)) ∧
      L ≤ (∑ i ∈ S, β i) + (∑ s : Signs S.card, radius (sub u S) (sub β S) s) / 2 := by
  have hu' : ∀ k, ‖sub u S k‖ = 1 := fun k => hu _
  have hb' : ∀ k, 0 ≤ sub β S k := fun k => hb _
  have hL' : ∀ k, sub β S k ≤ L := fun k => hL _
  refine ⟨fun s hs => ?_, ?_⟩
  · -- The radius is the maximal clearance, attained at a unit point.
    obtain ⟨⟨x, hx, hcl⟩, -, hrad⟩ :=
      inradius_formula_proved hD hS (sub u S) hu' (sub β S) hb' hL' s
    have hpos : 0 < maxClearance (sub u S) (sub β S) s := by
      rw [hrad] at hs
      exact (lt_max_iff.mp hs).resolve_right (lt_irrefl 0)
    have hr : radius (sub u S) (sub β S) s = maxClearance (sub u S) (sub β S) s := by
      rw [hrad]
      exact max_eq_left hpos.le
    exact ⟨x, hr ▸ fits_of_clearance hu' _ s hx hcl⟩
  · -- The component bound of the subsystem is `L ≤ total`.
    have h := ((geometric_iff_signed hD hS hu' hb' hL').2.2).mp hsub
    unfold total at h
    rwa [sum_sub] at h

/-! ### Latitude sums -/

/-- The quadratic form of `∑_j p_j p_jᵀ` is a sum of squares. -/
private lemma quad_eq {m : ℕ} (p : Fin m → Vec D) (x : Fin D → ℝ) :
    ∑ k, ∑ l, x k * (∑ j, p j k * p j l) * x l = ∑ j, (∑ k, x k * p j k) ^ 2 := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- `x ⬝ᵥ F x` written as a double sum. -/
private lemma dot_mulVec_eq {m : ℕ} (p : Fin m → Vec D) (x : Fin D → ℝ) :
    x ⬝ᵥ (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l).mulVec x =
      ∑ k, ∑ l, x k * (∑ j, p j k * p j l) * x l := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `λ_min(F)` is at most the Rayleigh quotient at a unit vector. -/
private lemma lamMin_le {m : ℕ} (p : Fin m → Vec D) (x : Fin D → ℝ) (hx : ∑ k, x k ^ 2 = 1) :
    lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l) ≤
      ∑ k, ∑ l, x k * (∑ j, p j k * p j l) * x l := by
  rw [← dot_mulVec_eq]
  unfold lamMin
  refine ciInf_le ⟨0, ?_⟩ (⟨x, hx⟩ : {x : Fin D → ℝ // ∑ i, x i ^ 2 = 1})
  rintro _ ⟨y, rfl⟩
  dsimp only
  rw [dot_mulVec_eq, quad_eq]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

theorem latitude_sum_proved {m : ℕ} (u0 : Vec D) (hu0 : ‖u0‖ = 1) (p : Fin m → Vec D)
    (hp : ∀ j, ‖p j‖ = 1) (s : ℝ) (hs0 : 0 < s) (hs : ∀ j, |⟪u0, p j⟫| ≤ s) :
    ∑ j, |⟪u0, p j⟫| ^ 2 = ∑ k, ∑ l, u0 k * (∑ j, p j k * p j l) * u0 l ∧
      lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l) ≤ ∑ j, |⟪u0, p j⟫| ^ 2 ∧
      max (Real.sqrt (lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l)))
          (lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l) / s) ≤
        ∑ j, arcsin |⟪u0, p j⟫| := by
  -- `∑_j ⟪u0, p_j⟫² = u0ᵀ F u0`.
  have h1 : ∑ j, |⟪u0, p j⟫| ^ 2 = ∑ k, ∑ l, u0 k * (∑ j, p j k * p j l) * u0 l := by
    simp_rw [sq_abs, inner_coord]
    exact (quad_eq p fun k => u0 k).symm
  -- `λ_min(F) ≤ u0ᵀ F u0` since `u0` is a unit vector.
  have hunit : ∑ k, u0 k ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu0, one_pow]
  have h2 : lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l) ≤
      ∑ j, |⟪u0, p j⟫| ^ 2 := by
    rw [h1]
    exact lamMin_le p (fun k => u0 k) hunit
  refine ⟨h1, h2, ?_⟩
  -- With `y_j = |⟪u0, p_j⟫| ∈ [0, min(1, s)]`: `∑ y_j ≤ ∑ arcsin y_j`.
  have hy0 : ∀ j, 0 ≤ |⟪u0, p j⟫| := fun j => abs_nonneg _
  have harc : ∑ j, |⟪u0, p j⟫| ≤ ∑ j, arcsin |⟪u0, p j⟫| :=
    Finset.sum_le_sum fun j _ => abs_inner_le_arcsin hu0 (hp j)
  -- `∑ y_j² ≤ (∑ y_j)²`, and `∑ y_j² ≤ s ∑ y_j`.
  have hsq : ∑ j, |⟪u0, p j⟫| ^ 2 ≤ (∑ j, |⟪u0, p j⟫|) ^ 2 := by
    rw [sq (∑ j, |⟪u0, p j⟫|), Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => hy0 i) (Finset.mem_univ j)) (hy0 j)
  have hs' : ∑ j, |⟪u0, p j⟫| ^ 2 ≤ s * ∑ j, |⟪u0, p j⟫| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hs j) (hy0 j)
  refine max_le ?_ ?_
  · calc Real.sqrt (lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l))
        ≤ Real.sqrt ((∑ j, |⟪u0, p j⟫|) ^ 2) := Real.sqrt_le_sqrt (h2.trans hsq)
      _ = ∑ j, |⟪u0, p j⟫| := Real.sqrt_sq (Finset.sum_nonneg fun j _ => hy0 j)
      _ ≤ _ := harc
  · rw [div_le_iff₀ hs0]
    calc lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l)
        ≤ ∑ j, |⟪u0, p j⟫| ^ 2 := h2
      _ ≤ s * ∑ j, |⟪u0, p j⟫| := hs'
      _ ≤ (∑ j, arcsin |⟪u0, p j⟫|) * s := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right harc hs0.le

/-! ### Two centers -/

theorem two_centers_proved (p₁ p₂ u0 : Vec D) (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (hu0 : ‖u0‖ = 1)
    (hind : LinearIndependent ℝ ![p₁, p₂]) (hacute : 0 ≤ ⟪p₁, p₂⟫) :
    sin (angle p₁ p₂) * ‖(Submodule.span ℝ {p₁, p₂}).starProjection u0‖ ≤
      arcsin |⟪u0, p₁⟫| + arcsin |⟪u0, p₂⟫| := by
  -- Independence and acuteness are not needed: the bound holds whenever `|⟪p₁, p₂⟫| ≤ 1`.
  have _ := hind
  have _ := hacute
  set K := Submodule.span ℝ {p₁, p₂} with hK
  set w := K.starProjection u0 with hw
  -- The inner products with the centers see only the projection `w`.
  have hpK : ∀ q ∈ K, ⟪u0, q⟫ = ⟪w, q⟫ := fun q hq => by
    rw [hw, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hq]
  have h1 := hpK p₁ (Submodule.subset_span (by simp))
  have h2 := hpK p₂ (Submodule.subset_span (by simp))
  -- Write `w = a p₁ + b p₂` and `c = ⟪p₁, p₂⟫`.
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (K.starProjection_apply_mem u0)
  rw [← hw] at hab
  have e11 : ⟪p₁, p₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp₁, one_pow]
  have e22 : ⟪p₂, p₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp₂, one_pow]
  have e21 : ⟪p₂, p₁⟫ = ⟪p₁, p₂⟫ := real_inner_comm p₁ p₂
  have hx : ⟪w, p₁⟫ = a + b * ⟪p₁, p₂⟫ := by
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, e11, e21]
    ring
  have hy : ⟪w, p₂⟫ = a * ⟪p₁, p₂⟫ + b := by
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, e22]
    ring
  have hww : ‖w‖ ^ 2 = a ^ 2 + 2 * a * b * ⟪p₁, p₂⟫ + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hab]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      e11, e22, e21]
    ring
  -- `sin² γ = 1 - c²` and `|c| ≤ 1`.
  have hsin2 : sin (angle p₁ p₂) ^ 2 = 1 - ⟪p₁, p₂⟫ ^ 2 := by
    have hcos : cos (angle p₁ p₂) = ⟪p₁, p₂⟫ := by rw [cos_angle, hp₁, hp₂, mul_one, div_one]
    have h := sin_sq_add_cos_sq (angle p₁ p₂)
    rw [hcos] at h
    linarith
  have hc1 : |⟪p₁, p₂⟫| ≤ 1 := abs_inner_le_one hp₁ hp₂
  -- `(sin γ ‖w‖)² = x² - 2cxy + y² ≤ (|x| + |y|)²` with `x = ⟪w, p₁⟫`, `y = ⟪w, p₂⟫`.
  have hcxy : -(⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫)) ≤ |⟪w, p₁⟫| * |⟪w, p₂⟫| := by
    calc -(⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫))
        ≤ |⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫)| := neg_le_abs _
      _ = |⟪p₁, p₂⟫| * (|⟪w, p₁⟫| * |⟪w, p₂⟫|) := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (|⟪w, p₁⟫| * |⟪w, p₂⟫|) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = |⟪w, p₁⟫| * |⟪w, p₂⟫| := one_mul _
  have hsq : (sin (angle p₁ p₂) * ‖w‖) ^ 2 ≤ (|⟪w, p₁⟫| + |⟪w, p₂⟫|) ^ 2 := by
    have e : (sin (angle p₁ p₂) * ‖w‖) ^ 2 =
        ⟪w, p₁⟫ ^ 2 - 2 * (⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫)) + ⟪w, p₂⟫ ^ 2 := by
      rw [mul_pow, hsin2, hww, hx, hy]
      ring
    rw [e, add_sq, sq_abs, sq_abs]
    linarith
  have key : sin (angle p₁ p₂) * ‖w‖ ≤ |⟪u0, p₁⟫| + |⟪u0, p₂⟫| := by
    rw [h1, h2]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (sin_angle_nonneg p₁ p₂) (norm_nonneg w))
      (by positivity) two_ne_zero).mp hsq
  -- Finally `y ≤ arcsin y`.
  exact key.trans (add_le_add (abs_inner_le_arcsin hu0 hp₁) (abs_inner_le_arcsin hu0 hp₂))

theorem two_centers_trig_proved (γ φ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ π / 2) :
    sin γ ≤ 2 * max (cos (γ / 2) * |cos φ|) (sin (γ / 2) * |sin φ|) := by
  have ha : 0 ≤ sin (γ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hb : 0 ≤ cos (γ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsin : sin γ = 2 * (cos (γ / 2) * sin (γ / 2)) := by
    rw [show γ = 2 * (γ / 2) by ring, sin_two_mul]
    ring_nf
  have hm1 := le_max_left (cos (γ / 2) * |cos φ|) (sin (γ / 2) * |sin φ|)
  have hm2 := le_max_right (cos (γ / 2) * |cos φ|) (sin (γ / 2) * |sin φ|)
  rw [hsin]
  -- One of `|cos φ| ≥ sin(γ/2)` and `|sin φ| ≥ cos(γ/2)` holds.
  rcases le_or_gt (sin (γ / 2)) |cos φ| with h | h
  · have := mul_le_mul_of_nonneg_left h hb
    linarith
  rcases le_or_gt (cos (γ / 2)) |sin φ| with h' | h'
  · have := mul_le_mul_of_nonneg_left h' ha
    linarith
  exfalso
  have hc2 : |cos φ| ^ 2 < sin (γ / 2) ^ 2 := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  have hs2 : |sin φ| ^ 2 < cos (γ / 2) ^ 2 := pow_lt_pow_left₀ h' (abs_nonneg _) two_ne_zero
  rw [sq_abs] at hc2 hs2
  linarith [sin_sq_add_cos_sq φ, sin_sq_add_cos_sq (γ / 2)]

/-! ### Hit counts -/

/-- If the open ball of radius `r` about `q` meets the half-space `⟪v, ·⟫ ≤ sin b`, then
`⟪v, q⟫ < sin (r + b)`. -/
private lemma inner_lt_sin {v x q : Vec D} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    {b r : ℝ} (hb : 0 ≤ b) (hrb : r + b < L) (hvx : ⟪v, x⟫ ≤ sin b)
    (hqx : angle q x < r) : ⟪v, q⟫ < sin (r + b) := by
  have hcos : ∀ z : Vec D, ‖z‖ = 1 → cos (angle v z) = ⟪v, z⟫ := fun z hz => by
    rw [cos_angle, hv, hz, mul_one, div_one]
  unfold L at hrb
  -- The angle from `v` to `x` is at least `π/2 - b`.
  have hvx' : π / 2 - b ≤ angle v x := by
    by_contra h
    have h : angle v x < π / 2 - b := lt_of_not_ge h
    have hlt := cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg v x) (by linarith [pi_pos]) h
    rw [hcos x hx, cos_pi_div_two_sub] at hlt
    linarith
  -- Triangle inequality for angles.
  have htri := angle_le_angle_add_angle v q x
  have hlt : π / 2 - (r + b) < angle v q := by linarith
  have hcq := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (angle_le_pi v q) hlt
  rwa [hcos q hq, cos_pi_div_two_sub] at hcq

/-- A hit center has latitude below `r + β_i`: `⟪u_i, q⟫² < sin² (r + β_i)`. -/
private lemma sq_inner_lt {u : Fin n → Vec D} {β : Fin n → ℝ} {i : Fin n} {q : Vec D} {r : ℝ}
    (hu : ‖u i‖ = 1) (hq : ‖q‖ = 1) (hb : 0 ≤ β i) (hri : r + β i < L)
    (hhit : (zone u β i ∩ openCap q r).Nonempty) : ⟪u i, q⟫ ^ 2 < sin (r + β i) ^ 2 := by
  obtain ⟨x, ⟨hx, hz⟩, -, hqx⟩ := hhit
  have h1 := inner_lt_sin hu hx hq hb hri ((le_abs_self _).trans hz) hqx
  have h2 := inner_lt_sin (v := -u i) (by rw [norm_neg, hu]) hx hq hb hri
    (by rw [inner_neg_left]; exact (neg_le_abs _).trans hz) hqx
  rw [inner_neg_left] at h2
  exact sq_lt_sq' (by linarith) h1

/-- Every term of a tight-frame sum at a unit vector is at most one. -/
private lemma sq_inner_le_one {x y : Vec D} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪x, y⟫ ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_inner_le_one hx hy)

open Classical in
theorem hit_count_proved {M : ℕ} (hM : 1 ≤ M) (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (p : Fin M → Vec D) (hp : ∀ j, ‖p j‖ = 1)
    (htf : ∀ x : Vec D, ∑ j, ⟪x, p j⟫ ^ 2 = ((M : ℝ) / D) * ‖x‖ ^ 2) (r : ℝ) (hr : 0 < r)
    (i : Fin n) (hri : r + β i < L) :
    (0 < (Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card →
      (M : ℝ) / D < (Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card *
        sin (r + β i) ^ 2 + M -
          (Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card) ∧
      ((Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card : ℝ) <
        M * ((D : ℝ) - 1) / (cos (r + β i) ^ 2 * D) := by
  set H := Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty with hH
  set Hc := Finset.univ.filter fun j => ¬ (zone u β i ∩ openCap (p j) r).Nonempty with hHc
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- The hit and missed balls together are all `M` balls.
  have hcard : (H.card : ℝ) + Hc.card = M := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun j => (zone u β i ∩ openCap (p j) r).Nonempty)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  -- Tightness at `u_i`: `∑_j ⟪u_i, p_j⟫² = M/D`.
  have hsplit : ∑ j ∈ H, ⟪u i, p j⟫ ^ 2 + ∑ j ∈ Hc, ⟪u i, p j⟫ ^ 2 = (M : ℝ) / D := by
    rw [Finset.sum_filter_add_sum_filter_not, htf, hu i, one_pow, mul_one]
  -- Missed balls contribute at most one each.
  have hmiss : ∑ j ∈ Hc, ⟪u i, p j⟫ ^ 2 ≤ Hc.card := by
    have h := Finset.sum_le_sum (s := Hc) fun j _ => sq_inner_le_one (hu i) (hp j)
    simpa using h
  have part1 : 0 < H.card → (M : ℝ) / D < H.card * sin (r + β i) ^ 2 + M - H.card := by
    intro hk
    -- Hit balls contribute less than `sin² (r + β_i)` each.
    have hhit : ∑ j ∈ H, ⟪u i, p j⟫ ^ 2 < H.card * sin (r + β i) ^ 2 := by
      have h := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hk) fun j hj =>
        sq_inner_lt (hu i) (hp j) (hb i) hri (Finset.mem_filter.mp hj).2
      simpa using h
    linarith
  refine ⟨part1, ?_⟩
  have hcos : 0 < cos (r + β i) := by
    unfold L at hri
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hb i], hri⟩
  rw [lt_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos H.card with h0 | hk
  · rw [h0, Nat.cast_zero, zero_mul]
    exact mul_pos (by linarith) (by linarith)
  · -- `M/D < M - k cos²`, multiplied by `D`.
    have h3 := mul_lt_mul_of_pos_right (part1 hk) (by positivity : (0 : ℝ) < D)
    rw [div_mul_cancel₀ _ (by positivity)] at h3
    have hs2 : sin (r + β i) ^ 2 = 1 - cos (r + β i) ^ 2 := by
      linarith [sin_sq_add_cos_sq (r + β i)]
    rw [hs2] at h3
    linarith

open Classical in
theorem hit_count_sum_proved {M : ℕ} (hM : 1 ≤ M) (hD : 2 ≤ D) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (p : Fin M → Vec D)
    (hp : ∀ j, ‖p j‖ = 1) (htf : ∀ x : Vec D, ∑ j, ⟪x, p j⟫ ^ 2 = ((M : ℝ) / D) * ‖x‖ ^ 2)
    (r : ℝ) (hr : 0 < r) (I : Finset (Fin n)) (hri : ∀ i ∈ I, r + β i < L)
    (hhit : ∀ j, ∃ i ∈ I, (zone u β i ∩ openCap (p j) r).Nonempty) :
    (D : ℝ) / ((D : ℝ) - 1) < ∑ i ∈ I, 1 / cos (r + β i) ^ 2 := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- Every ball is hit, so the hit counts add up to at least `M`.
  have hcover : (M : ℝ) ≤ ∑ i ∈ I,
      ((Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card : ℝ) := by
    have hsub : (Finset.univ : Finset (Fin M)) ⊆
        I.biUnion fun i => Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty := by
      intro j _
      obtain ⟨i, hi, hj⟩ := hhit j
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hI : I.Nonempty := by
    obtain ⟨i, hi, -⟩ := hhit ⟨0, hM⟩
    exact ⟨i, hi⟩
  -- Each hit count is below `M (D - 1) / (D cos²)`.
  have hlt := Finset.sum_lt_sum_of_nonempty hI fun i hi =>
    (hit_count_proved hM hD u hu β hb p hp htf r hr i (hri i hi)).2
  set T := ∑ i ∈ I, 1 / cos (r + β i) ^ 2 with hT
  have heq : ∑ i ∈ I, (M : ℝ) * ((D : ℝ) - 1) / (cos (r + β i) ^ 2 * D) =
      M * (((D : ℝ) - 1) * T / D) := by
    rw [hT, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : (M : ℝ) * 1 < M * (((D : ℝ) - 1) * T / D) := by
    rw [mul_one]
    exact hcover.trans_lt (hlt.trans_eq heq)
  have h2 : 1 < ((D : ℝ) - 1) * T / D := lt_of_mul_lt_mul_left h1 (by positivity)
  rw [lt_div_iff₀ (by positivity), one_mul] at h2
  rw [div_lt_iff₀ (by linarith)]
  linarith

end TightFrameZones
