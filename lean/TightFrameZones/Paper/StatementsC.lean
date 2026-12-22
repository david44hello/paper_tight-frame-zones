/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.BasisBound
public import TightFrameZones.Proofs.Volume
public import TightFrameZones.Proofs.Packing
public import TightFrameZones.Proofs.Latitudes
public import TightFrameZones.Proofs.Centers
public import TightFrameZones.Defs.Basis
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Statements of the tight-frame paper, third part: several parent cells (Section 4.2),
bounds from a basis (Section 5) and volume sampling (Lemma 6.1). The discussion example is in
StatementsD. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Section 4.2: several parent cells -/

/-- Equation (10): let `S` be nonempty. Balls `A_j = A(p_j, t_j)` in distinct antipodal pairs of
`S`-cells count disjoint sets of final pairs, so `Φ ≥ B + ∑_j R_j`. -/
theorem packing (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : S.Nonempty) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D) (t : Fin m → ℝ)
    (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i))) :
    PhiAtLeast u β ((∑ i, β i) + ∑ j, pieceSum u β (hits u β S (p j) (t j)) (p j) (t j)) :=
  packing_proved hD hn u hu β hb hL S hS e p t hp ht hA hdist

/-- §4.2: let `S` be nonempty and `δ = ∑_{i ∈ S} β_i + ∑_j t_j - L`. A violation requires `∑_j (t_j
- R_j) > δ + ∑_{i ∉ S} β_i` (the print adds `δ ≥ 0`, which is not needed). -/
theorem packing_violation (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (S : Finset (Fin n)) (hS : S.Nonempty) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D)
    (t : Fin m → ℝ) (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (hviol : ¬ componentBound u β) :
    (∑ i ∈ S, β i) + (∑ j, t j) - L + omitted β S <
      ∑ j, (t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j)) :=
  packing_violation_proved hD hn u hu β hb hL S hS e p t hp ht hA hdist hviol

/-- §4.2: let `β_i > 0` and let `S` have at least two zones. If `δ ≥ 0` and `Φ < L`, either one zone
is the sole cut of at least two balls, or some ball with at least two cuts has `R_j < t_j`. -/
theorem packing_dichotomy (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D)
    (t : Fin m → ℝ) (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (hδ : 0 ≤ (∑ i ∈ S, β i) + (∑ j, t j) - L) (hviol : ¬ componentBound u β) :
    (∃ i j k, j ≠ k ∧ hits u β S (p j) (t j) = {i} ∧ hits u β S (p k) (t k) = {i}) ∨
      ∃ j, 2 ≤ (hits u β S (p j) (t j)).card ∧
        pieceSum u β (hits u β S (p j) (t j)) (p j) (t j) < t j :=
  packing_dichotomy_proved hD hn u hu β hb hL S hS e p t hp ht hA hdist hδ hviol

/-- §4.2: maximal balls of all cell pairs of a subsystem satisfying the inequality give `δ ≥ 0`:
every live cell of the subsystem contains a ball of its full radius, and the half-widths of `S`
and these radii (one per pair) add up to at least `L`. -/
theorem delta_nonneg (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 1 ≤ S.card) (hsub : componentBound (sub u S) (sub β S)) :
    (∀ s : Signs S.card, 0 < radius (sub u S) (sub β S) s →
      ∃ x : Vec D, Fits (sub u S) (sub β S) s x (radius (sub u S) (sub β S) s)) ∧
      L ≤ (∑ i ∈ S, β i) + (∑ s : Signs S.card, radius (sub u S) (sub β S) s) / 2 :=
  delta_nonneg_proved hD u hu β hb hL S hS hsub

/-- §4.2: one ball, one cut: the piece on the side of the zone nearer the center has inradius at
least `[min {t, L - β_i, (t - β_i + a)/2}]_+`, with `a = arcsin |u_i^T p|`. -/
theorem near_side_piece (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (p : Vec D) (hp : ‖p‖ = 1) (t : ℝ) (ht : 0 < t)
    (htL : t < L) (i : Fin n) :
    pos (min t (min (L - β i) ((t - β i + arcsin |⟪u i, p⟫|) / 2))) ≤
      pieceRadius u β {i} p t (extendW {i} fun _ => decide (0 ≤ ⟪u i, p⟫)) :=
  near_side_piece_proved hD u hu β hb hL p hp t ht htL i

/-- Equation (11): let `β_i > 0` and let `S` have at least two zones. If `Φ < L`, the balls whose
only hit is zone `i` (`hits = {i}`) lose in total at most `min {m_i β_i, (m_i β_i + ∑_J t_j - ∑_J
a_j)/2}`. -/
theorem single_loss (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) {m : ℕ} (e : Fin m → Signs n) (p : Fin m → Vec D) (t : Fin m → ℝ)
    (hp : ∀ j, ‖p j‖ = 1) (ht : ∀ j, 0 < t j ∧ t j < L)
    (hA : ∀ j, openCap (p j) (t j) ⊆ parentCell u β S (e j))
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (hviol : ¬ componentBound u β) (i : Fin n) (hi : i ∉ S) :
    ∑ j ∈ Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i}),
        (t j - pieceSum u β (hits u β S (p j) (t j)) (p j) (t j)) ≤
      min ((Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i})).card * β i)
        (((Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i})).card * β i +
          ∑ j ∈ Finset.univ.filter (fun j => hits u β S (p j) (t j) = {i}),
            (t j - arcsin |⟪u i, p j⟫|)) / 2) :=
  single_loss_proved hD hn u hu β hb hL S hS e p t hp ht hA hdist hviol i hi

/-- §4.2: let `β_i > 0` and let `S` have at least two zones. In a violation, a ball whose only hit
is zone `i` (`hits = {i}`) has center latitude `a_j < L`. -/
theorem hit_latitude_lt (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (t : ℝ) (ht : 0 < t)
    (htL : t < L) (hA : openCap p t ⊆ parentCell u β S e) (hviol : ¬ componentBound u β)
    (i : Fin n) (hi : hits u β S p t = {i}) :
    arcsin |⟪u i, p⟫| < L :=
  hit_latitude_lt_proved hD hn u hu β hb hL S hS e p hp t ht htL hA hviol i hi

/-- §4.2: with `s > 0`, `sin a_j ≤ s` for all `j` and `F_J = ∑ p_j p_j^T`, the latitudes satisfy
`∑ sin² a_j = u^T F_J u ≥ λ_min(F_J)` and `∑ a_j ≥ max {√λ_min(F_J), λ_min(F_J)/s}`. -/
theorem latitude_sum {m : ℕ} (u0 : Vec D) (hu0 : ‖u0‖ = 1) (p : Fin m → Vec D)
    (hp : ∀ j, ‖p j‖ = 1) (s : ℝ) (hs0 : 0 < s) (hs : ∀ j, |⟪u0, p j⟫| ≤ s) :
    ∑ j, |⟪u0, p j⟫| ^ 2 = ∑ k, ∑ l, u0 k * (∑ j, p j k * p j l) * u0 l ∧
      lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l) ≤ ∑ j, |⟪u0, p j⟫| ^ 2 ∧
      max (Real.sqrt (lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l)))
          (lamMin (Matrix.of fun k l : Fin D => ∑ j, p j k * p j l) / s) ≤
        ∑ j, arcsin |⟪u0, p j⟫| :=
  latitude_sum_proved u0 hu0 p hp s hs0 hs

/-- §4.2: for two unit centers at an acute or right angle `γ` spanning a plane `V`,
`a_1 + a_2 ≥ sin γ ‖proj_V u‖`. -/
theorem two_centers (p₁ p₂ u0 : Vec D) (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (hu0 : ‖u0‖ = 1)
    (hind : LinearIndependent ℝ ![p₁, p₂]) (hacute : 0 ≤ ⟪p₁, p₂⟫) :
    sin (angle p₁ p₂) * ‖(Submodule.span ℝ {p₁, p₂}).starProjection u0‖ ≤
      arcsin |⟪u0, p₁⟫| + arcsin |⟪u0, p₂⟫| :=
  two_centers_proved p₁ p₂ u0 hp₁ hp₂ hu0 hind hacute

/-- §4.2: for `0 ≤ γ ≤ π/2` and every `φ`, `2 max {cos(γ/2)|cos φ|, sin(γ/2)|sin φ|} ≥ sin γ`. -/
theorem two_centers_trig (γ φ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ π / 2) :
    sin γ ≤ 2 * max (cos (γ / 2) * |cos φ|) (sin (γ / 2) * |sin φ|) :=
  two_centers_trig_proved γ φ hγ hγ'

open Classical in
/-- §4.2: if `M` ball centers form a tight frame in `Vec D`, all radii equal `r`, `r + β_i < L`
and zone `i` hits `k_i` balls, then `M/D < k_i sin²(r + β_i) + M - k_i` when `k_i > 0`, and
`k_i < M (D-1) sec²(r + β_i)/D` always. -/
theorem hit_count {M : ℕ} (hM : 1 ≤ M) (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (p : Fin M → Vec D) (hp : ∀ j, ‖p j‖ = 1)
    (htf : ∀ x : Vec D, ∑ j, ⟪x, p j⟫ ^ 2 = ((M : ℝ) / D) * ‖x‖ ^ 2) (r : ℝ) (hr : 0 < r)
    (i : Fin n) (hri : r + β i < L) :
    (0 < (Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card →
      (M : ℝ) / D < (Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card *
        sin (r + β i) ^ 2 + M -
          (Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card) ∧
      ((Finset.univ.filter fun j => (zone u β i ∩ openCap (p j) r).Nonempty).card : ℝ) <
        M * ((D : ℝ) - 1) / (cos (r + β i) ^ 2 * D) :=
  hit_count_proved hM hD u hu β hb p hp htf r hr i hri

open Classical in
/-- §4.2: let `M ≥ 1` ball centers form a tight frame in `Vec D` and let all radii equal `r > 0`, as
in `hit_count`. If every ball is hit by some zone of `I` and all `r + β_i < L` on `I`, then
`∑_{i ∈ I} sec²(r + β_i) > D/(D-1)`. -/
theorem hit_count_sum {M : ℕ} (hM : 1 ≤ M) (hD : 2 ≤ D) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (p : Fin M → Vec D)
    (hp : ∀ j, ‖p j‖ = 1) (htf : ∀ x : Vec D, ∑ j, ⟪x, p j⟫ ^ 2 = ((M : ℝ) / D) * ‖x‖ ^ 2)
    (r : ℝ) (hr : 0 < r) (I : Finset (Fin n)) (hri : ∀ i ∈ I, r + β i < L)
    (hhit : ∀ j, ∃ i ∈ I, (zone u β i ∩ openCap (p j) r).Nonempty) :
    (D : ℝ) / ((D : ℝ) - 1) < ∑ i ∈ I, 1 / cos (r + β i) ^ 2 :=
  hit_count_sum_proved hM hD u hu β hb p hp htf r hr I hri hhit

/-! ## Section 5: bounds from a basis of poles -/

/-- Equation (12): for a basis `S`, half-widths in `(0, L)` and rank `d` with `2 ≤ d < n`, under (i)
`n - d ≤ 3` or (ii) a first failure, `Φ ≥ B + ∑_s [r_s(S) - e_S]_+` over sign pairs on `S`. -/
theorem basis_bound (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (hind : LinearIndependent ℝ (sub u S))
    (hcase : n - poleRank u ≤ 3 ∨ FirstFailure u β) :
    PhiAtLeast u β ((∑ i, β i) +
      (∑ s : Signs S.card, pos (radius (sub u S) (sub β S) s - omitted β S)) / 2) :=
  basis_bound_proved hD u hu β hb hL hd hnd S hS hind hcase

/-- §5.1, equation (13): some unit vector has every signed scalar product `1/|s|_S` with the poles
of `S`, `|s|_S² ≥ 1`, and `r_s(S) ≥ [f(|s|_S²) - b_S]_+`. That this vector is `U_S G_S⁻¹ s / |s|_S`
is `simple_center_formula`. -/
theorem simple_center (hD : 2 ≤ D) {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (hd : 1 ≤ d) (β : Fin d → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) (s : Signs d) :
    1 ≤ signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s) ∧
      (∃ x : Vec D, ‖x‖ = 1 ∧ ∀ i, ⟪oriented v s i, x⟫ =
        1 / Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s))) ∧
      pos (farc (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)) - ⨆ i, β i) ≤ radius v β s :=
  simple_center_proved hD v hv hind hd β hb hL s

/-- §5.1, equation (14): with `a_i = s_i sin β_i`, `b_i = s_i cos β_i`,
`r_s(S) ≥ ρ = [1 - |a|_S]_+ / |b|_S`. -/
theorem sensitive_bound (hD : 2 ≤ D) {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (hd : 1 ≤ d) (β : Fin d → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i < L) (s : Signs d) :
    pos (1 - Real.sqrt ((fun i => signVec s i * sin (β i)) ⬝ᵥ
        (gram v)⁻¹.mulVec (fun i => signVec s i * sin (β i)))) /
      Real.sqrt ((fun i => signVec s i * cos (β i)) ⬝ᵥ
        (gram v)⁻¹.mulVec (fun i => signVec s i * cos (β i))) ≤ radius v β s :=
  sensitive_bound_proved hD v hv hind hd β hb hL s

/-- §5.1, the steps of (14): `|w|_S ≥ |w_i|`; a positive `ρ` satisfies
`ρ ≤ tan((L - β_i)/2) < L - β_i`. -/
theorem sensitive_steps {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (β : Fin d → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i < L)
    (s : Signs d) :
    (∀ (w : Fin d → ℝ) (i : Fin d), |w i| ≤ Real.sqrt (w ⬝ᵥ (gram v)⁻¹.mulVec w)) ∧
      ∀ i, 0 < pos (1 - Real.sqrt ((fun i => signVec s i * sin (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * sin (β i)))) /
        Real.sqrt ((fun i => signVec s i * cos (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * cos (β i))) →
      pos (1 - Real.sqrt ((fun i => signVec s i * sin (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * sin (β i)))) /
        Real.sqrt ((fun i => signVec s i * cos (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * cos (β i))) ≤ tan ((L - β i) / 2) ∧
      tan ((L - β i) / 2) < L - β i :=
  sensitive_steps_proved v hv hind β hb hL s

/-- §5.1: `tan x < 2x` for `0 < x ≤ π/4`. -/
theorem tan_lt_two_mul (x : ℝ) (hx : 0 < x) (hx' : x ≤ π / 4) : tan x < 2 * x :=
  tan_lt_two_mul_proved x hx hx'

/-! ## Section 6: volume sampling -/

/-- §6: by Cauchy–Binet the volume-sampling probabilities sum to one, and only bases have
positive probability. -/
theorem volume_sampling_probs {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)), volProb V S) = 1 ∧
      ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        0 ≤ volProb V S ∧ (0 < volProb V S ↔ LinearIndependent ℝ (sub V S)) :=
  volume_sampling_probs_proved V hspan

/-- Lemma 6.1. Let `m` vectors span `ℝ^D`, with matrix `V` and `F = V Vᵀ`. Choose a `D`-subset `S`
with probability `p_S = det G_S / det F` (volume sampling). For every `x`, the mean of `x_Sᵀ G_S⁻¹
x_S` is at most `xᵀ K_R x`, where `K_R = tr(F⁻¹) (1 - Vᵀ F⁻¹ V) + Vᵀ F⁻² V`, with equality if every
`D`-subset is linearly independent. Moreover `tr K_R = (m - D + 1) tr(F⁻¹)`. The vectors need not
have length one. -/
theorem lemma_6_1 {m : ℕ} (V : Fin m → Vec D) (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    (∀ x : Fin m → ℝ,
      ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
          volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) ≤
        x ⬝ᵥ (kernelK V).mulVec x) ∧
      ((∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
          LinearIndependent ℝ (sub V S)) →
        ∀ x : Fin m → ℝ,
          ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
              volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) =
            x ⬝ᵥ (kernelK V).mulVec x) ∧
      (kernelK V).trace = ((m : ℝ) - D + 1) * (frameMatrix V)⁻¹.trace :=
  lemma_6_1_proved V hspan

/-- After Lemma 6.1: for the columns `e₁, e₁, e₂` in dimension two, each basis has
`tr(G_S⁻¹) = 2` whereas `tr K_R = 3`. -/
theorem lemma_6_1_example :
    (∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)),
      LinearIndependent ℝ (sub (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] : Fin 3 → Vec 2) S) →
      (gram (sub (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] : Fin 3 → Vec 2) S))⁻¹.trace = 2) ∧
      (kernelK (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] : Fin 3 → Vec 2)).trace = 3 :=
  lemma_6_1_example_proved

/-- Proof of Theorem 6.2: under volume sampling a member `i` of `R` is omitted with probability
`det(F_R - u_i u_i^T)/det F_R = 1 - u_i^T F_R⁻¹ u_i`. -/
theorem omission_probability {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) (i : Fin m) :
    (∑ S ∈ (Finset.powersetCard D (Finset.univ : Finset (Fin m))).filter (i ∉ ·), volProb V S) =
        (frameMatrix V - Matrix.of fun k l => V i k * V i l).det / (frameMatrix V).det ∧
      (frameMatrix V - Matrix.of fun k l => V i k * V i l).det / (frameMatrix V).det =
        1 - (fun k => V i k) ⬝ᵥ (frameMatrix V)⁻¹.mulVec (fun k => V i k) :=
  omission_probability_proved V hspan i

end TightFrameZones
