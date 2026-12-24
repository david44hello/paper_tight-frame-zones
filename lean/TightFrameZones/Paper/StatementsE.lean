/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Lengths
public import TightFrameZones.Proofs.Minor
public import TightFrameZones.Proofs.BasisLocal
public import TightFrameZones.Proofs.CensusB
public import TightFrameZones.Proofs.CensusA
public import TightFrameZones.Defs.Matching
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Statements of the tight-frame paper, fifth part: sentences found by the claim census -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- §1: one band of half-width `α < L` leaves exactly two open caps of radius `L - α`, about the two
poles, and each has inradius `L - α`. -/
theorem one_zone_caps (hD : 2 ≤ D) (u : Fin 1 → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin 1 → ℝ) (hb : 0 ≤ β 0) (hL : β 0 < L) :
    components u β = {openCap (u 0) (L - β 0), openCap (-(u 0)) (L - β 0)} ∧
      inradius (openCap (u 0) (L - β 0)) = L - β 0 ∧
      inradius (openCap (-(u 0)) (L - β 0)) = L - β 0 :=
  one_zone_caps_proved hD u hu β hb hL

/-- §1, (1): counting one inradius per antipodal pair of components is half the sum over all
components (opposite components are distinct and have equal inradii). -/
theorem paired_form (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (components u β).Finite ∧
      ∀ C P : Finset (Set (Vec D)), (C : Set (Set (Vec D))) = components u β → P ⊆ C →
        (∀ K ∈ C, (K ∈ P ↔ (fun x => -x) '' K ∉ P)) →
        ∑ K ∈ P, inradius K = (∑ K ∈ C, inradius K) / 2 :=
  paired_form_proved hD hn u hu β hb hL

/-- §1: the two forms of a tight frame: `F = (n/d) I_d` on the span, and `∑_i (u_i^T x)² = n/d`
for every unit `x` in the span. -/
theorem tight_frame_iff (u : Fin n → Vec D) :
    (TightFrame u ↔ ∀ x ∈ Submodule.span ℝ (Set.range u), ‖x‖ = 1 →
        ∑ i, ⟪u i, x⟫ ^ 2 = (n : ℝ) / poleRank u) ∧
      (TightFrame u ↔ ∀ x ∈ Submodule.span ℝ (Set.range u),
        ∑ i, ⟪u i, x⟫ • u i = ((n : ℝ) / poleRank u) • x) :=
  tight_frame_iff_proved u

/-- §4: with no cuts, `R(A) = r`. -/
theorem pieceSum_empty (u : Fin n → Vec D) (β : Fin n → ℝ) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ)
    (hr : 0 < r) :
    pieceSum u β ∅ p r = r :=
  pieceSum_empty_proved u β p hp r hr

/-- §5, after (12): the bound (12) also holds when more than three zones are omitted, provided
the maximal ball used in each cell of the basis meets at most three omitted zones. -/
theorem basis_bound_local (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (hind : LinearIndependent ℝ (sub u S))
    (hballs : ∀ s : Signs S.card, 0 < radius (sub u S) (sub β S) s →
      ∃ (p : Vec D) (e : Signs n), ‖p‖ = 1 ∧ (∀ k, e (S.orderEmbOfFin rfl k) = s k) ∧
        openCap p (radius (sub u S) (sub β S) s) ⊆ parentCell u β S e ∧
        (hits u β S p (radius (sub u S) (sub β S) s)).card ≤ 3) :
    PhiAtLeast u β ((∑ i, β i) +
      (∑ s : Signs S.card, pos (radius (sub u S) (sub β S) s - omitted β S)) / 2) :=
  basis_bound_local_proved hD u hu β hb hL hd hnd S hS hind hballs

/-- §2.2: the orbit of a sign pattern with `k` positive signs under permutations has `C(n,k)`
members; it contains no reversed pair when `2k ≠ n`, and is closed under reversal when `2k = n`. -/
theorem simplex_orbit_size (e : Signs n) :
    (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ).card =
        n.choose (Finset.univ.filter fun i => e i = true).card ∧
      (2 * (Finset.univ.filter fun i => e i = true).card ≠ n →
        ∀ σ τ : Equiv.Perm (Fin n), reverseSigns (e ∘ σ) ≠ e ∘ τ) ∧
      (2 * (Finset.univ.filter fun i => e i = true).card = n →
        ∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin n), reverseSigns (e ∘ σ) = e ∘ τ) :=
  simplex_orbit_size_proved e

/-- §4.2: a ball `A(p, t)` hit by zone `i` has `sin a ≤ sin(min {L, t + β_i})`,
`a = arcsin |u_i^T p|`. -/
theorem latitude_cap (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (p : Vec D) (hp : ‖p‖ = 1) (t : ℝ) (ht : 0 < t) (i : Fin n)
    (hhit : (zone u β i ∩ openCap p t).Nonempty) :
    |⟪u i, p⟫| ≤ sin (min L (t + β i)) :=
  latitude_cap_proved u hu β hb p hp t ht i hhit

/-- §4.2: for centers `p₁, p₂ = cos h · b ± sin h · b'` and a unit vector `x = cos φ · b + sin φ · b'`
at angle `φ` to the bisector (`b, b'` orthonormal, `0 ≤ h ≤ π/2`), the sum of the absolute scalar
products is `2 max {cos h |cos φ|, sin h |sin φ|}`. -/
theorem two_centers_identity (b b' : Vec D) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hbb : ⟪b, b'⟫ = 0)
    (h φ : ℝ) (hh : 0 ≤ h) (hh' : h ≤ π / 2) :
    |⟪cos φ • b + sin φ • b', cos h • b + sin h • b'⟫| +
        |⟪cos φ • b + sin φ • b', cos h • b - sin h • b'⟫| =
      2 * max (cos h * |cos φ|) (sin h * |sin φ|) :=
  two_centers_identity_proved b b' hb hb' hbb h φ hh hh'

open Classical in
/-- After Lemma 6.1: for the columns `e₁, e₁, e₂`, the mean of `tr(G_S⁻¹)` over bases falls short of
`tr K_R` by one, and that unit is the adjugate term of the dependent pair. -/
theorem lemma_6_1_example_dependent :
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
          EuclideanSpace.single 1 1] : Fin 3 → Vec 2)).det = 1 :=
  lemma_6_1_example_dependent_proved

/-- Equation (5) in the proof of Theorem 2.2: `1 - ‖Ps‖_∞ ≤ ℓ_s sin(α + r_s)`, `ℓ_s = ‖F⁻¹ U s‖`. -/
theorem witness_inequality (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hn : 1 ≤ n) (α : ℝ) (hα : 0 ≤ α)
    (hαL : α ≤ L) (e : Signs n) :
    1 - supNorm ((kernelProjection u).mulVec (signVec e)) ≤
      Real.sqrt (∑ k, ((frameMatrix u)⁻¹.mulVec ((poleMatrix u).mulVec (signVec e))) k ^ 2) *
        sin (α + radius u (common n α) e) :=
  witness_inequality_proved hD u hu hspan hn α hα hαL e

/-- Equation (21) in the proof of Lemma 6.1: `∑_{|S|=d} x_S^T adj(G_S) x_S = det(F_R) x^T K_R x`,
and each term, singular subsets included, is nonnegative. -/
theorem minor_identity {m : ℕ} (V : Fin m → Vec D) (hspan : Submodule.span ℝ (Set.range V) = ⊤)
    (x : Fin m → ℝ) :
    ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) =
      (frameMatrix V).det * (x ⬝ᵥ (kernelK V).mulVec x) ∧
      ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        0 ≤ sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) :=
  minor_identity_proved V hspan x

/-- §2.1: on the circle the covered length is at most `4B` and the uncovered length is `4 ∑_j r_j`
(twice the sum of the inradii of all components). -/
theorem rank_two_lengths (hn : 1 ≤ n) (u : Fin n → Vec 2) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (MeasureTheory.volume.toSphere (Subtype.val ⁻¹' (⋃ i, zone u β i))).toReal ≤
        4 * ∑ i, β i ∧
      (components u β).Finite ∧
      ∀ C : Finset (Set (Vec 2)), (C : Set (Set (Vec 2))) = components u β →
        (MeasureTheory.volume.toSphere (Subtype.val ⁻¹' uncovered u β)).toReal =
          2 * ∑ K ∈ C, inradius K :=
  rank_two_lengths_proved hn u hu β hb hL

/-- §7: in the example near a plane the weighted matrix `U diag(β)` has frame matrix
`diag(N w²/2, N w²/2, δ²)` (`N = n - 1`, `w = (L - 2ε)/N`): its transverse column `δ e₃` vanishes as
`δ → 0`. -/
theorem plane_weighted (n : ℕ) (hn : 3 ≤ n) (ε δ : ℝ) :
    frameMatrix (fun i : Fin n => (if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ) •
      (if (i : ℕ) < n - 1 then
        !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
      else !₂[0, 0, 1])) =
      Matrix.diagonal ![((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2,
        ((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2, δ ^ 2] :=
  plane_weighted_proved n hn ε δ

end TightFrameZones
