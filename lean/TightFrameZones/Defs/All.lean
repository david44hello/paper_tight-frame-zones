/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # All definitions of the compared statements

Zones, uncovered components and inradii (namespace `SphericalZones`), tight frames, first failures,
cuts of a ball, bases and matchings (namespace `TightFrameZones`). `RegistryChallenge.lean` repeats
the definitions of this file word for word. -/

@[expose] public section
noncomputable section

namespace SphericalZones

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- The space `ℝ^d` with its scalar product. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- A sign pattern on `n` poles, `true` for plus. -/
abbrev Signs (n : ℕ) := Fin n → Bool
/-- `L = π/2`. -/
def L : ℝ := π / 2

variable {d n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)

/-- The complement on the unit sphere of the union of the closed zones. -/
def uncovered : Set (Vec d) :=
  {x | ‖x‖ = 1 ∧ ∀ i, sin (β i) < |⟪u i, x⟫|}

/-- The family of actual connected components, with no duplication. -/
def components : Set (Set (Vec d)) :=
  {C | ∃ x ∈ uncovered u β, connectedComponentIn (uncovered u β) x = C}

/-- The open ball of center `x` and radius `r` on the unit sphere, in angular distance. -/
def openCap (x : Vec d) (r : ℝ) : Set (Vec d) :=
  {y | ‖y‖ = 1 ∧ angle x y < r}

/-- The supremum of radii of inscribed open spherical balls, allowing zero. -/
def inradius (C : Set (Vec d)) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ (0 < r ∧ ∃ x : Vec d, ‖x‖ = 1 ∧ openCap x r ⊆ C)}

/-- The pole `u i` with the sign `e i`. -/
def oriented (e : Signs n) (i : Fin n) : Vec d := if e i then u i else -(u i)

/-- The open ball of center `x` and radius `r` stays at angular distance `β i` from the equator of
each pole, on the side given by `e`. -/
def Fits (e : Signs n) (x : Vec d) (r : ℝ) : Prop :=
  ‖x‖ = 1 ∧ ∀ i, angle x (oriented u e i) + β i + r ≤ L

/-- The inradius of the cell with the signs `e`, and `0` if there is no such cell. -/
def radius (e : Signs n) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ (0 < r ∧ ∃ x : Vec d, Fits u β e x r)}

/-- `Φ` as a sum over all sign patterns: opposite patterns have equal radii, hence the half. -/
def total : ℝ := (∑ i, β i) + (∑ e : Signs n, radius u β e) / 2

/-- The component formulation uses all components and doubles the sum of half-widths. -/
def componentBound : Prop :=
  (components u β).Finite ∧ ∀ C : Finset (Set (Vec d)), (C : Set (Set (Vec d))) = components u β →
    π ≤ 2 * (∑ i, β i) + ∑ c ∈ C, inradius c

end SphericalZones

namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- The pole rank `d = rank U`: the dimension of the span of the poles. -/
def poleRank (u : Fin n → Vec D) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range u))

/-- The poles form a tight frame, `F = (n/d) I_d` on their span: for every `x` in the span,
`∑ i ⟪u i, x⟫² = (n/d) ‖x‖²`. The scalar product is written in coordinates,
`⟪u i, x⟫ = ∑ k, x k * u i k` (definitionally equal), so that a standalone statement file can
restate this definition verbatim. -/
def TightFrame (u : Fin n → Vec D) : Prop :=
  ∀ x ∈ Submodule.span ℝ (Set.range u),
    ∑ i, (∑ k, x k * u i k) ^ 2 = ((n : ℝ) / (poleRank u : ℝ)) * ‖x‖ ^ 2

/-- The excess divided by the rank, `ρ = q/d = (n - d)/d`. -/
def excessRatio (u : Fin n → Vec D) : ℝ :=
  ((n : ℝ) - (poleRank u : ℝ)) / (poleRank u : ℝ)

/-- `g(ρ) = 1/(1+ρ) - ρ`. -/
def g (ρ : ℝ) : ℝ := 1 / (1 + ρ) - ρ

/-- Every zone has the same half-width `α`. -/
def common (n : ℕ) (α : ℝ) : Fin n → ℝ := fun _ => α

/-- `Φ ≥ c`. Here `Φ = B + ∑_j r_j` takes one inradius per antipodal pair of components.
Opposite components are distinct and have equal inradii (`SphericalZones.component_antipode`),
so the sum over pairs is half the sum over all components. Finiteness is part of the claim.
The divisor is written `((2 : ℕ) : ℝ)`, which is definitionally `2`. -/
def PhiAtLeast (u : Fin n → Vec D) (β : Fin n → ℝ) (c : ℝ) : Prop :=
  (components u β).Finite ∧
    ∀ C : Finset (Set (Vec D)), (C : Set (Set (Vec D))) = components u β →
      c ≤ (∑ i, β i) + (∑ K ∈ C, inradius K) / ((2 : ℕ) : ℝ)

/-- `[a]_+ = max(a, 0)`. -/
def pos (a : ℝ) : ℝ := max a 0

/-- The Gram matrix `G = U^T U`. -/
def gram (u : Fin n → Vec D) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪u i, u j⟫

/-- The pole matrix `U` in the coordinates of `Vec D`; its columns are the poles. -/
def poleMatrix (u : Fin n → Vec D) : Matrix (Fin D) (Fin n) ℝ :=
  Matrix.of fun k i => u i k

/-- The frame operator `F = U U^T`. -/
def frameMatrix (u : Fin n → Vec D) : Matrix (Fin D) (Fin D) ℝ :=
  poleMatrix u * (poleMatrix u).transpose

/-- `P = I - U^T F^{-1} U`, the orthogonal projection onto `ker U` when the poles span. -/
def kernelProjection (u : Fin n → Vec D) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (poleMatrix u).transpose * (frameMatrix u)⁻¹ * poleMatrix u

/-- A sign pattern as a vector of `±1`. -/
def signVec (e : Signs n) : Fin n → ℝ := fun i => if e i then 1 else -1

/-- `‖v‖_∞` for a vector indexed by `Fin n`. -/
def supNorm (v : Fin n → ℝ) : ℝ := ⨆ i, |v i|

/-- `D = E ‖P s‖_∞` over independent uniform signs (`2 ^ n` written as `((2 : ℕ) : ℝ) ^ n`). -/
def meanSupError (u : Fin n → Vec D) : ℝ :=
  (∑ e : Signs n, supNorm ((kernelProjection u).mulVec (signVec e))) / ((2 : ℕ) : ℝ) ^ n

open InnerProductGeometry

/-- The closed zone of index `i`: points `x` of the sphere with `|u_i^T x| ≤ sin β_i`. -/
def zone (u : Fin n → Vec D) (β : Fin n → ℝ) (i : Fin n) : Set (Vec D) :=
  {x | ‖x‖ = 1 ∧ |⟪u i, x⟫| ≤ sin (β i)}

/-- Some arrangement of `n ≥ 1` zones violates the inequality: an ambient dimension at least two,
unit poles and half-widths in `(0, L]`. -/
def Fails (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ (D : ℕ) (u : Fin n → Vec D) (β : Fin n → ℝ), 2 ≤ D ∧ (∀ i, ‖u i‖ = 1) ∧
    (∀ i, 0 < β i ∧ β i ≤ L) ∧ ¬ componentBound u β

/-- A first failure: a violation with the fewest zones, over all dimensions and all positive
half-widths; every arrangement with fewer zones satisfies the inequality. -/
def FirstFailure (u : Fin n → Vec D) (β : Fin n → ℝ) : Prop :=
  1 ≤ n ∧ 2 ≤ D ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i, 0 < β i ∧ β i ≤ L) ∧ ¬ componentBound u β ∧
    ∀ m < n, ¬ Fails m

/-- Theorem 3.1's minimizers at count `n`: `n` unit poles on the sphere of `ℝ^n` and half-widths
in `[0, L]` minimizing `Φ` (here `total`, which equals `Φ` for `n ≥ 2`: `phiEq_total`). -/
def IsMinimizer (u : Fin n → Vec n) (β : Fin n → ℝ) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧ (∀ i, 0 ≤ β i ∧ β i ≤ L) ∧
    ∀ (u' : Fin n → Vec n) (β' : Fin n → ℝ), (∀ i, ‖u' i‖ = 1) → (∀ i, 0 ≤ β' i ∧ β' i ≤ L) →
      total u β ≤ total u' β'

/-- A minimizer with the fewest antipodal pairs of cells, i.e. the fewest components. -/
def IsSelected (u : Fin n → Vec n) (β : Fin n → ℝ) : Prop :=
  IsMinimizer u β ∧ ∀ (u' : Fin n → Vec n) (β' : Fin n → ℝ), IsMinimizer u' β' →
    (components u β).ncard ≤ (components u' β').ncard

/-- The cell `Q` of the zones in `S`, with the orientation given by `e` on `S`. -/
def parentCell (u : Fin n → Vec D) (β : Fin n → ℝ) (S : Finset (Fin n)) (e : Signs n) :
    Set (Vec D) :=
  {x | ‖x‖ = 1 ∧ ∀ i ∈ S, sin (β i) < ⟪oriented u e i, x⟫}

open Classical in
/-- `W`: the indices outside `S` whose closed zones meet the open ball `A(p, r)`. -/
def hits (u : Fin n → Vec D) (β : Fin n → ℝ) (S : Finset (Fin n)) (p : Vec D) (r : ℝ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => i ∉ S ∧ (zone u β i ∩ openCap p r).Nonempty

/-- `b_s(A)`: the supremum over `x ∈ A(p, r)` of the positive part of
`min {r - dist(p, x), min_{i ∈ W} (arcsin (s_i u_i^T x) - β_i)}`; for `W = ∅` only the first term. -/
def pieceRadius (u : Fin n → Vec D) (β : Fin n → ℝ) (W : Finset (Fin n)) (p : Vec D) (r : ℝ)
    (s : Signs n) : ℝ :=
  sSup {ρ : ℝ | ρ = 0 ∨ (0 < ρ ∧ ∃ x ∈ openCap p r, ρ ≤ r - angle p x ∧
    ∀ i ∈ W, ρ ≤ arcsin ⟪oriented u s i, x⟫ - β i)}

/-- A sign choice on `W`, extended by `false` outside `W`. -/
def extendW (W : Finset (Fin n)) (s : W → Bool) : Signs n :=
  fun i => if h : i ∈ W then s ⟨i, h⟩ else false

/-- `R(A) = ∑_s b_s(A)` over all sign choices on `W`. -/
def pieceSum (u : Fin n → Vec D) (β : Fin n → ℝ) (W : Finset (Fin n)) (p : Vec D) (r : ℝ) : ℝ :=
  ∑ s : W → Bool, pieceRadius u β W p r (extendW W s)

/-- The lune `W`: the intersection of the positive open caps of the zones `a` and `b`. -/
def lune (u : Fin n → Vec D) (β : Fin n → ℝ) (a b : Fin n) : Set (Vec D) :=
  {x | ‖x‖ = 1 ∧ sin (β a) < ⟪u a, x⟫ ∧ sin (β b) < ⟪u b, x⟫}

/-- The smallest Rayleigh quotient `λ_min(H) = min_{‖x‖ = 1} x^T H x` of a square matrix. -/
def lamMin {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) : ℝ :=
  ⨅ x : {x : ι → ℝ // ∑ i, x i ^ 2 = 1}, x.1 ⬝ᵥ H.mulVec x.1

/-- The subfamily of `x` indexed by `S`, in increasing order of indices. -/
def sub {X : Type*} (x : Fin n → X) (S : Finset (Fin n)) : Fin S.card → X :=
  fun k => x (S.orderEmbOfFin rfl k)

/-- `e_S`: the total half-width of the zones omitted by `S`. -/
def omitted (β : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ∉ S), β i

/-- `b_S`: the largest half-width in `S`. -/
def maxWidth (β : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ⨆ i : S, β i

/-- `f(t) = arcsin(t^{-1/2})` for `t ≥ 1`. -/
def farc (t : ℝ) : ℝ := arcsin (t ^ (-(1 / 2 : ℝ)))

/-- Volume sampling: `p_S = det G_S / det F_R` for the `d`-subsets `S` of a family `V`. -/
def volProb {m : ℕ} (V : Fin m → Vec D) (S : Finset (Fin m)) : ℝ :=
  (gram (sub V S)).det / (frameMatrix V).det

/-- `K_R = T_R (I - V^T F_R⁻¹ V) + V^T F_R⁻² V`. -/
def kernelK {m : ℕ} (V : Fin m → Vec D) : Matrix (Fin m) (Fin m) ℝ :=
  (frameMatrix V)⁻¹.trace • (1 - (poleMatrix V).transpose * (frameMatrix V)⁻¹ * poleMatrix V) +
    (poleMatrix V).transpose * ((frameMatrix V)⁻¹ * (frameMatrix V)⁻¹) * poleMatrix V

/-- A matching on `Fin d`: pairwise disjoint pairs `(i, j)` with `i < j`. -/
structure Matching (d : ℕ) where
  edges : Finset (Fin d × Fin d)
  lt : ∀ e ∈ edges, e.1 < e.2
  disjoint : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- Equation (15): `A_τ(K, w) = ∑_i K_ii w_i² + 2 ∑_{(i,j) ∈ M} τ_ij K_ij w_i w_j`. -/
def moment {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (K : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) : ℝ :=
  ∑ i, K i i * w i ^ 2 +
    2 * ∑ e : M.edges, (if τ e then (1 : ℝ) else -1) * K e.1.1 e.1.2 * w e.1.1 * w e.1.2

/-- `E_τ`: the uniform average over the `2^{|M|}` product choices. -/
def avgTau {d : ℕ} (M : Matching d) (f : (M.edges → Bool) → ℝ) : ℝ :=
  (∑ τ : M.edges → Bool, f τ) / 2 ^ M.edges.card

end TightFrameZones
