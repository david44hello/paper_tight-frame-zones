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

/-! # The numbered results of the paper on spherical zones

Closed zones on the unit sphere of `ℝ^D`, `D ≥ 2`, have unit poles `u i` and half-widths `β i`.
`Φ` is the sum of the half-widths and of one inradius for each antipodal pair of uncovered
components. Opposite components have equal inradii, so this is half the sum over all components.
`PhiAtLeast` states `Φ ≥ c`, and `componentBound` states `Φ ≥ L = π/2`. Both include that the
set of components is finite.

The file states Theorem 1.1 with Corollary 2.1, Theorem 2.2, Theorem 3.1, Proposition 3.2,
Lemma 4.1, Proposition 4.2, Theorem 5.1, Lemma 6.1 and Theorem 6.2. Only Mathlib is imported. -/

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

/-- Theorem 1.1 and Corollary 2.1. Let `u_1, …, u_n` be unit poles in `ℝ^D`, `D ≥ 2`, that form a
tight frame of rank `d` (the dimension of their span, which may be a proper subspace), let all
half-widths be `α ∈ [0, L]`, and let `ρ = q/d = (n - d)/d`. (i) `d ≥ 9` and `n ≤ 5d/4` give `Φ ≥ L`.
(ii) `n ≥ 3` gives `Φ ≥ √d g(ρ)`. (iii) `n ≥ 3` gives `Φ ≥ (√d/n)(1 + (n-1) g(ρ))`. (iv) `q = 2`, `n
≥ 10` and (v) `q = 3`, `n ≥ 13` give `Φ ≥ L`. (vi) For `1 ≤ a < (1+√5)/2`, `n ≤ a d` and `d ≥
(L/g(a-1))²` give `Φ ≥ L`. Finally, for each such `a` a rank `d₀` that depends on `a` alone
suffices. -/
theorem tight_frame_common_width :
    (∀ (D n : ℕ) (u : Fin n → Vec D), 2 ≤ D → (∀ i, ‖u i‖ = 1) → TightFrame u →
      ∀ α : ℝ, 0 ≤ α → α ≤ L →
        (9 ≤ poleRank u → 4 * n ≤ 5 * poleRank u → componentBound u (common n α)) ∧
        (3 ≤ n → PhiAtLeast u (common n α) (Real.sqrt (poleRank u) * g (excessRatio u))) ∧
        (3 ≤ n → PhiAtLeast u (common n α)
          (Real.sqrt (poleRank u) / n * (1 + ((n : ℝ) - 1) * g (excessRatio u)))) ∧
        (n = poleRank u + 2 → 10 ≤ n → componentBound u (common n α)) ∧
        (n = poleRank u + 3 → 13 ≤ n → componentBound u (common n α)) ∧
        (∀ a : ℝ, 1 ≤ a → a < (1 + Real.sqrt 5) / 2 → (n : ℝ) ≤ a * poleRank u →
          (L / g (a - 1)) ^ 2 ≤ poleRank u → componentBound u (common n α))) ∧
    (∀ a : ℝ, 1 ≤ a → a < (1 + Real.sqrt 5) / 2 →
      ∃ d₀ : ℕ, ∀ (D n : ℕ) (u : Fin n → Vec D), 2 ≤ D → (∀ i, ‖u i‖ = 1) → TightFrame u →
        d₀ ≤ poleRank u → (n : ℝ) ≤ a * poleRank u →
        ∀ α : ℝ, 0 ≤ α → α ≤ L → componentBound u (common n α)) := by
  sorry

/-- Theorem 2.2 (projection estimate). Let `n ≥ 4` unit poles span `ℝ^D`, `D ≥ 2`, and let all
half-widths be `α ∈ [0, L]`. With the frame operator `F`, the projection `P` onto the kernel of the
pole matrix and uniform random signs `s`, `Φ ≥ n arcsin([1 - E‖Ps‖_∞]_+ / √(tr F⁻¹))`, and `E‖Ps‖_∞
≤ min(√(μ (n - D)), √(2 μ log(2n)))` with `μ = max_i P_ii`. The poles need not form a tight frame.
-/
theorem theorem_2_2 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hn : 4 ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
        (n * arcsin (pos (1 - meanSupError u) / Real.sqrt (frameMatrix u)⁻¹.trace)) ∧
      meanSupError u ≤
        min (Real.sqrt ((⨆ i, kernelProjection u i i) * ((n : ℝ) - D)))
          (Real.sqrt (2 * (⨆ i, kernelProjection u i i) * Real.log (2 * n))) := by
  sorry

open Classical in
/-- Theorem 3.1, existence. Suppose that `Φ ≥ L` fails for some arrangement (`Fails`: unit poles in
some `ℝ^D`, `D ≥ 2`, half-widths in `(0, L]`), and let `n` be the least number of zones for which it
fails. Then among all `n` unit poles in `ℝ^n` with half-widths in `[0, L]` the minimum of `Φ` is
attained, and some minimizer has the fewest components. -/
theorem theorem_3_1_exists (h : ∃ n, Fails n) :
    ∃ (u : Fin (Nat.find h) → Vec (Nat.find h)) (β : Fin (Nat.find h) → ℝ), IsSelected u β := by
  sorry

open Classical in
/-- Theorem 3.1. Suppose that `Φ ≥ L` fails for some arrangement, let `n` be the least number of
zones for which it fails, and take any selection as in `theorem_3_1_exists`. It has `Φ < L`,
positive half-widths, `n ≥ 5`, `3 ≤ m < n` and `3 ≤ d`. Here `d` is the rank of the poles and `m`
the number of antipodal pairs of cells. The statement counts components, so it reads `6 ≤ 2m < 2n`.
The bound `d < n` is `theorem_3_1_rank`. -/
theorem theorem_3_1 (h : ∃ n, Fails n) (u : Fin (Nat.find h) → Vec (Nat.find h))
    (β : Fin (Nat.find h) → ℝ) (hsel : IsSelected u β) :
    total u β < L ∧ (∀ i, 0 < β i) ∧ 5 ≤ Nat.find h ∧ 6 ≤ (components u β).ncard ∧
      (components u β).ncard < 2 * Nat.find h ∧ 3 ≤ poleRank u := by
  sorry

open Classical in
/-- Theorem 3.1, the rank. Under the hypotheses of `theorem_3_1` every such selection has `d < n`.
-/
theorem theorem_3_1_rank (h : ∃ n, Fails n) (u : Fin (Nat.find h) → Vec (Nat.find h))
    (β : Fin (Nat.find h) → ℝ) (hsel : IsSelected u β) :
    poleRank u < Nat.find h := by
  sorry

/-- Proposition 3.2. In a first failure let `a ≠ b` be two zones, let `W` be the intersection of the
open caps on the positive sides of `u a` and `u b`, and let `δ` be the angle between `u a` and `-u
b`. Then `0 < L - Φ + ∑_{K ⊆ W} r(K) ≤ (δ - β a - β b)/2`, where `K` runs over the components inside
`W`. The other orientations follow when the sign of a pole is changed. That the right side is the
inradius of `W` is `lune_inradius`. -/
theorem proposition_3_2 (u : Fin n → Vec D) (β : Fin n → ℝ) (hff : FirstFailure u β)
    (a b : Fin n) (hab : a ≠ b) :
    (components u β).Finite ∧
      ∀ (C CW : Finset (Set (Vec D))), (C : Set (Set (Vec D))) = components u β →
        (CW : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ lune u β a b} →
        0 < L - ((∑ i, β i) + (∑ K ∈ C, inradius K) / 2) + ∑ K ∈ CW, inradius K ∧
        L - ((∑ i, β i) + (∑ K ∈ C, inradius K) / 2) + ∑ K ∈ CW, inradius K ≤
          (angle (u a) (-u b) - β a - β b) / 2 := by
  sorry

/-- Proposition 3.2, the right side. Let `D ≥ 2`, unit poles and `0 ≤ β i ≤ L`, and let `β a + β b`
be smaller than the angles between `u a` and `u b` and between `u a` and `-u b`. This holds in a
first failure (`first_failure_separated` in the library). Then the lune `W` has the inradius `(δ - β
a - β b)/2`, where `δ` is the angle between `u a` and `-u b`. -/
theorem lune_inradius (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (a b : Fin n)
    (hsep : β a + β b < angle (u a) (u b) ∧ β a + β b < angle (u a) (-u b)) :
    inradius (lune u β a b) = (angle (u a) (-u b) - β a - β b) / 2 := by
  sorry

/-- Lemma 4.1, first assertion. Let `D ≥ 2`, `n ≥ 1`, unit poles and `0 ≤ β i ≤ L`. Let the open
ball `A` of center `p` and radius `0 < r < L` lie in the cell `Q` of the zones in `S` with the
orientation `e`, and let `W` be the set of zones outside `S` that meet `A`. Then there are finitely
many components, and the inradii of the components inside `Q` sum to at least `R(A)`. -/
theorem lemma_4_1_final (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) :
    (components u β).Finite ∧
      ∀ C : Finset (Set (Vec D)),
        (C : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ parentCell u β S e} →
        pieceSum u β (hits u β S p r) p r ≤ ∑ K ∈ C, inradius K := by
  sorry

/-- Lemma 4.1, inequality (9). Let `D ≥ 2`, unit poles, `0 < β i ≤ L`, and let `S` have at least two
zones. Let the open ball `A` of center `p` and radius `0 < r < L` lie in the cell `Q` of the zones
in `S` with the orientation `e`, and let `W` be the set of zones outside `S` that meet `A`. If `W`
has at most three zones or the arrangement is a first failure, then `R(A) ≥ [r - ∑_{i ∈ W} β i]_+`.
-/
theorem lemma_4_1_loss (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r)
    (hrL : r < L) (hA : openCap p r ⊆ parentCell u β S e)
    (hcase : (hits u β S p r).card ≤ 3 ∨ FirstFailure u β) :
    pos (r - ∑ i ∈ hits u β S p r, β i) ≤ pieceSum u β (hits u β S p r) p r := by
  sorry

/-- Proposition 4.2. Let `D ≥ 2`, unit poles and `0 ≤ β i ≤ L`. Let the open ball `A` of center `p`
and radius `0 < r < L` lie in the cell `Q` of the zones in `S` with the orientation `e`, and let `W`
be the set of zones outside `S` that meet `A`. Let `W` be nonempty, and for `i ∈ W` let `u i = p sin
a_i + v_i cos a_i` with `0 ≤ a_i < L` and linearly independent unit vectors `v_i` orthogonal to `p`.
Let `H` be their Gram matrix. For a sign vector `s` on `W` put `λ_s = (sᵀ H⁻¹ s)^(-1/2)`, `t_i =
(sin r / r) λ_s cos a_i`, and `c_i = sin a_i cos r` if `s_i = +`, `c_i = -sin a_i` if `s_i = -`.
Then `b_s(A) ≥ [min_{i ∈ W} (t_i r + c_i - β i)/(1 + t_i)]_+`. -/
theorem proposition_4_2 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) (a : Fin n → ℝ) (v : Fin n → Vec D)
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
  sorry

/-- Proposition 4.2, second assertion. Let `D ≥ 2`, unit poles and `0 ≤ β i ≤ L`. Let the open ball
`A` of center `p` and radius `0 < r < L` lie in the cell `Q` of the zones in `S` with the
orientation `e`, and let `W` be the set of zones outside `S` that meet `A`. Let `W` have `k ≥ 1`
zones whose poles are orthogonal to `p` and linearly independent, with Gram matrix `H`, and let `β i
≤ b` on `W`. Then `R(A) ≥ 2^k [t r - b]_+ / (1 + t)` with `t = (sin r / r) √(λ_min(H)/k)`. -/
theorem proposition_4_2_equators (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) (hW : (hits u β S p r).Nonempty)
    (hperp : ∀ i ∈ hits u β S p r, ⟪u i, p⟫ = 0)
    (hind : LinearIndependent ℝ (fun i : hits u β S p r => u i))
    (b : ℝ) (hβb : ∀ i ∈ hits u β S p r, β i ≤ b) :
    2 ^ (hits u β S p r).card *
        pos (sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) /
          (hits u β S p r).card) * r - b) /
        (1 + sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) /
          (hits u β S p r).card)) ≤
      pieceSum u β (hits u β S p r) p r := by
  sorry

/-- Theorem 5.1. Let `D ≥ 2`, unit poles of rank `d` with `2 ≤ d < n`, `0 < β i < L`, and let (i) `n
- d ≤ 3` or (ii) the arrangement be a first failure. Let `S` be a basis, so `d` linearly independent
poles, `M` a matching on `S` and `K = G_S⁻¹`. Put `B = ∑ β i`, let `e_S` be the sum of the
half-widths outside `S`, `b_S` the largest one in `S`, and `X_τ`, `Y_τ`, `Z_τ` the moments `A_τ(K,
w)` for `w = 1`, `sin β`, `cos β`. With `f(t) = arcsin(t^(-1/2))` and the uniform mean `E_τ` over
the product choices, `Φ ≥ B + 2^(d-1) E_τ[f(X_τ) - b_S - e_S]_+` and `Φ ≥ B + 2^(d-1) E_τ[[1 -
√Y_τ]_+² / √Z_τ - e_S]_+`. -/
theorem theorem_5_1 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (hind : LinearIndependent ℝ (sub u S)) (hcase : n - poleRank u ≤ 3 ∨ FirstFailure u β)
    (M : Matching S.card) :
    PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (gram (sub u S))⁻¹ 1) - maxWidth β S - omitted β S))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => sin (sub β S k))) ^ 2 /
          Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => cos (sub β S k)) -
            omitted β S))) := by
  sorry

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
      (kernelK V).trace = ((m : ℝ) - D + 1) * (frameMatrix V)⁻¹.trace := by
  sorry

/-- Theorem 6.2. Let `n > D ≥ 2` unit poles span `ℝ^D`, `0 < β i < L`, and let (i) `n - D ≤ 3` or
(ii) the arrangement be a first failure. Let `R` be a subfamily that spans `ℝ^D`, `M` a matching on
`R` and `K = K_R` as in `lemma_6_1`. Let `b̄` be the mean of the largest half-width in `S` over
volume sampling of `D`-subsets `S` of `R`, and let `ē` be the sum of the half-widths outside `R` and
of `(1 - u_iᵀ F_R⁻¹ u_i) β i` over `i ∈ R`. With `B`, `f`, `E_τ` and the moments as in
`theorem_5_1`, `Φ ≥ B + 2^(D-1) E_τ[f(X_τ) - b̄ - ē]_+` and `Φ ≥ B + 2^(D-1) E_τ[[1 - √Y_τ]_+² /
√Z_τ - ē]_+`. -/
theorem theorem_6_2 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hnd : D < n)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hcase : n - D ≤ 3 ∨ FirstFailure u β)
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
  sorry

end TightFrameZones
