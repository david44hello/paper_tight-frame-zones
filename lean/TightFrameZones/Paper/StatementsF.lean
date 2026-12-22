/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Paper.Statements

/-! # The tight-frame results of Theorem 1.1 and Corollary 2.1 as one declaration

`tight_frame_common_width` collects the conclusions of Theorem 1.1 and Corollary 2.1, including the
bound in the proof of Corollary 2.1, for tight-frame poles at a common half-width
`0 ≤ α ≤ L`, in ambient dimension at least two. It is the conjunction of the rows `theorem_1_1`,
`theorem_1_1_linear`, `corollary_2_1_bound`, `corollary_2_1_q2`, `corollary_2_1_q3`,
`theorem_1_1_threshold` and `theorem_1_1_asymptotic`, and is proved from them. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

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
        ∀ α : ℝ, 0 ≤ α → α ≤ L → componentBound u (common n α)) :=
  ⟨fun _ _ u hD hu htf α hα hαL =>
    ⟨fun hd hn => theorem_1_1 hD u hu htf hd hn α hα hαL,
     fun hn => theorem_1_1_linear hD u hu htf hn α hα hαL,
     fun hn => corollary_2_1_bound hD u hu htf hn α hα hαL,
     fun hq hn => corollary_2_1_q2 hD u hu htf hq hn α hα hαL,
     fun hq hn => corollary_2_1_q3 hD u hu htf hq hn α hα hαL,
     fun a ha ha' hna hd => theorem_1_1_threshold a ha ha' hD u hu htf hna hd α hα hαL⟩,
   fun a ha ha' => theorem_1_1_asymptotic a ha ha'⟩

end TightFrameZones
