/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The narrowest-wall multiplier inequality -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators


/-- Each pair of the three product differences has nonpositive sum.
Decomposing the triangle weights into pair weights handles all ties. -/
theorem narrow_excess {a b k o p q w : ℝ} (hk : 0 ≤ k)
    (ha : k ≤ a) (hb : k ≤ b) (ho : k ≤ o)
    (hp : p ≤ q + w) (hq : q ≤ p + w) (hw : w ≤ p + q) :
    p * (a*k - b*o) + q * (b*k - a*o) + w * (o*k - a*b) ≤ 0 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hp)
    (mul_nonneg (by linarith : 0 ≤ b + o) (sub_nonneg.mpr ha))
  have h₂ := mul_nonneg (sub_nonneg.mpr hq)
    (mul_nonneg (by linarith : 0 ≤ a + o) (sub_nonneg.mpr hb))
  have h₃ := mul_nonneg (sub_nonneg.mpr hw)
    (mul_nonneg (by linarith : 0 ≤ a + b) (sub_nonneg.mpr ho))
  linarith only [h₁, h₂, h₃]

/-- Tangents of the four widths, the three opposite-edge weights, the
four kernel coefficients, and the shift for one two-against-two split. -/
structure SplitData where
  A : ℝ
  B : ℝ
  K : ℝ
  O : ℝ
  P : ℝ
  Q : ℝ
  W : ℝ
  gA : ℝ
  gB : ℝ
  gK : ℝ
  gO : ℝ
  z : ℝ
  h : ℝ
  ppos : 0 < P
  qpos : 0 < Q
  wpos : 0 < W
  zpos : 0 < z
  ptri : P ≤ Q + W
  qtri : Q ≤ P + W
  wtri : W ≤ P + Q
  rowA : gA = W*B + P*K + Q*O
  rowB : gB = W*A + Q*K + P*O
  rowK : gK = P*A + Q*B + W*O
  rowO : gO = Q*A + P*B + W*K
  shift : 2*W*h = (P + Q - W)*z

namespace SplitData
variable (s : SplitData)

def E := s.gA * (s.A + s.z) + s.gB * (s.B + s.z) -
  s.gK * (s.K + s.z) - s.gO * (s.O + s.z)

def delta := (s.A - s.h) * (s.B - s.h) - (s.K - s.h) * (s.O - s.h)

theorem h_nonneg : 0 ≤ s.h := by
  apply nonneg_of_mul_nonneg_right _ (by linarith [s.wpos] : 0 < 2 * s.W)
  rw [s.shift]
  exact mul_nonneg (sub_nonneg.mpr s.wtri) s.zpos.le

theorem E_eq : s.E = 2 * s.W * s.delta := by
  unfold E delta
  rw [s.rowA, s.rowB, s.rowK, s.rowO]
  linear_combination (s.A + s.B - s.K - s.O) * s.shift

theorem E_nonneg (hrest : s.h < s.K) (hko : s.K ≤ s.O)
    (hka : s.K ≤ s.A) (hob : s.O ≤ s.B) : 0 ≤ s.E := by
  rw [s.E_eq]
  exact mul_nonneg (mul_nonneg (by norm_num) s.wpos.le)
    (sub_nonneg.mpr (mul_le_mul (show s.K - s.h ≤ s.A - s.h by linarith)
      (show s.O - s.h ≤ s.B - s.h by linarith) (by linarith) (by linarith)))

/-- A least width makes the strict multiplier inequality impossible. -/
theorem narrow (hrest : s.h < s.K) (hka : s.K ≤ s.A) (hkb : s.K ≤ s.B)
    (hko : s.K ≤ s.O) :
    s.gK * (s.K - s.h) - s.gO * (s.O - s.h) ≤ s.E / 2 := by
  have he := narrow_excess (k := s.K - s.h) (a := s.A - s.h) (b := s.B - s.h)
    (o := s.O - s.h) (by linarith) (by linarith) (by linarith) (by linarith)
    s.ptri s.qtri s.wtri
  have hlast := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (add_nonneg (add_nonneg s.ppos.le s.qpos.le) s.wpos.le) s.h_nonneg)
    (sub_nonpos.mpr hko)
  rw [s.rowK, s.rowO, s.E_eq]
  unfold delta
  linarith only [he, hlast]

/-- Strict negativity of the lone negative coefficient yields the opposite
inequality, including the zero-excess case of four equalities. -/
theorem multiplier {D : ℝ}
    (hbalance : s.gA * (s.A + s.z) + s.gB * (s.B + s.z) -
      s.gK * (s.K + s.z) + s.gO * D = 0)
    (hstrict : s.gK * (s.Q * (s.A + s.z) + s.P * (s.B + s.z) - s.W * (s.K + s.z)) <
      s.gO * (s.P * (s.A + s.z) + s.Q * (s.B + s.z) + s.W * D)) :
    s.E / 2 < s.gK * (s.K - s.h) - s.gO * (s.O - s.h) := by
  have he : s.gO * D = -s.gO * (s.O + s.z) - s.E := by unfold E; linarith
  have hk : s.P * (s.A + s.z) + s.Q * (s.B + s.z) - s.W * (s.O + s.z) =
      s.gK - 2 * s.W * (s.O - s.h) := by rw [s.rowK]; linarith only [s.shift]
  have ho : s.Q * (s.A + s.z) + s.P * (s.B + s.z) - s.W * (s.K + s.z) =
      s.gO - 2 * s.W * (s.K - s.h) := by rw [s.rowO]; linarith only [s.shift]
  rw [ho] at hstrict
  apply lt_of_mul_lt_mul_left _ s.wpos.le
  linarith only [hstrict, congrArg (fun a => s.gO * a) hk, congrArg (fun a => s.W * a) he]

end SplitData
end SphericalZones.Four
