/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Section 2.1: arc lengths on the circle -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

section Circle

open MeasureTheory Filter
open scoped Pointwise

/-! ## The unit vector at angle `t` -/

/-- The unit vector `(cos t, sin t)`. -/
private def unitAt (t : ℝ) : Vec 2 := !₂[cos t, sin t]

private theorem inner_unitAt (s t : ℝ) : ⟪unitAt s, unitAt t⟫ = cos (s - t) := by
  simp [unitAt, PiLp.inner_apply, Fin.sum_univ_two, cos_sub]
  ring

private theorem norm_unitAt (t : ℝ) : ‖unitAt t‖ = 1 := by
  have h : ‖unitAt t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitAt, sub_self, cos_zero]
  nlinarith [norm_nonneg (unitAt t)]

private theorem continuous_unitAt : Continuous unitAt := by
  unfold unitAt
  fun_prop

private theorem unitAt_add_two_pi (t : ℝ) : unitAt (t + 2 * π) = unitAt t := by
  simp [unitAt]

/-- The angle between two unit vectors of the circle. -/
private theorem angle_unitAt {s t : ℝ} (h : |s - t| ≤ π) :
    angle (unitAt s) (unitAt t) = |s - t| := by
  rw [InnerProductGeometry.angle, inner_unitAt, norm_unitAt, norm_unitAt, mul_one, div_one,
    ← cos_abs, arccos_cos (abs_nonneg _) h]

/-- Every unit vector is `unitAt (α + θ)` for some `θ ∈ (-π, π]`. -/
private theorem exists_unitAt {x : Vec 2} (hx : ‖x‖ = 1) (α : ℝ) :
    ∃ θ ∈ Ioc (-π) π, x = unitAt (α + θ) := by
  set z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = 1 := by
    have hx2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    have h2 : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk, ← hx2, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp [Fin.sum_univ_two, sq]
    nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hxt : x = unitAt (Complex.arg z) := by
    ext i
    fin_cases i
    · simp [unitAt, Complex.cos_arg hz0, hz, z]
    · simp [unitAt, Complex.sin_arg, hz, z]
  refine ⟨toIocMod two_pi_pos (-π) (Complex.arg z - α), ?_, ?_⟩
  · have h := toIocMod_mem_Ioc two_pi_pos (-π) (Complex.arg z - α)
    rwa [show -π + 2 * π = π by ring] at h
  · rw [hxt, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul,
      show ∀ a b c : ℝ, a + (b - a - c) = b - c from fun a b c => by ring]
    simp [unitAt, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

/-! ## Two cosine facts -/

/-- For `0 ≤ a ≤ π/2` and `|t| < 3π/2`: `cos a < cos t ↔ |t| < a`. -/
private theorem arc_cos_lt_iff {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π / 2)
    (ht : |t| < π + π / 2) : cos a < cos t ↔ |t| < a := by
  rw [← cos_abs t]
  by_cases hp : |t| ≤ π
  · exact Real.strictAntiOn_cos.lt_iff_gt ⟨ha, by linarith [pi_pos]⟩ ⟨abs_nonneg t, hp⟩
  · replace hp := lt_of_not_ge hp
    have h1 : cos |t| < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith) ht
    have h2 : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha'⟩
    constructor <;> intro h <;> linarith

/-! ## The measure on the circle in angular coordinates -/

/-- The open sector over `S`, written as a measurable set. -/
private theorem sector_eq (S : Set (Vec 2)) :
    Ioo (0 : ℝ) 1 • (Metric.sphere (0 : Vec 2) 1 ∩ S) =
      {z | ‖z‖ ∈ Ioo (0 : ℝ) 1 ∧ ‖z‖⁻¹ • z ∈ S} := by
  ext z
  rw [Set.mem_smul]
  constructor
  · rintro ⟨r, hr, x, ⟨hx1, hxS⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx1
    have hn : ‖r • x‖ = r := by rw [norm_smul, hx1, mul_one, Real.norm_of_nonneg hr.1.le]
    refine ⟨by rw [hn]; exact hr, ?_⟩
    rw [hn, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
    exact hxS
  · rintro ⟨hz, hzS⟩
    refine ⟨‖z‖, hz, ‖z‖⁻¹ • z, ⟨?_, hzS⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.1.ne']
    · rw [smul_smul, mul_inv_cancel₀ hz.1.ne', one_smul]

private theorem lintegral_radial :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_id'.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => le_of_lt hr.1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- The volume of the open sector over `S` is half the angular measure of `S`. -/
private theorem volume_sector {S : Set (Vec 2)} (hS : MeasurableSet S) :
    volume {z : Vec 2 | ‖z‖ ∈ Ioo (0 : ℝ) 1 ∧ ‖z‖⁻¹ • z ∈ S} =
      ENNReal.ofReal (1 / 2) * volume (Ioo (-π) π ∩ unitAt ⁻¹' S) := by
  set T := {z : Vec 2 | ‖z‖ ∈ Ioo (0 : ℝ) 1 ∧ ‖z‖⁻¹ • z ∈ S}
  set A := Ioo (-π) π ∩ unitAt ⁻¹' S
  have hT : MeasurableSet T :=
    (measurable_norm measurableSet_Ioo).inter ((measurable_norm.inv.smul measurable_id) hS)
  have hA : MeasurableSet A := measurableSet_Ioo.inter (continuous_unitAt.measurable hS)
  let g : ℝ × ℝ → Vec 2 := fun p => WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)
  have hg : MeasurePreserving g :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hgT : MeasurableSet (g ⁻¹' T) := hg.measurable hT
  have hP : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ A) := measurableSet_Ioo.prod hA
  have hsub : Ioo (0 : ℝ) 1 ×ˢ A ⊆ polarCoord.target :=
    prod_mono Ioo_subset_Ioi_self inter_subset_left
  -- in polar coordinates the sector is a product
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (g ⁻¹' T).indicator 1 (polarCoord.symm p) =
        (Ioo (0 : ℝ) 1 ×ˢ A).indicator (fun q => ENNReal.ofReal q.1) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hgp : g (polarCoord.symm (r, θ)) = r • unitAt θ := by
      ext i
      fin_cases i <;> simp [g, unitAt]
    have hn : ‖r • unitAt θ‖ = r := by
      rw [norm_smul, norm_unitAt, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
    have hmem : polarCoord.symm (r, θ) ∈ g ⁻¹' T ↔ (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ A := by
      change g (polarCoord.symm (r, θ)) ∈ T ↔ _
      rw [hgp]
      change (‖r • unitAt θ‖ ∈ Ioo (0 : ℝ) 1 ∧ ‖r • unitAt θ‖⁻¹ • (r • unitAt θ) ∈ S) ↔
        (r ∈ Ioo (0 : ℝ) 1 ∧ θ ∈ Ioo (-π) π ∧ unitAt θ ∈ S)
      rw [hn, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
      exact ⟨fun h => ⟨h.1, hθ, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    by_cases h : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ A
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mpr h)]
      simp
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hmem.mp h'))]
      simp
  calc volume T = volume (g ⁻¹' T) := (hg.measure_preimage hT.nullMeasurableSet).symm
    _ = ∫⁻ p, (g ⁻¹' T).indicator 1 p := (lintegral_indicator_one hgT).symm
    _ = ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • (g ⁻¹' T).indicator 1 (polarCoord.symm p) :=
        (lintegral_comp_polarCoord_symm _).symm
    _ = ∫⁻ p in polarCoord.target,
          (Ioo (0 : ℝ) 1 ×ˢ A).indicator (fun q => ENNReal.ofReal q.1) p :=
        setLIntegral_congr_fun polarCoord.open_target.measurableSet key
    _ = ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ A, ENNReal.ofReal p.1 := by
        rw [lintegral_indicator hP, Measure.restrict_restrict hP, inter_eq_left.mpr hsub]
    _ = ∫⁻ p, ENNReal.ofReal p.1 * (fun _ => (1 : ENNReal)) p.2
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict A)) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
        simp
    _ = (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r) * ∫⁻ _ in A, 1 :=
        lintegral_prod_mul ENNReal.measurable_ofReal.aemeasurable aemeasurable_const
    _ = ENNReal.ofReal (1 / 2) * volume A := by rw [lintegral_radial, setLIntegral_one]

/-- The circle measure in the angle `θ ∈ (-π, π)`. -/
private theorem toSphere_eq_angles {S : Set (Vec 2)} (hS : MeasurableSet S) :
    volume.toSphere (Subtype.val ⁻¹' S : Set (Metric.sphere (0 : Vec 2) 1)) =
      volume (Ioo (-π) π ∩ unitAt ⁻¹' S) := by
  have hs : MeasurableSet (Subtype.val ⁻¹' S : Set (Metric.sphere (0 : Vec 2) 1)) :=
    measurable_subtype_coe hS
  rw [Measure.toSphere_apply' _ hs, Subtype.image_preimage_coe, finrank_euclideanSpace_fin,
    sector_eq, volume_sector hS, ← mul_assoc]
  have h2 : ((2 : ℕ) : ENNReal) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show ((2 : ℕ) : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h2, one_mul]

/-- A window of length `2π` for a measurable `2π`-periodic set of angles may be shifted. -/
private theorem window_shift {P : Set ℝ} (hP : MeasurableSet P)
    (hper : ∀ t, t + 2 * π ∈ P ↔ t ∈ P) (a b : ℝ) :
    volume (Ioc a (a + 2 * π) ∩ P) = volume (Ioc b (b + 2 * π) ∩ P) := by
  have hfun : Function.Periodic (P.indicator (1 : ℝ → ℝ)) (2 * π) := by
    intro t
    by_cases h : t ∈ P
    · simp [indicator_of_mem h, indicator_of_mem ((hper t).mpr h)]
    · simp [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hper t).mp h'))]
  have hreal (c : ℝ) :
      (volume (Ioc c (c + 2 * π) ∩ P)).toReal = ∫ x in c..c + 2 * π, P.indicator 1 x := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_indicator_one hP,
      measureReal_def, Measure.restrict_apply hP, inter_comm]
  have hfin (c : ℝ) : volume (Ioc c (c + 2 * π) ∩ P) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne
  rw [← ENNReal.ofReal_toReal (hfin a), ← ENNReal.ofReal_toReal (hfin b), hreal, hreal,
    hfun.intervalIntegral_add_eq]

/-- The circle measure in the angle `θ ∈ (-π, π]` measured from any base angle `α`. -/
private theorem toSphere_eq_shift {S : Set (Vec 2)} (hS : MeasurableSet S) (α : ℝ) :
    volume.toSphere (Subtype.val ⁻¹' S : Set (Metric.sphere (0 : Vec 2) 1)) =
      volume (Ioc (-π) π ∩ (fun θ => unitAt (α + θ)) ⁻¹' S) := by
  have hP : MeasurableSet (unitAt ⁻¹' S) := continuous_unitAt.measurable hS
  have hper : ∀ t, t + 2 * π ∈ unitAt ⁻¹' S ↔ t ∈ unitAt ⁻¹' S := fun t => by
    rw [mem_preimage, mem_preimage, unitAt_add_two_pi]
  have hset : Ioc (-π) π ∩ (fun θ => unitAt (α + θ)) ⁻¹' S =
      (fun θ => α + θ) ⁻¹' (Ioc (α - π) (α - π + 2 * π) ∩ unitAt ⁻¹' S) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioc, mem_preimage]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [toSphere_eq_angles hS, measure_congr (Ioo_ae_eq_Ioc.inter (EventuallyEq.refl _ _)), hset,
    measure_preimage_add, ← window_shift hP hper (-π), show -π + 2 * π = π by ring]

/-! ## Zones and cells as arcs -/

private theorem measurableSet_cell (u : Fin n → Vec 2) (β : Fin n → ℝ) (e : Signs n) :
    MeasurableSet (cell u β e) := by
  have h : cell u β e = {x | ‖x‖ = 1} ∩ ⋂ i, {x | sin (β i) < ⟪oriented u e i, x⟫} := by
    ext x
    simp [cell]
  rw [h]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (MeasurableSet.iInter fun i => (isOpen_lt continuous_const (by fun_prop)).measurableSet)

/-- One closed zone of half-width `b` has length at most `4b`. -/
private theorem zone_length (v : Vec 2) (hv : ‖v‖ = 1) {b : ℝ} (hb : 0 ≤ b) (hL : b ≤ π / 2) :
    volume.toSphere (Subtype.val ⁻¹' {x : Vec 2 | ‖x‖ = 1 ∧ |⟪v, x⟫| ≤ sin b} :
      Set (Metric.sphere (0 : Vec 2) 1)) ≤ ENNReal.ofReal (4 * b) := by
  obtain ⟨c, -, hc⟩ := exists_unitAt hv 0
  rw [zero_add] at hc
  subst hc
  have hZ : MeasurableSet {x : Vec 2 | ‖x‖ = 1 ∧ |⟪unitAt c, x⟫| ≤ sin b} := by
    rw [Set.ofPred_and]
    exact ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le (f := fun x : Vec 2 => |⟪unitAt c, x⟫|) (by fun_prop)
        continuous_const)).measurableSet
  rw [toSphere_eq_shift hZ c]
  calc _ ≤ volume (Icc (π / 2 - b) (b + π / 2) ∪ Icc (-(b + π / 2)) (-(π / 2 - b))) := by
        refine measure_mono ?_
        rintro θ ⟨hθ, -, hθZ⟩
        rw [inner_unitAt, show c - (c + θ) = -θ by ring, cos_neg] at hθZ
        have habs : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
        -- near the pole the cosine is too large
        have h1 : π / 2 - b ≤ |θ| := by
          by_contra! h
          have hc := (arc_cos_lt_iff (by linarith) (by linarith) (by linarith [pi_pos])).mpr h
          rw [cos_pi_div_two_sub] at hc
          linarith [le_abs_self (cos θ)]
        -- near the antipode the cosine is too negative
        have h2 : |θ| ≤ b + π / 2 := by
          by_contra! h
          have hc := Real.strictAntiOn_cos ⟨by linarith [pi_pos], by linarith⟩
            ⟨abs_nonneg θ, habs⟩ h
          rw [cos_abs, cos_add_pi_div_two] at hc
          linarith [neg_abs_le (cos θ)]
        rcases le_or_gt 0 θ with h | h
        · rw [abs_of_nonneg h] at h1 h2
          exact Or.inl ⟨h1, h2⟩
        · rw [abs_of_neg h] at h1 h2
          exact Or.inr ⟨by linarith, by linarith⟩
    _ ≤ volume (Icc (π / 2 - b) (b + π / 2)) + volume (Icc (-(b + π / 2)) (-(π / 2 - b))) :=
        measure_union_le _ _
    _ = ENNReal.ofReal (4 * b) := by
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        ring_nf

/-- A cell is an open arc of length twice its signed radius. -/
private theorem cell_length (hn : 1 ≤ n) (u : Fin n → Vec 2) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (e : Signs n) :
    volume.toSphere (Subtype.val ⁻¹' cell u β e : Set (Metric.sphere (0 : Vec 2) 1)) =
      ENNReal.ofReal (2 * radius u β e) := by
  by_cases hne : (cell u β e).Nonempty
  swap
  · have h0 : radius u β e = 0 := le_antisymm
      (not_lt.mp fun h => hne ((radius_pos_iff_cell hn hu hb hL).mp h)) (radius_nonneg _ _ _)
    rw [not_nonempty_iff_eq_empty.mp hne, h0]
    simp
  have hL2 (i : Fin n) : β i ≤ π / 2 := hL i
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨α, -, hα⟩ := exists_unitAt hx0.1 0
  rw [zero_add] at hα
  choose δ hδ hw using fun i => exists_unitAt (oriented_unit hu e i) α
  have hinner (i : Fin n) (θ : ℝ) : ⟪oriented u e i, unitAt (α + θ)⟫ = cos (θ - δ i) := by
    rw [hw i, inner_unitAt, show α + δ i - (α + θ) = -(θ - δ i) by ring, cos_neg]
  -- the centre `α` lies in every cap, so `|δ i| < π/2 - β i`
  have hδa (i : Fin n) : |δ i| < π / 2 - β i := by
    have h := hx0.2 i
    have h0 : ⟪oriented u e i, x0⟫ = cos (δ i) := by
      simpa [hα] using hinner i 0
    rw [h0, ← cos_pi_div_two_sub] at h
    exact (arc_cos_lt_iff (by linarith [hL2 i]) (by linarith [hb i])
      (by linarith [abs_le.mpr ⟨(hδ i).1.le, (hδ i).2⟩, pi_pos])).mp h
  -- along the circle, the cell is the open interval `(lo, hi)`
  have hne' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set lo := Finset.univ.sup' hne' (fun i => δ i - (π / 2 - β i)) with hlo
  set hi := Finset.univ.inf' hne' (fun i => δ i + (π / 2 - β i)) with hhi
  have hcap (i : Fin n) {θ : ℝ} (hθ : |θ| ≤ π) :
      sin (β i) < ⟪oriented u e i, unitAt (α + θ)⟫ ↔ |θ - δ i| < π / 2 - β i := by
    rw [hinner, ← cos_pi_div_two_sub]
    refine arc_cos_lt_iff (by linarith [hL2 i]) (by linarith [hb i]) ?_
    have := abs_lt.mp (hδa i)
    have := abs_le.mp hθ
    exact abs_sub_lt_iff.mpr ⟨by linarith [hb i], by linarith [hb i]⟩
  have hmem (θ : ℝ) :
      θ ∈ Ioc (-π) π ∩ (fun t => unitAt (α + t)) ⁻¹' cell u β e ↔ θ ∈ Ioo lo hi := by
    rw [mem_Ioo, Finset.sup'_lt_iff, Finset.lt_inf'_iff]
    constructor
    · rintro ⟨hθ, -, hθc⟩
      have habs : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      have h (i : Fin n) := abs_sub_lt_iff.mp ((hcap i habs).mp (hθc i))
      exact ⟨fun i _ => by linarith [(h i).2], fun i _ => by linarith [(h i).1]⟩
    · rintro ⟨h1, h2⟩
      have hab (i : Fin n) : |θ - δ i| < π / 2 - β i :=
        abs_sub_lt_iff.mpr ⟨by linarith [h2 i (Finset.mem_univ _)],
          by linarith [h1 i (Finset.mem_univ _)]⟩
      have h0 := abs_lt.mp (hδa ⟨0, hn⟩)
      have h0' := abs_sub_lt_iff.mp (hab ⟨0, hn⟩)
      have hθ : θ ∈ Ioc (-π) π := ⟨by linarith [hb ⟨0, hn⟩], by linarith [hb ⟨0, hn⟩]⟩
      have habs : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      exact ⟨hθ, norm_unitAt _, fun i => (hcap i habs).mpr (hab i)⟩
  have hset : Ioc (-π) π ∩ (fun t => unitAt (α + t)) ⁻¹' cell u β e = Ioo lo hi :=
    Set.ext hmem
  have h0 : lo < 0 ∧ 0 < hi := by
    refine (hmem 0).mp ⟨⟨by linarith [pi_pos], pi_pos.le⟩, ?_⟩
    change unitAt (α + 0) ∈ cell u β e
    rw [add_zero, ← hα]
    exact hx0
  rw [toSphere_eq_shift (measurableSet_cell u β e) α, hset, Real.volume_Ioo]
  congr 1
  have hlo_le (i : Fin n) : δ i - (π / 2 - β i) ≤ lo :=
    Finset.le_sup' (fun i => δ i - (π / 2 - β i)) (Finset.mem_univ i)
  have hhi_le (i : Fin n) : hi ≤ δ i + (π / 2 - β i) :=
    Finset.inf'_le (fun i => δ i + (π / 2 - β i)) (Finset.mem_univ i)
  suffices radius u β e = (hi - lo) / 2 by rw [this]; ring
  apply le_antisymm
  · -- an inscribed arc of radius `r` lies in `(lo, hi)`
    apply radius_le_of_forall (by linarith)
    intro x r hr hfit
    obtain ⟨θ, hθ, rfl⟩ := exists_unitAt hfit.1 α
    have habs : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    have key (i : Fin n) : |θ - δ i| + r ≤ π / 2 - β i := by
      have hf := hfit.2 i
      rw [hw i] at hf
      have hf' : angle (unitAt (α + θ)) (unitAt (α + δ i)) + β i + r ≤ π / 2 := hf
      have hang : angle (unitAt (α + θ)) (unitAt (α + δ i)) < π / 2 - β i := by linarith
      have hcos : cos (π / 2 - β i) < cos (θ - δ i) := by
        have hc := Real.strictAntiOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
          ⟨by linarith [hL2 i], by linarith [hb i, pi_pos]⟩ hang
        rwa [cos_angle, norm_unitAt, norm_unitAt, mul_one, div_one, inner_unitAt,
          show α + θ - (α + δ i) = θ - δ i by ring] at hc
      have h3 : |θ - δ i| < π + π / 2 := by
        have := abs_lt.mp (hδa i)
        have := abs_le.mp habs
        exact abs_sub_lt_iff.mpr ⟨by linarith [hb i], by linarith [hb i]⟩
      have hlt := (arc_cos_lt_iff (by linarith [hL2 i]) (by linarith [hb i]) h3).mp hcos
      have hθδ : |α + θ - (α + δ i)| ≤ π := by
        rw [show α + θ - (α + δ i) = θ - δ i by ring]
        linarith [hL2 i, hb i, pi_pos]
      rw [angle_unitAt hθδ, show α + θ - (α + δ i) = θ - δ i by ring] at hf'
      linarith
    have h1 : θ + r ≤ hi := (Finset.le_inf'_iff hne' _).mpr fun i _ => by
      linarith [(abs_sub_le_iff.mp (show |θ - δ i| ≤ π / 2 - β i - r by linarith [key i])).1]
    have h2 : lo ≤ θ - r := (Finset.sup'_le_iff hne' _).mpr fun i _ => by
      linarith [(abs_sub_le_iff.mp (show |θ - δ i| ≤ π / 2 - β i - r by linarith [key i])).2]
    linarith
  · -- the arc centred at the midpoint of `(lo, hi)` fits
    apply le_radius_of_fits hn (x := unitAt (α + (lo + hi) / 2))
    refine ⟨norm_unitAt _, fun i => ?_⟩
    have hd : |α + (lo + hi) / 2 - (α + δ i)| ≤ π / 2 - β i - (hi - lo) / 2 := by
      rw [show α + (lo + hi) / 2 - (α + δ i) = (lo + hi) / 2 - δ i by ring]
      exact abs_sub_le_iff.mpr ⟨by linarith [hhi_le i], by linarith [hlo_le i]⟩
    rw [hw i, angle_unitAt (by linarith [hb i, pi_pos])]
    change _ ≤ π / 2
    linarith

end Circle

theorem rank_two_lengths_proved (hn : 1 ≤ n) (u : Fin n → Vec 2) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (MeasureTheory.volume.toSphere (Subtype.val ⁻¹' (⋃ i, zone u β i))).toReal ≤
        4 * ∑ i, β i ∧
      (components u β).Finite ∧
      ∀ C : Finset (Set (Vec 2)), (C : Set (Set (Vec 2))) = components u β →
        (MeasureTheory.volume.toSphere (Subtype.val ⁻¹' uncovered u β)).toReal =
          2 * ∑ K ∈ C, inradius K := by
  classical
  refine ⟨?_, (geometric_iff_signed (by norm_num) hn hu hb hL).1, ?_⟩
  · -- covered length: subadditivity over the zones
    have hcov : MeasureTheory.volume.toSphere (Subtype.val ⁻¹' (⋃ i, zone u β i)) ≤
        ENNReal.ofReal (4 * ∑ i, β i) := by
      rw [preimage_iUnion, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [hb i])]
      exact (MeasureTheory.measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun i _ => zone_length (u i) (hu i) (hb i) (hL i))
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hb i)) hcov
  · -- uncovered length: the cells are disjoint arcs of length `2 r_e`
    intro C hC
    have bij := components_image hn hu hb hL
    have hCeq : C = (liveSigns u β).image (cell u β) := by
      apply Finset.coe_injective
      rw [hC, Finset.coe_image, bij.image_eq]
    have hsum : ∑ K ∈ C, inradius K = ∑ e : Signs n, radius u β e := by
      rw [hCeq, Finset.sum_image bij.injOn, ← sum_live_radius]
      exact Finset.sum_congr rfl fun e _ => inradius_eq_radius (by norm_num) hu hb hL e
    have hunc : uncovered u β = ⋃ e, cell u β e := by
      ext x
      constructor
      · intro hx
        obtain ⟨e, he⟩ := exists_cell_of_uncovered hx
        exact mem_iUnion.mpr ⟨e, he⟩
      · intro hx
        obtain ⟨e, he⟩ := mem_iUnion.mp hx
        exact cell_uncovered u β e he
    have hdisj : Pairwise (Function.onFun Disjoint fun e : Signs n =>
        (Subtype.val ⁻¹' cell u β e : Set (Metric.sphere (0 : Vec 2) 1))) :=
      fun e f hef => Set.disjoint_left.mpr fun x hxe hxf => hef (cell_sign_unique hb hL hxe hxf)
    rw [hunc, preimage_iUnion, MeasureTheory.measure_iUnion hdisj
      (fun e => measurable_subtype_coe (measurableSet_cell u β e)), tsum_fintype]
    simp_rw [cell_length hn u hu β hb hL]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => by linarith [radius_nonneg u β e]),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun e _ => by linarith [radius_nonneg u β e]),
      ← Finset.mul_sum, hsum]

end TightFrameZones
