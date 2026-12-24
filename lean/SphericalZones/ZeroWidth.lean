/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.LowRank
public import SphericalZones.Four.Optimum
import Mathlib.Tactic.Linarith

/-! # Zero-width chambers and the exact sum on a circle -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {r s : ℝ}

theorem zero_lower_bound (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) : L ≤ total u 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact (one_total _ 0 hu (fun _ => by simp [L]; positivity)).ge
    have hp : 1 ≤ m := by omega
    have h := Four.delete_zero hp (hu 0) (β := 0) (fun _ => le_rfl) rfl
    exact (ih hp (u := u ∘ (0 : Fin (m+1)).succAbove) (fun i => hu _)).trans h

def closedChamber (u : Fin n → Vec d) (e : Signs n) : Set (Vec d) :=
  {x | ‖x‖ = 1 ∧ ∀ i, 0 ≤ ⟪oriented u e i,x⟫}

theorem closed_chambers_cover (u : Fin n → Vec d) (hx : ‖x‖ = 1) :
    ∃ e, x ∈ closedChamber u e := by
  classical
  refine ⟨fun i => decide (0 ≤ ⟪u i,x⟫), hx, fun i => ?_⟩
  by_cases h : 0 ≤ ⟪u i,x⟫ <;> simp [oriented,h]
  linarith

theorem closed_chamber_radius (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1) (e : Signs n) :
    inradius (closedChamber u e) = radius u 0 e := by
  have hL : (0:ℝ) ≤ L := by unfold L; positivity
  have hπ : L < π := by unfold L; linarith [pi_pos]
  unfold inradius radius
  congr 1
  ext r
  constructor
  · rintro (hz | ⟨hr,x,hx,hs⟩)
    · exact Or.inl hz
    right
    refine ⟨hr,x,hx,fun i => ?_⟩
    rw [Pi.zero_apply,add_zero]
    apply closed_cap_bound hd hx (oriented_unit hu e i) hr hL hπ
    intro y hy
    rw [L,cos_pi_div_two]
    exact (hs hy).2 i
  · rintro (hz | ⟨hr,x,hf⟩)
    · exact Or.inl hz
    right
    have hs := (cap_fits_iff hd hu (fun _ => le_rfl) (fun _ => hL) hf.1 hr).mpr hf
    refine ⟨hr,x,hf.1,fun y hy => ⟨hy.1,fun i => ?_⟩⟩
    simpa using ((hs hy).2 i).le

theorem circle_combine_param (F : Frame 2) (hF : ∀ v : Vec 2, v ∈ F.plane)
    {v : Fin n → Vec 2} (hn : 1 ≤ n) (hu : ∀ i, ‖v i‖ = 1)
    {a b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : Fits v 0 e (F.pt a) r) (hb : Fits v 0 e (F.pt b) s)
    (hle : r+s ≤ b-a) (hπ : b-a ≤ π) :
    Fits v 0 e (F.pt (a+s)) (r+s) := by
  let i₀ : Fin n := ⟨0,hn⟩
  have h₀ (i) : angle (F.pt a) (oriented v e i) + r ≤ L := by simpa using ha.2 i
  have h₁ (i) : angle (F.pt b) (oriented v e i) + s ≤ L := by simpa using hb.2 i
  have hab : a ≤ b := by linarith
  have hdist := angle_le_angle_add_angle (F.pt a) (oriented v e i₀) (F.pt b)
  rw [F.angle_pt hab hπ,angle_comm (oriented v e i₀)] at hdist
  have hstrict : b-a < π := by
    have htwo : L+L = π := by unfold L; ring
    linarith [h₀ i₀,h₁ i₀]
  refine ⟨F.unit _,fun i => ?_⟩
  let w := oriented v e i
  have hw := oriented_unit hu e i
  have hL : (0:ℝ) ≤ L := by unfold L; positivity
  let m := (a+b)/2
  have positive (t : ℝ) : 0 < ⟪w,F.pt t⟫ ↔ angle (F.pt t) w < L := by
    simpa using angle_side_iff (F.unit t) hw le_rfl hL
  have hmid : angle (F.pt m) w < L := (positive m).mp
    (F.pos_between hπ (by unfold m; exact ⟨by linarith,by linarith⟩)
      ((positive a).mpr (by unfold w; linarith [h₀ i]))
      ((positive b).mpr (by unfold w; linarith [h₁ i])))
  obtain ⟨φ,hφ,habs⟩ := F.param m (hF w) hw
  have hp := abs_lt.mp (habs.trans_lt hmid)
  unfold m L at hp
  have da : angle (F.pt a) w = |φ-a| := by
    rw [← hφ,F.angle_abs (by rw [abs_le]; constructor <;> linarith)]
  have db : angle (F.pt b) w = |φ-b| := by
    rw [← hφ,F.angle_abs (by rw [abs_le]; constructor <;> linarith)]
  have hpa : |φ-a| + r ≤ L := by rw [← da]; exact h₀ i
  have hpb : |φ-b| + s ≤ L := by rw [← db]; exact h₁ i
  have hbound : |φ-(a+s)| ≤ L - (r+s) := by
    rw [abs_le]
    constructor <;> linarith [(le_abs_self (φ-a)),(neg_le_abs (φ-b))]
  change angle (F.pt (a+s)) w + 0 + (r+s) ≤ L
  rw [← hφ, F.angle_abs (hbound.trans (by unfold L; linarith [pi_pos])),add_zero]
  linarith

theorem circle_combine {v : Fin n → Vec 2} (hn : 1 ≤ n) (hu : ∀ i, ‖v i‖ = 1)
    {x y : Vec 2} (hr : 0 < r) (hs : 0 < s)
    (hx : Fits v 0 e x r) (hy : Fits v 0 e y s) (h : r+s ≤ angle x y) :
    r+s ≤ radius v 0 e := by
  obtain ⟨F,hF,hW⟩ := frame_extends (by decide : 2 ≤ 2) (W := ⊤) (by simp)
    (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ (Vec 2))) hx.1
  have hp (z) : z ∈ F.plane := hW Submodule.mem_top
  obtain ⟨t,ht,hθ⟩ := F.param 0 (hp y) hy.1
  have h0 : F.pt 0 = x := by rw [F.pt_zero,hF]
  rw [h0] at hθ
  have hπ := angle_le_pi x y
  rw [← h0] at hx
  rw [← ht] at hy
  rcases le_total 0 t with hpos|hneg
  · rw [abs_of_nonneg (sub_nonneg.mpr hpos)] at hθ
    exact le_radius_of_fits hn (circle_combine_param F hp hn hu hr hs hx hy (by linarith) (by linarith))
  · rw [abs_of_nonpos (sub_nonpos.mpr hneg)] at hθ
    rw [add_comm]
    exact le_radius_of_fits hn (circle_combine_param F hp hn hu hs hr hy hx (by linarith) (by linarith))

open Four

theorem circle_reverse_cut {v : Fin (n+1) → Vec 2} (hn : 1 ≤ n)
    (hu : ∀ i, ‖v i‖ = 1) (k : Fin (n+1)) (e : Signs n) :
    childSum v 0 k e ≤ radius (v ∘ k.succAbove) 0 e := by
  let b := (0 : Fin (n+1) → ℝ)
  let R := fun t => radius v b (extendSign k e t)
  have hsub (t : Bool) : R t ≤ radius (v ∘ k.succAbove) 0 e := by
    apply radius_le_of_forall (radius_nonneg _ _ _)
    intro y r _ hf
    exact le_radius_of_fits hn ((fits_extend_iff _).mp hf).1
  change R true + R false ≤ _
  rcases le_or_gt (R true) 0 with hr|hr
  · linarith [hsub false]
  rcases le_or_gt (R false) 0 with hs|hs
  · linarith [hsub true]
  obtain ⟨x,hx⟩ := best_of_live (Nat.succ_pos _) hu hr
  obtain ⟨y,hy⟩ := best_of_live (Nat.succ_pos _) hu hs
  obtain ⟨hx',ha⟩ := (fits_extend_iff true).mp hx.fit
  obtain ⟨hy',hb⟩ := (fits_extend_iff false).mp hy.fit
  apply circle_combine hn (fun i => hu _) hr hs hx' hy'
  simp only [ite_true,Bool.false_eq_true,ite_false,b,Pi.zero_apply,angle_neg_right] at ha hb
  unfold R b L at *
  linarith [angle_le_angle_add_angle y x (v k),angle_comm y x]

/-- On a circle every zero-width cut preserves the total inradius. -/
theorem circle_zero (hn : 1 ≤ n) (v : Fin n → Vec 2) (hu : ∀ i, ‖v i‖ = 1) :
    total v 0 = L := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact one_total _ 0 hu (fun _ => by simp [L]; positivity)
    have hp : 1 ≤ m := by omega
    let k : Fin (m+1) := 0
    have hh := ih hp (v ∘ k.succAbove) (fun _ => hu _)
    have hrev := Finset.sum_le_sum (s := Finset.univ) (fun e _ => circle_reverse_cut hp hu k e)
    rw [sum_children] at hrev
    apply le_antisymm _ (zero_lower_bound (by omega) hu)
    simp only [total,Pi.zero_apply,Finset.sum_const_zero,zero_add] at hh ⊢
    exact (div_le_div_of_nonneg_right hrev (by norm_num : (0 : ℝ) ≤ 2)).trans_eq hh

end SphericalZones
