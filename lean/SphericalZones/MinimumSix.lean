/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.EqualMidpoint
public import SphericalZones.Companions
import Mathlib.Tactic.Linarith

/-! # Symmetric width changes at an arbitrary violating minimum -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

open Four
structure MinimumSix (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  pos : ∀ i, 0 < b i
  small : total v b < L
  count : liveCount v b = 6
  least : ∀ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) → (∀ i, c i ≤ L) → total v b ≤ total v c

namespace MinimumSix
variable {v : Fin 4 → Vec d} {b a c w : Fin 4 → ℝ} {s : Signs 4} {r : ℝ}
variable (M : MinimumSix v b)

include M

theorem ltL (i : Fin 4) : b i < L :=
  (width_le_total v (fun j => (M.pos j).le) i).trans_lt M.small

theorem sep (hd : 2 ≤ d) (s : Signs 4) (i j : Fin 4) (hij : i ≠ j) :
    b i + b j < angle (oriented v s i) (oriented v s j) := by
  by_contra! hle
  obtain ⟨m,u,β,hn,hm,hu,hβ,-,-,ht⟩ :=
    merge_pair M.unit M.pos ((width_sum_le_total v b).trans_lt M.small) hij hle
  exact M.small.not_ge ((three_closed hd hn (by omega) hu (fun i => (hβ i).le)).trans ht)

theorem support (hd : 2 ≤ d) (hr : 0 ≤ r) (h : Contact v b s x r w) :
    3 ≤ (Finset.univ.filter fun i => w i ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun i => w i ≠ 0
  have hc : S.card + Sᶜ.card = 4 := by simp
  by_contra! hsmall
  have hc' : 1 < Sᶜ.card := by change S.card < 3 at hsmall; omega
  obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp hc'
  exact M.small.not_ge (two_supported hd M.unit (fun i => (M.pos i).le) hr h hij
    (by simpa [S] using hi) (by simpa [S] using hj))

theorem midpoint_equality
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) L) (hc : ∀ i, c i ∈ Ioo (0 : ℝ) L)
    (hmid : ∀ i, a i + c i = 2 * b i)
    (hla : ∀ e, 0 < radius v a e ↔ 0 < radius v b e)
    (hlc : ∀ e, 0 < radius v c e ↔ 0 < radius v b e) :
    total v a = total v b ∧ total v c = total v b ∧
    ∀ s, radius v a s + radius v c s = 2 * radius v b s := by
  have he : (fun i => (a i + c i) / 2) = b := by ext i; linarith [hmid i]
  have hrad (e : Signs 4) : radius v a e + radius v c e ≤ 2 * radius v b e := by
    by_cases hp : 0 < radius v b e
    · have h' := radius_midpoint (by decide) M.unit (fun i => (ha i).1)
        (fun i => (hc i).1) ((hla e).mpr hp) ((hlc e).mpr hp)
      rw [he] at h'
      linarith
    · linarith [le_of_not_gt (mt (hla e).mp hp), le_of_not_gt (mt (hlc e).mp hp),
        radius_nonneg v b e]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hrad e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hw := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hmid i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hw
  have h₀ := M.least a (fun i => (ha i).1.le) (fun i => (ha i).2.le)
  have h₁ := M.least c (fun i => (hc i).1.le) (fun i => (hc i).2.le)
  have ht : total v a + total v c ≤ 2 * total v b := by unfold total; linarith
  refine ⟨by linarith,by linarith,fun s => ?_⟩
  by_contra hne
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun e _ => hrad e)
    ⟨s,Finset.mem_univ _,lt_of_le_of_ne (hrad s) hne⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold total at h₀ h₁
  linarith

/-- For each live sign the same change occurs on at least three widths. -/
theorem live_change (hd : 2 ≤ d)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) L) (hc : ∀ i, c i ∈ Ioo (0 : ℝ) L)
    (hmid : ∀ i, a i + c i = 2 * b i)
    (hsm : total v a < L) (hra : 0 < radius v a s) (hrc : 0 < radius v c s)
    (he : radius v a s + radius v c s = 2 * radius v b s) :
    ∃ S : Finset (Fin 4), 3 ≤ S.card ∧
      ∀ i ∈ S, a i - b i = radius v b s - radius v a s := by
  classical
  obtain ⟨x,hx⟩ := best_of_live (by decide) M.unit hra
  obtain ⟨y,hy⟩ := best_of_live (by decide) M.unit hrc
  let z := normalize (x+y)
  have hfit : Fits v b s z (radius v b s) := by
    have h := fits_midpoint (by decide) M.unit (fun i => (ha i).1) (fun i => (hc i).1)
      hra.le hrc.le hx.fit hy.fit
    rwa [show (fun i => (a i + c i)/2) = b by ext i; linarith [hmid i],
      show (radius v a s + radius v c s)/2 = radius v b s by linarith] at h
  have hbest : Best v b s z (radius v b s) := ⟨hfit,fun hf => le_radius_of_fits (by decide) hf⟩
  obtain ⟨w,hw⟩ := contact_exists (by decide) M.unit M.pos (radius_nonneg _ _ _) hbest
  let S := Finset.univ.filter fun i => w i ≠ 0
  have hS : 3 ≤ S.card := M.support hd (radius_nonneg _ _ _) hw
  have low (i : Fin 4) : angle x (oriented v s i) < L := by linarith [hx.fit.2 i,(ha i).1]
  have high (i : Fin 4) : angle y (oriented v s i) < L := by linarith [hy.fit.2 i,(hc i).1]
  have tight (i) (hi : i ∈ S) : angle x (oriented v s i) + a i + radius v a s = L ∧
      angle y (oriented v s i) + c i + radius v c s = L ∧
      angle z (oriented v s i) = (angle x (oriented v s i) + angle y (oriented v s i))/2 := by
    have h₀ := hw.tight M.unit (fun j => (M.pos j).le) (radius_nonneg _ _ _)
      (Finset.mem_filter.mp hi).2
    have h₁ := hfit.2 i
    have h₂ : b i + radius v b s ≤ L := by linarith [angle_nonneg z (oriented v s i)]
    have h₃ : ¬angle z (oriented v s i) + (b i + radius v b s) < L := by
      rw [← angle_side_iff hfit.1 (oriented_unit M.unit s i)
        (add_nonneg (M.pos i).le (radius_nonneg _ _ _)) h₂,h₀]
      exact lt_irrefl _
    have hm := (angle_midpoint_le hx.fit.1 hy.fit.1 (oriented_unit M.unit s i) (low i) (high i)).2
    change angle z _ ≤ _ at hm
    constructor
    · linarith [hx.fit.2 i,hy.fit.2 i,hmid i]
    constructor <;> linarith [hx.fit.2 i,hy.fit.2 i,hmid i]
  have hπ : angle x y < π := by
    have ht := angle_le_angle_add_angle x (oriented v s 0) y
    rw [angle_comm (oriented v s 0) y] at ht
    have hl := low 0
    have hh := high 0
    unfold L at hl hh
    linarith
  have hxy : x = y := midpoint_same_center (β := a) hd hx.fit.1 hy.fit.1 (oriented_unit M.unit s)
    (fun i => (ha i).1) hπ (fun i j hij => by
      by_contra! hle
      obtain ⟨m,u,β,hn,hm,hu,hβ,-,-,ht⟩ :=
        merge_pair M.unit (fun i => (ha i).1) ((width_sum_le_total v a).trans_lt hsm) hij hle
      exact hsm.not_ge ((three_closed hd hn (by omega) hu (fun i => (hβ i).le)).trans ht))
    hS (fun i hi => midpoint_extreme hx.fit.1 hy.fit.1 (oriented_unit M.unit s i) (low i) (high i)
      (tight i hi).2.2)
    (fun i hi j hj => by linarith [(tight i hi).1,(tight j hj).1])
    (fun i => (ha i).2)
  refine ⟨S,hS,fun i hi => ?_⟩
  have h₁ := (tight i hi).1
  have h₂ := (tight i hi).2.1
  rw [hxy] at h₁
  linarith [hmid i]

end MinimumSix
end SphericalZones
