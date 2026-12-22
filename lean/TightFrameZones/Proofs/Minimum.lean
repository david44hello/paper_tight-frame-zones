/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Chambers
public import SphericalZones.Four.Auxiliary
import Mathlib.Tactic.Linarith

/-! # Section 2.2: the minimum over the common width

`Φ(α) = nα + ∑_s [H(s) - α]_+` is at least the sum of any `n` values of `H` over distinct sign
pairs; choosing `n` largest values among the patterns positive at one pole and `α` the smallest of
them makes every other term vanish, so the minimum is attained. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

theorem chamberRadius_nonneg (u : Fin n → Vec D) (e : Signs n) : 0 ≤ chamberRadius u e :=
  radius_nonneg _ _ _

theorem chamberRadius_le (hn : 1 ≤ n) (u : Fin n → Vec D) (e : Signs n) :
    chamberRadius u e ≤ L := by
  have h := radius_add_le (u := u) (β := fun _ => (0 : ℝ)) (e := e)
    (fun _ => show (0 : ℝ) ≤ L by unfold L; positivity) ⟨0, by omega⟩
  simpa [chamberRadius] using h

/-- At common width `α ≥ 0`, `total` bounds the sum of `H` over at most `n` sign pairs. -/
theorem sum_chamber_le_total (hn : 1 ≤ n) (u : Fin n → Vec D) {α : ℝ} (hα : 0 ≤ α)
    (T : Finset (Signs n)) (hT : T.card ≤ n) (hpair : PairFree T) :
    ∑ e ∈ T, chamberRadius u e ≤ total u (common n α) := by
  refine le_trans ?_ (sum_width_add_radius_le u hα T hpair hT)
  apply Finset.sum_le_sum
  intro e _
  change chamberRadius u e ≤ α + radius u (common n α) e
  rw [common_width_radius_proved hn u α hα e]
  unfold pos
  linarith [le_max_left (chamberRadius u e - α) 0]

theorem chambers_minimum_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) :
    (∀ α : ℝ, 0 ≤ α → α ≤ L → PhiAtLeast u (common n α) (topChamberSum u)) ∧
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ L ∧ PhiEq u (common n α) (topChamberSum u) := by
  classical
  obtain ⟨i₀, -⟩ : ∃ i : Fin n, True := ⟨⟨0, by omega⟩, trivial⟩
  have hPpair : PairFree (Four.positiveSigns i₀) := by
    intro e he hre
    simp only [Four.mem_positiveSigns, reverseSigns] at he hre
    rw [he] at hre
    simp at hre
  have hPcard : n ≤ (Four.positiveSigns i₀).card := by
    let g : Fin n → Signs n := fun i j => decide (j = i₀ ∨ j = i)
    have hg : Function.Injective g := by
      intro i i' h
      by_contra hne
      by_cases hi' : i' = i₀
      · subst hi'
        have := congrFun h i
        simp [g, hne] at this
      · have := congrFun h i'
        simp [g, hi', Ne.symm hne] at this
    have hsub : Finset.univ.image g ⊆ Four.positiveSigns i₀ := by
      intro f hf
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
      simp [g]
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at h
  have hsubpair : ∀ T ⊆ Four.positiveSigns i₀, PairFree T :=
    fun T hTP e he hre => hPpair e (hTP he) (hTP hre)
  have hne : {S : ℝ | ∃ T : Finset (Signs n), T.card = n ∧ PairFree T ∧
      S = ∑ e ∈ T, chamberRadius u e}.Nonempty := by
    obtain ⟨T, hTP, hTc⟩ := Finset.exists_subset_card_eq hPcard
    exact ⟨_, T, hTc, hsubpair T hTP, rfl⟩
  have hbdd : BddAbove {S : ℝ | ∃ T : Finset (Signs n), T.card = n ∧ PairFree T ∧
      S = ∑ e ∈ T, chamberRadius u e} := by
    refine ⟨n * L, ?_⟩
    rintro S ⟨T, hTc, -, rfl⟩
    calc ∑ e ∈ T, chamberRadius u e ≤ ∑ _e ∈ T, L :=
          Finset.sum_le_sum fun e _ => chamberRadius_le hn u e
      _ = n * L := by rw [Finset.sum_const, hTc, nsmul_eq_mul]
  have hle : ∀ α, 0 ≤ α → topChamberSum u ≤ total u (common n α) := by
    intro α hα
    unfold topChamberSum
    apply csSup_le hne
    rintro S ⟨T, hTc, hTp, rfl⟩
    exact sum_chamber_le_total hn u hα T hTc.le hTp
  -- `n` largest values among the patterns positive at `i₀`
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image ((Four.positiveSigns i₀).powersetCard n)
    (fun T => ∑ e ∈ T, chamberRadius u e) (Finset.powersetCard_nonempty.mpr hPcard)
  obtain ⟨hTP, hTc⟩ := Finset.mem_powersetCard.mp hTmem
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀T, hmin⟩ := Finset.exists_min_image T (chamberRadius u) hTne
  have hα0 : 0 ≤ chamberRadius u e₀ := chamberRadius_nonneg u e₀
  have hαL : chamberRadius u e₀ ≤ L := chamberRadius_le hn u e₀
  have hout : ∀ e ∈ Four.positiveSigns i₀, e ∉ T → chamberRadius u e ≤ chamberRadius u e₀ := by
    intro e heP heT
    by_contra hgt
    push Not at hgt
    have hnot : e ∉ T.erase e₀ := fun h => heT (Finset.mem_of_mem_erase h)
    have hT'mem : insert e (T.erase e₀) ∈ (Four.positiveSigns i₀).powersetCard n := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.insert_subset heP ((Finset.erase_subset _ _).trans hTP), ?_⟩
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem he₀T, hTc]
      omega
    have hsum : ∑ x ∈ insert e (T.erase e₀), chamberRadius u x =
        chamberRadius u e + (∑ x ∈ T, chamberRadius u x - chamberRadius u e₀) := by
      rw [Finset.sum_insert hnot, ← Finset.add_sum_erase T _ he₀T]
      ring
    have := hTmax _ hT'mem
    linarith
  have htot : total u (common n (chamberRadius u e₀)) ≤ ∑ e ∈ T, chamberRadius u e := by
    unfold total
    rw [Four.positive_sum u (common n (chamberRadius u e₀)) i₀]
    have hw : ∑ i, common n (chamberRadius u e₀) i = n * chamberRadius u e₀ := by
      simp [common]
    rw [hw, ← Finset.sum_sdiff hTP]
    have h1 : ∑ e ∈ Four.positiveSigns i₀ \ T, radius u (common n (chamberRadius u e₀)) e = 0 :=
      Finset.sum_eq_zero fun e he => by
        obtain ⟨heP, heT⟩ := Finset.mem_sdiff.mp he
        rw [common_width_radius_proved hn u _ hα0 e]
        unfold pos
        exact max_eq_right (by linarith [hout e heP heT])
    have h2 : ∑ e ∈ T, radius u (common n (chamberRadius u e₀)) e =
        ∑ e ∈ T, (chamberRadius u e - chamberRadius u e₀) :=
      Finset.sum_congr rfl fun e he => by
        rw [common_width_radius_proved hn u _ hα0 e]
        unfold pos
        exact max_eq_left (by linarith [hmin e he])
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_const, hTc, nsmul_eq_mul]
    linarith
  refine ⟨fun α hα hαL' => phiAtLeast_of_le_total (β := common n α) hD hn hu (fun _ => hα)
    (fun _ => hαL') (hle α hα), chamberRadius u e₀, hα0, hαL, ?_⟩
  apply phiEq_of_total_eq (β := common n (chamberRadius u e₀)) hD hn hu (fun _ => hα0)
    (fun _ => hαL)
  apply le_antisymm _ (hle _ hα0)
  refine htot.trans ?_
  unfold topChamberSum
  exact le_csSup hbdd ⟨T, hTc, hsubpair T hTP, rfl⟩

end TightFrameZones
