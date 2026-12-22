/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.Defs
import GFMGrid.RoAComparison
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Main Assembly: Proofs of the Three Flagship 100% GFM Grid Stability Theorems

Assembles the exact rational Putinar-SOS Lyapunov stability theorems (`Pillar1`, `Pillar2`, `Pillar3`),
global Picard-Lindelöf ODE solution existence (`Existence`), centered-form Critical Clearing Time
certificates (`CCT`), and Lebesgue-volume RoA expansion theorems (`RoAComparison`) into the three
purely physical theorem statements of `Challenge.lean`.
-/

@[expose] public section

namespace GFMGrid

open Set MeasureTheory
open scoped ENNReal

private lemma V1_origin : V1 0 0 = 0 := by
  have hev : evalPoly p1_V_int 0 0 0 0 = 0 := by
    simp [p1_V_int, evalPoly, evalMono, SNat.toReal]
  unfold V1
  simp [Real.sin_zero, Real.cos_zero, hev]

private lemma V2_origin : V2 0 0 = 0 := by
  have hev : evalPoly p2_V_int 0 0 0 0 = 0 := by
    simp [p2_V_int, evalPoly, evalMono, SNat.toReal]
  unfold V2
  simp [Real.sin_zero, Real.cos_zero, hev]

private lemma V3_origin : V3 0 0 0 = 0 := by
  have hev : evalPoly p3_V_int 0 0 0 0 = 0 := by
    simp [p3_V_int, evalPoly, evalMono, SNat.toReal]
  unfold V3
  simp [Real.sin_zero, Real.cos_zero, hev]

private lemma faultSol_exists {M D Pm T : ℝ} (hM : M ≠ 0) (hD : D ≠ 0) :
    FaultSol M D Pm T (faultTheta M D Pm) (faultOmega M D Pm) where
  init_θ := by simp [faultTheta]
  init_ω := by simp [faultOmega]
  deriv_θ t _ := hasDerivAt_faultTheta hM hD t
  deriv_ω t _ := hasDerivAt_faultOmega hM hD t

theorem single_gfm_roa_and_cct_proof :
    ∃ (S : Set (ℝ × ℝ)) (α C : ℝ),
      0 < α ∧ 0 < C ∧
      (0, 0) ∈ S ∧
      (∀ p ∈ S, |p.1| < Real.pi) ∧
      (∀ p ∈ S, ∃ θ ω : ℝ → ℝ, SingleGFMSol θ ω ∧ θ 0 = p.1 ∧ ω 0 = p.2) ∧
      (∀ p ∈ S, ∀ θ ω : ℝ → ℝ, SingleGFMSol θ ω → θ 0 = p.1 → ω 0 = p.2 →
        (∀ t ≥ 0, (θ t, ω t) ∈ S) ∧
        (∀ t ≥ 0, |θ t| < Real.pi) ∧
        (∀ t ≥ 0, θ t ^ 2 + (ω t / 10) ^ 2 ≤ C * Real.exp (-α * t))) ∧
      (3 * volume CEF_RoA_1 < volume (S ∩ {p | |p.2| ≤ 5 * Real.pi})) ∧
      (4 * volume CEF_RoA_1 < volume S) ∧
      (∀ t_cl : ℝ, 0 ≤ t_cl → ∃ θf ωf : ℝ → ℝ, FaultSol (2 / 125) (9 / 50) (4 / 5) t_cl θf ωf) ∧
      (∀ t_cl : ℝ, 0 ≤ t_cl → t_cl ≤ 43 / 100 →
        ∀ θf ωf : ℝ → ℝ, FaultSol (2 / 125) (9 / 50) (4 / 5) t_cl θf ωf →
          (θf t_cl, ωf t_cl) ∈ S) ∧
      (∀ θf ωf : ℝ → ℝ, FaultSol (2 / 125) (9 / 50) (4 / 5) (3 / 8) θf ωf →
        E1_crit < E1_cef (θf (3 / 8)) (ωf (3 / 8))) := by
  refine ⟨SOS_RoA_1, alpha1, 5000 * (96 / 100), ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hk : p1_K_num = 618433520 := rfl
    unfold alpha1 p1_DV; rw [hk]; norm_num
  · refine ⟨by simpa using Real.pi_pos, ?_⟩
    rw [V1_origin]; norm_num
  · intro p hp; exact hp.1
  · intro p _; exact exists_SingleGFMSol p.1 p.2
  · intro p hp θ ω hsol hθ0 hω0
    have hst := p1_roa_exp_stable hsol (by rw [hθ0]; exact hp.1) (by rw [hθ0, hω0]; exact hp.2)
    refine ⟨fun t ht => ⟨hst.2.1 t ht, hst.1 t ht⟩, hst.2.1, fun t ht => ?_⟩
    have hdec := hst.2.2.2 t ht
    have hle : V1 (θ 0) (ω 0) ≤ 96 / 100 := by rw [hθ0, hω0]; exact hp.2
    have hexp : 0 < Real.exp (-alpha1 * t) := Real.exp_pos _
    nlinarith
  · have hEq : SOS_RoA_1 ∩ {p | |p.2| ≤ 5 * Real.pi} = SOS_RoA_1_phys := by
      ext p; simp only [mem_inter_iff, mem_ofPred_eq, SOS_RoA_1, SOS_RoA_1_phys]; tauto
    rw [hEq]; exact p1_roa_phys_gt_3x_cef
  · exact p1_roa_full_gt_4x_cef
  · intro t_cl _; exact ⟨_, _, faultSol_exists (by norm_num) (by norm_num)⟩
  · intro t_cl ht0 ht1 θf ωf hf
    have hu := faultSol_unique (by norm_num) (by norm_num) ht0 hf t_cl ⟨ht0, le_refl _⟩
    have hc := p1_cct_430ms ht0 ht1
    rw [hu.1, hu.2]
    exact ⟨hc.1, hc.2.1⟩
  · intro θf ωf hf
    have hu := faultSol_unique (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 3 / 8) hf (3 / 8)
      ⟨by norm_num, le_refl _⟩
    rw [hu.1, hu.2]
    exact p1_cef_fails_375ms

theorem hybrid_sat_gfm_roa_and_cct_proof :
    ∃ (S : Set (ℝ × ℝ)) (α C : ℝ),
      0 < α ∧ 0 < C ∧
      (0, 0) ∈ S ∧
      (∀ p ∈ S, |p.1| < Real.pi) ∧
      (∀ p ∈ S, ∃ θ ω : ℝ → ℝ, SatGFMSol θ ω ∧ θ 0 = p.1 ∧ ω 0 = p.2) ∧
      (∀ p ∈ S, ∀ θ ω : ℝ → ℝ, SatGFMSol θ ω → θ 0 = p.1 → ω 0 = p.2 →
        (∀ t ≥ 0, (θ t, ω t) ∈ S) ∧
        (∀ t ≥ 0, |θ t| < Real.pi) ∧
        (∀ t ≥ 0, θ t ^ 2 + (ω t / 10) ^ 2 ≤ C * Real.exp (-α * t))) ∧
      (5 * volume CEF_RoA_2 < volume (S ∩ {p | |p.2| ≤ 5 * Real.pi})) ∧
      (∀ t_cl : ℝ, 0 ≤ t_cl → ∃ θf ωf : ℝ → ℝ, FaultSol (2 / 125) (9 / 50) (448 / 625) t_cl θf ωf) ∧
      (∀ t_cl : ℝ, 0 ≤ t_cl → t_cl ≤ 41 / 125 →
        ∀ θf ωf : ℝ → ℝ, FaultSol (2 / 125) (9 / 50) (448 / 625) t_cl θf ωf →
          (θf t_cl, ωf t_cl) ∈ S) ∧
      (∀ θf ωf : ℝ → ℝ, FaultSol (2 / 125) (9 / 50) (448 / 625) (47 / 200) θf ωf →
        delta_sat < delta0_p2 + θf (47 / 200) ∧
        E2_sat_crit < E2_sat_cef (θf (47 / 200)) (ωf (47 / 200))) := by
  let S2 : Set (ℝ × ℝ) := {p | |p.1| < Real.pi ∧ V2 p.1 p.2 ≤ 19 / 20}
  refine ⟨S2, alpha2, 20000 * (19 / 20), ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hk : p2_K_num = 1922647853 := rfl
    unfold alpha2 p2_DV; rw [hk]; norm_num
  · refine ⟨by simpa using Real.pi_pos, ?_⟩
    rw [V2_origin]; norm_num
  · intro p hp; exact hp.1
  · intro p _; exact exists_SatGFMSol p.1 p.2
  · intro p hp θ ω hsol hθ0 hω0
    have hst := p2_hybrid_sat_roa_exp_stable hsol (by rw [hθ0]; exact hp.1) (by rw [hθ0, hω0]; exact hp.2)
    refine ⟨fun t ht => ⟨hst.2.1 t ht, hst.1 t ht⟩, hst.2.1, fun t ht => ?_⟩
    have hdec := hst.2.2.2 t ht
    have hle : V2 (θ 0) (ω 0) ≤ 19 / 20 := by rw [hθ0, hω0]; exact hp.2
    have hexp : 0 < Real.exp (-alpha2 * t) := Real.exp_pos _
    nlinarith
  · have hEq : S2 ∩ {p | |p.2| ≤ 5 * Real.pi} = SOS_RoA_2_phys := by
      ext p; simp only [mem_inter_iff, mem_ofPred_eq, S2, SOS_RoA_2_phys]; tauto
    rw [hEq]; exact p2_sat_roa_phys_gt_5x_cef
  · intro t_cl _; exact ⟨_, _, faultSol_exists (by norm_num) (by norm_num)⟩
  · intro t_cl ht0 ht1 θf ωf hf
    have hu := faultSol_unique (by norm_num) (by norm_num) ht0 hf t_cl ⟨ht0, le_refl _⟩
    have hc := p2_sat_cct_328ms ht0 ht1
    rw [hu.1, hu.2]
    exact ⟨hc.1, hc.2.1⟩
  · intro θf ωf hf
    have hu := faultSol_unique (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 47 / 200) hf (47 / 200)
      ⟨by norm_num, le_refl _⟩
    rw [hu.1, hu.2]
    exact p2_sat_cef_fails_235ms

theorem twobus_3d_gfm_roa_expansion_proof :
    ∃ (S : Set (ℝ × ℝ × ℝ)) (α C : ℝ),
      0 < α ∧ 0 < C ∧
      (0, 0, 0) ∈ S ∧
      (∀ p ∈ S, |p.1| < Real.pi) ∧
      (∀ p ∈ S, ∃ θ ω1 ω2 : ℝ → ℝ, TwoBusGFMSol θ ω1 ω2 ∧ θ 0 = p.1 ∧ ω1 0 = p.2.1 ∧ ω2 0 = p.2.2) ∧
      (∀ p ∈ S, ∀ θ ω1 ω2 : ℝ → ℝ, TwoBusGFMSol θ ω1 ω2 → θ 0 = p.1 → ω1 0 = p.2.1 → ω2 0 = p.2.2 →
        (∀ t ≥ 0, (θ t, ω1 t, ω2 t) ∈ S) ∧
        (∀ t ≥ 0, |θ t| < Real.pi) ∧
        (∀ t ≥ 0, θ t ^ 2 + (ω1 t / 10) ^ 2 + (ω2 t / 10) ^ 2 ≤ C * Real.exp (-α * t))) ∧
      (4 * volume NEF_RoA_3 < volume S) := by
  refine ⟨SOS_RoA_3, alpha3, 2500 * (97 / 100), ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have hk : p3_K_num = 8731937 := rfl
    unfold alpha3 p3_DV; rw [hk]; norm_num
  · refine ⟨by simpa using Real.pi_pos, ?_⟩
    rw [V3_origin]; norm_num
  · intro p hp; exact hp.1
  · intro p _; exact exists_TwoBusGFMSol p.1 p.2.1 p.2.2
  · intro p hp θ ω1 ω2 hsol hθ0 hω10 hω20
    have hst := p3_twobus_3d_roa_exp_stable hsol (by rw [hθ0]; exact hp.1) (by rw [hθ0, hω10, hω20]; exact hp.2)
    refine ⟨fun t ht => ⟨hst.2.1 t ht, hst.1 t ht⟩, hst.2.1, fun t ht => ?_⟩
    have hdec := hst.2.2.2 t ht
    have hle : V3 (θ 0) (ω1 0) (ω2 0) ≤ 97 / 100 := by rw [hθ0, hω10, hω20]; exact hp.2
    have hexp : 0 < Real.exp (-alpha3 * t) := Real.exp_pos _
    nlinarith
  · exact p3_twobus_3d_roa_gt_4x_nef

end GFMGrid
