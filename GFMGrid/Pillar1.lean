/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.Defs
public import GFMGrid.Dynamics
public import GFMGrid.Pillar1Cert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Pillar 1: Exact Transcendental Single-GFM VSM Stability Certificate

Certifies forward invariance, zero pole-slipping (`|θ(t)| < π`), and explicit exponential
convergence `(θ(t), ω(t)) → (0, 0)` directly for the true transcendental `Real.sin`/`Real.cos`
Virtual Synchronous Machine swing ODE:
  `θ' = ω`, `M ω' = P_m - D ω - P_max sin(δ₀ + θ)`
with `M = 2/125`, `D = 9/50`, `P_max = 4/3`, `P_m = 4/5`, `δ₀ = arcsin(3/5)`.
-/

@[expose] public section

namespace GFMGrid

lemma sin_delta0_p1 : Real.sin delta0_p1 = 3 / 5 := by
  unfold delta0_p1
  exact Real.sin_arcsin (by norm_num) (by norm_num)

lemma cos_delta0_p1 : Real.cos delta0_p1 = 4 / 5 := by
  unfold delta0_p1
  rw [Real.cos_arcsin]
  have h : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Degree-4 exact-circle Putinar SOS Lyapunov function `V₁(θ, ω)` on `S¹ × ℝ`. -/
noncomputable def V1 (θ ω : ℝ) : ℝ :=
  evalPoly p1_V_int (Real.sin θ) (1 - Real.cos θ) (ω / 10) 0 / (p1_DV : ℝ)

/-- Positive rational upper-bound constant `K₁` such that `V₁ ≤ K₁ (2v + W²)` on `{V₁ ≤ 96/100}`. -/
def p1_BW : Nat := 45
def p1_K_num : Nat := polyUpperBoundRho p1_V_int p1_BW

/-- Certified explicit exponential Lyapunov decay rate `α₁ > 0`. -/
noncomputable def alpha1 : ℝ := (1 / 5000 : ℝ) / ((p1_K_num : ℝ) / (p1_DV : ℝ))

lemma p1_K_num_pos : 0 < p1_K_num := by
  unfold p1_K_num p1_BW
  decide

lemma alpha1_pos : 0 < alpha1 := by
  unfold alpha1
  have hK : (0 : ℝ) < (p1_K_num : ℝ) := Nat.cast_pos.mpr p1_K_num_pos
  have hD : (0 : ℝ) < (p1_DV : ℝ) := by norm_num [p1_DV]
  positivity

private lemma circle_id (θ : ℝ) : Real.sin θ ^ 2 + (1 - Real.cos θ) ^ 2 = 2 * (1 - Real.cos θ) := by
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Coercivity lower bound: `V₁(θ, ω) ≥ (1/2000) (2(1 - cos θ) + (ω/10)²)` globally. -/
theorem p1_V1_lower (θ ω : ℝ) :
    (1 / 2000 : ℝ) * (2 * (1 - Real.cos θ) + (ω / 10) ^ 2) ≤ V1 θ ω := by
  set u := Real.sin θ
  set v := 1 - Real.cos θ
  set W := ω / 10
  have hc : u ^ 2 + v ^ 2 = 2 * v := circle_id θ
  have hgram : 0 ≤ evalPoly (gramToPoly p1_QV_W p1_zv) u v W 0 :=
    evalPoly_gramToPoly_nonneg (by norm_num [p1_QV_S2]) p1_QV_W p1_QV_R p1_zv
      rfl p1_QV_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p1_QV_rows i.val (Nat.zero_le _) i.isLt)
      u v W 0 hc
  have hid := evalPoly_eq_of_check p1_id_QV u v W 0 hc
  rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
      evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc] at hid
  have hrho : evalPoly p1_rho_poly u v W 0 = 2 * v + W ^ 2 := by
    simp [p1_rho_poly, evalPoly, evalMono, SNat.toReal]
  rw [hrho] at hid
  simp only [SNat.toReal, Nat.cast_ofNat] at hid
  unfold V1
  change (1 / 2000 : ℝ) * (2 * v + W ^ 2) ≤ evalPoly p1_V_int u v W 0 / (p1_DV : ℝ)
  have hDV : (p1_DV : ℝ) = 10000 := by norm_num [p1_DV]
  rw [hDV]
  nlinarith

/-- No-pole-slipping wall: at `|θ| = π`, `V₁(θ, ω) > 96/100` for every `ω ∈ ℝ`. -/
theorem p1_V1_wall {θ : ℝ} (hθ : |θ| = Real.pi) (ω : ℝ) :
    (96 / 100 : ℝ) < V1 θ ω := by
  have hu : Real.sin θ = 0 := by
    rcases abs_eq (le_of_lt Real.pi_pos) |>.mp hθ with h | h
    · rw [h, Real.sin_pi]
    · have : θ = -Real.pi := by linarith
      rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
  have hv : 1 - Real.cos θ = 2 := by
    rcases abs_eq (le_of_lt Real.pi_pos) |>.mp hθ with h | h
    · rw [h, Real.cos_pi]; norm_num
    · have : θ = -Real.pi := by linarith
      rw [this, Real.cos_neg, Real.cos_pi]; norm_num
  set W := ω / 10
  have hdiff_eq : evalPoly p1_V_int 0 2 W 0 - 9600 = evalPoly p1_Vpi_diff_int 0 0 W 0 := by
    simp [p1_V_int, p1_Vpi_diff_int, evalPoly, evalMono, SNat.toReal]
    ring
  -- Direct univariate completing-the-square positivity bound at u = 0, v = 2
  have hstrict : 0 < evalPoly p1_Vpi_diff_int 0 0 W 0 := by
    have hval : evalPoly p1_Vpi_diff_int 0 0 W 0 =
        4492 + 908 * W + 2416 * W ^ 2 - 190 * W ^ 3 + 121 * W ^ 4 := by
      simp [p1_Vpi_diff_int, evalPoly, evalMono, SNat.toReal]; ring
    rw [hval]
    nlinarith [sq_nonneg (11 * W ^ 2 - (95 / 11 : ℝ) * W), sq_nonneg (48 * W + 10)]
  unfold V1
  rw [hu, hv]
  have hDV : (p1_DV : ℝ) = 10000 := by norm_num [p1_DV]
  rw [hDV]
  linarith

/-- Exact Lie derivative and Putinar SOS dissipation along any `SingleGFMSol` trajectory. -/
theorem p1_V1_deriv_and_decay {θ ω : ℝ → ℝ} (hsol : SingleGFMSol θ ω) (t : ℝ) (ht : 0 ≤ t) :
    let u := Real.sin (θ t)
    let v := 1 - Real.cos (θ t)
    let W := ω t / 10
    let Vdot := evalPoly p1_Vdot_int12 u v W 0 / (12 * (p1_DV : ℝ))
    HasDerivAt (fun s => V1 (θ s) (ω s)) Vdot t ∧
    (V1 (θ t) (ω t) ≤ 96 / 100 → Vdot ≤ -alpha1 * V1 (θ t) (ω t)) := by
  set u := Real.sin (θ t)
  set v := 1 - Real.cos (θ t)
  set W := ω t / 10
  have hc : u ^ 2 + v ^ 2 = 2 * v := circle_id (θ t)
  have hθ := hsol.deriv_θ t ht
  have hω := hsol.deriv_ω t ht
  have hu : HasDerivAt (fun s => Real.sin (θ s)) ((1 - v) * (10 * W)) t := by
    have h1 := hθ.sin
    convert h1 using 1
    simp only [v, W]; ring
  have hv : HasDerivAt (fun s => 1 - Real.cos (θ s)) (u * (10 * W)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub hθ.cos
    convert h1 using 1
    simp only [u, W]; ring
  have hW : HasDerivAt (fun s => ω s / 10) (-(45 / 4) * W + 5 * v - (20 / 3) * u) t := by
    have h1 := hω.div_const 10
    convert h1 using 1
    have hsin : Real.sin (delta0_p1 + θ t) = (3 / 5) * (1 - v) + (4 / 5) * u := by
      rw [Real.sin_add, sin_delta0_p1, cos_delta0_p1]
      simp only [u, v]; ring
    rw [hsin]
    simp only [W]; ring
  have h0 : HasDerivAt (fun _ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have hV_deriv_raw := (hasDerivAt_evalPoly p1_V_int hu hv hW h0).div_const (p1_DV : ℝ)
  have hdu12 : evalPoly p1_du12 u v W 0 = 12 * ((1 - v) * (10 * W)) := by
    simp [p1_du12, evalPoly, evalMono, SNat.toReal]; ring
  have hdv12 : evalPoly p1_dv12 u v W 0 = 12 * (u * (10 * W)) := by
    simp [p1_dv12, evalPoly, evalMono, SNat.toReal]; ring
  have hdW12 : evalPoly p1_dW12 u v W 0 = 12 * (-(45 / 4) * W + 5 * v - (20 / 3) * u) := by
    simp [p1_dW12, evalPoly, evalMono, SNat.toReal]; ring
  have hVdot_eq :
      evalPoly p1_Vdot_int12 u v W 0 / (12 * (p1_DV : ℝ)) =
      (evalPoly (polyPartialU p1_V_int) u v W 0 * ((1 - v) * (10 * W)) +
       evalPoly (polyPartialV p1_V_int) u v W 0 * (u * (10 * W)) +
       evalPoly (polyPartialW1 p1_V_int) u v W 0 * (-(45 / 4) * W + 5 * v - (20 / 3) * u) +
       evalPoly (polyPartialW2 p1_V_int) u v W 0 * 0) / (p1_DV : ℝ) := by
    unfold p1_Vdot_int12
    rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
        evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc,
        evalPoly_polyMul _ _ _ _ _ _ hc, hdu12, hdv12, hdW12]
    have hDV : (p1_DV : ℝ) ≠ 0 := by norm_num [p1_DV]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have hV_deriv : HasDerivAt (fun s => V1 (θ s) (ω s)) _ t := hV_deriv_raw
    rwa [← hVdot_eq] at hV_deriv
  intro hle
  -- Positivity of Qs and Q0 from CholeskyNat
  have hQs : 0 ≤ evalPoly (gramToPoly p1_Qs_W p1_zs) u v W 0 :=
    evalPoly_gramToPoly_nonneg (by norm_num [p1_Qs_S2]) p1_Qs_W p1_Qs_R p1_zs
      rfl p1_Qs_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p1_Qs_rows i.val (Nat.zero_le _) i.isLt)
      u v W 0 hc
  have hQ0 : 0 ≤ evalPoly (gramToPoly p1_Q0_W p1_zq) u v W 0 :=
    evalPoly_gramToPoly_nonneg (by norm_num [p1_Q0_S2]) p1_Q0_W p1_Q0_R p1_zq
      rfl p1_Q0_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p1_Q0_rows i.val (Nat.zero_le _) i.isLt)
      u v W 0 hc
  have hv0 : 0 ≤ v := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hs_nonneg : 0 ≤ evalPoly p1_s_int u v W 0 := by
    unfold p1_s_int
    rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc]
    simp only [evalPoly, evalMono, SNat.toReal, p1_csv_scaled, pow_zero, pow_one, mul_one, one_mul, add_zero]
    positivity
  have hcV_nonneg : 0 ≤ evalPoly p1_cV_int u v W 0 := by
    unfold p1_cV_int
    rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc]
    simp only [evalPoly, evalMono, SNat.toReal, pow_zero, mul_one, add_zero, Nat.cast_ofNat, Nat.cast_one]
    unfold V1 at hle
    change evalPoly p1_V_int u v W 0 / (p1_DV : ℝ) ≤ 96 / 100 at hle
    have hDV : (p1_DV : ℝ) = 10000 := by norm_num [p1_DV]
    rw [hDV] at hle
    linarith
  -- Apply Putinar SOS identity p1_id_Q0
  have hid := evalPoly_eq_of_check p1_id_Q0 u v W 0 hc
  rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
      evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
      evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
      evalPoly_polyMul _ _ _ _ _ _ hc] at hid
  have hrho : evalPoly p1_rho_poly u v W 0 = 2 * v + W ^ 2 := by
    simp [p1_rho_poly, evalPoly, evalMono, SNat.toReal]
  rw [hrho] at hid
  simp only [SNat.toReal, Nat.cast_ofNat] at hid
  have hprod : 0 ≤ evalPoly p1_s_int u v W 0 * evalPoly p1_cV_int u v W 0 :=
    mul_nonneg hs_nonneg hcV_nonneg
  have hVdot_le_rho :
      evalPoly p1_Vdot_int12 u v W 0 / (12 * (p1_DV : ℝ)) ≤ -(1 / 5000 : ℝ) * (2 * v + W ^ 2) := by
    have hDV : (p1_DV : ℝ) = 10000 := by norm_num [p1_DV]
    rw [hDV]
    nlinarith
  -- Convert -(1/5000) * (2v + W^2) into -alpha1 * V1 using evalPoly_le_upperBoundRho!
  have hV_low := p1_V1_lower (θ t) (ω t)
  have hW_sq : W ^ 2 ≤ 1920 := by
    change (1 / 2000 : ℝ) * (2 * v + W ^ 2) ≤ V1 (θ t) (ω t) at hV_low
    nlinarith
  have hW_abs : |W| ≤ (p1_BW : ℝ) := by
    rw [abs_le]
    have hBW : (p1_BW : ℝ) = 45 := by norm_num [p1_BW]
    rw [hBW]
    constructor <;> nlinarith
  have h0_abs : |(0 : ℝ)| ≤ (p1_BW : ℝ) := by simp
  have hV_upper := evalPoly_le_upperBoundRho p1_V_int p1_BW hc hW_abs h0_abs p1_V_orderGe2
  simp only [sq, mul_zero, add_zero] at hV_upper
  have hV_le_K : V1 (θ t) (ω t) ≤ ((p1_K_num : ℝ) / (p1_DV : ℝ)) * (2 * v + W ^ 2) := by
    unfold V1 p1_K_num
    change evalPoly p1_V_int u v W 0 / (p1_DV : ℝ) ≤ _
    have hDV : (0 : ℝ) < (p1_DV : ℝ) := by norm_num [p1_DV]
    rw [div_le_iff₀ hDV]
    have : ((polyUpperBoundRho p1_V_int p1_BW : ℝ) / (p1_DV : ℝ)) * (2 * v + W ^ 2) * (p1_DV : ℝ) =
        (polyUpperBoundRho p1_V_int p1_BW : ℝ) * (2 * v + W ^ 2) := by field_simp
    rw [this]
    simpa [sq] using hV_upper
  have hK_pos : (0 : ℝ) < (p1_K_num : ℝ) / (p1_DV : ℝ) := by
    have hK : (0 : ℝ) < (p1_K_num : ℝ) := Nat.cast_pos.mpr p1_K_num_pos
    have hD : (0 : ℝ) < (p1_DV : ℝ) := by norm_num [p1_DV]
    positivity
  unfold alpha1
  have hmul : ((1 / 5000 : ℝ) / ((p1_K_num : ℝ) / (p1_DV : ℝ))) * V1 (θ t) (ω t) ≤
      (1 / 5000 : ℝ) * (2 * v + W ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hV_le_K (by positivity : (0 : ℝ) ≤ (1 / 5000 : ℝ) / ((p1_K_num : ℝ) / (p1_DV : ℝ)))
    have h2 : (1 / 5000 : ℝ) / ((p1_K_num : ℝ) / (p1_DV : ℝ)) * (((p1_K_num : ℝ) / (p1_DV : ℝ)) * (2 * v + W ^ 2)) =
        (1 / 5000 : ℝ) * (2 * v + W ^ 2) := by
      have hK0 : (p1_K_num : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr p1_K_num_pos)
      have hD0 : (p1_DV : ℝ) ≠ 0 := by norm_num [p1_DV]
      field_simp
    linarith
  linarith

/-- Main Pillar 1 Theorem: Forward invariance, zero pole-slipping, and explicit exponential
convergence to equilibrium `(0, 0)` for the exact transcendental Single-GFM VSM ODE. -/
theorem p1_roa_exp_stable {θ ω : ℝ → ℝ} (hsol : SingleGFMSol θ ω)
    (hθ0 : |θ 0| < Real.pi) (hV0 : V1 (θ 0) (ω 0) ≤ 96 / 100) :
    (∀ t ≥ 0, V1 (θ t) (ω t) ≤ 96 / 100) ∧
    (∀ t ≥ 0, |θ t| < Real.pi) ∧
    (∀ t ≥ 0, V1 (θ t) (ω t) ≤ V1 (θ 0) (ω 0) * Real.exp (-alpha1 * t)) ∧
    (∀ t ≥ 0, θ t ^ 2 + (ω t / 10) ^ 2 ≤ 5000 * V1 (θ 0) (ω 0) * Real.exp (-alpha1 * t)) := by
  let V : ℝ → ℝ := fun t => V1 (θ t) (ω t)
  let Vdot : ℝ → ℝ := fun t =>
    evalPoly p1_Vdot_int12 (Real.sin (θ t)) (1 - Real.cos (θ t)) (ω t / 10) 0 / (12 * (p1_DV : ℝ))
  have hd : ∀ t ≥ 0, HasDerivAt V (Vdot t) t := fun t ht => (p1_V1_deriv_and_decay hsol t ht).1
  have hdec : ∀ t ≥ 0, V t ≤ 96 / 100 → Vdot t ≤ -alpha1 * V t := fun t ht =>
    (p1_V1_deriv_and_decay hsol t ht).2
  have hinv := lyapunov_forward_invariant (by norm_num : (0 : ℝ) < 96 / 100) alpha1_pos hd hdec hV0
  have hexp := lyapunov_exp_decay (by norm_num : (0 : ℝ) < 96 / 100) alpha1_pos hd hdec hV0
  have hnopole : ∀ t ≥ 0, |θ t| < Real.pi :=
    no_pole_slipping (fun t ht => (hsol.deriv_θ t ht).continuousAt) hinv
      (fun t _ hpi => p1_V1_wall hpi (ω t)) hθ0
  refine ⟨hinv, hnopole, hexp, fun t ht => ?_⟩
  have hlow := p1_V1_lower (θ t) (ω t)
  have hcos := one_sub_cos_ge_sq_div_five (le_of_lt (hnopole t ht))
  have hdec_t := hexp t ht
  nlinarith

end GFMGrid
