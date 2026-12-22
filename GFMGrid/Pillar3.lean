/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.Dynamics
public import GFMGrid.Pillar1
public import GFMGrid.Pillar3Cert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Pillar 3: Exact Transcendental 3D Coupled 2-Bus Unequal-Damping 100% GFM Network Certificate

Bornholm Energy Island Sending / Offshore Wind GFM (Bus 1) Hub (`M₁ = 1/50, D₁ = 3/10`, `D₁/M₁ = 15`) coupled via AC sea cable
(`P₁₂ = 4/3`) to Receiving / HVDC-GFM (Bus 2) Cluster (`M₂ = 1/100, D₂ = 1/20`, `D₂/M₂ = 5`). Because
`D₁/M₁ ≠ D₂/M₂`, the 3D nonlinear ODE on `S¹ × ℝ²` does NOT reduce to a 2D planar swing system.

Certifies forward invariance, zero pole-slipping (`|θ(t)| < π`), and explicit exponential
convergence `(θ(t), ω₁(t), ω₂(t)) → (0, 0, 0)` directly for the true transcendental ODE.
-/

@[expose] public section

namespace GFMGrid

/-- Exact circle-lifted Putinar SOS Lyapunov function `V₃(θ, ω₁, ω₂)` on `S¹ × ℝ²`. -/
noncomputable def V3 (θ ω1 ω2 : ℝ) : ℝ :=
  evalPoly p3_V_int (Real.sin θ) (1 - Real.cos θ) (ω1 / 10) (ω2 / 10) / (p3_DV : ℝ)

def p3_BW : Nat := 35
def p3_K_num : Nat := polyUpperBoundRho p3_V_int p3_BW

/-- Certified explicit exponential Lyapunov decay rate `α₃ > 0`. -/
noncomputable def alpha3 : ℝ := (1 / 2000 : ℝ) / ((p3_K_num : ℝ) / (p3_DV : ℝ))

lemma p3_K_num_pos : 0 < p3_K_num := by
  unfold p3_K_num p3_BW
  decide

lemma alpha3_pos : 0 < alpha3 := by
  unfold alpha3
  have hK : (0 : ℝ) < (p3_K_num : ℝ) := Nat.cast_pos.mpr p3_K_num_pos
  have hD : (0 : ℝ) < (p3_DV : ℝ) := by norm_num [p3_DV]
  positivity

private lemma circle_id3 (θ : ℝ) : Real.sin θ ^ 2 + (1 - Real.cos θ) ^ 2 = 2 * (1 - Real.cos θ) := by
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Global coercivity lower bound for `V₃`. -/
theorem p3_V3_lower (θ ω1 ω2 : ℝ) :
    (1 / 1000 : ℝ) * (2 * (1 - Real.cos θ) + (ω1 / 10) ^ 2 + (ω2 / 10) ^ 2) ≤ V3 θ ω1 ω2 := by
  set u := Real.sin θ
  set v := 1 - Real.cos θ
  set W1 := ω1 / 10
  set W2 := ω2 / 10
  have hc : u ^ 2 + v ^ 2 = 2 * v := circle_id3 θ
  have hgram : 0 ≤ evalPoly (gramToPoly p3_QV_W p3_zv) u v W1 W2 :=
    evalPoly_gramToPoly_nonneg (by norm_num [p3_QV_S2]) p3_QV_W p3_QV_R p3_zv
      rfl p3_QV_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p3_QV_rows i.val (Nat.zero_le _) i.isLt)
      u v W1 W2 hc
  have hid := evalPoly_eq_of_check p3_id_QV u v W1 W2 hc
  rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
      evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc] at hid
  have hrho : evalPoly p3_rho_poly u v W1 W2 = 2 * v + W1 ^ 2 + W2 ^ 2 := by
    simp [p3_rho_poly, evalPoly, evalMono, SNat.toReal]; ring
  rw [hrho] at hid
  simp only [SNat.toReal, Nat.cast_ofNat, Nat.cast_one] at hid
  unfold V3
  change (1 / 1000 : ℝ) * (2 * v + W1 ^ 2 + W2 ^ 2) ≤ evalPoly p3_V_int u v W1 W2 / (p3_DV : ℝ)
  have hDV : (p3_DV : ℝ) = 10000 := by norm_num [p3_DV]
  rw [hDV]
  nlinarith

/-- No-pole-slipping wall: at `|θ| = π`, `V₃(θ, ω₁, ω₂) > 97/100` for all `ω₁, ω₂ ∈ ℝ`. -/
theorem p3_V3_wall {θ : ℝ} (hθ : |θ| = Real.pi) (ω1 ω2 : ℝ) :
    (97 / 100 : ℝ) < V3 θ ω1 ω2 := by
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
  set W1 := ω1 / 10
  set W2 := ω2 / 10
  have hdiff : evalPoly p3_V_int 0 2 W1 W2 - 9700 = evalPoly p3_Vpi_diff_int 0 0 W1 W2 := by
    simp [p3_V_int, p3_Vpi_diff_int, evalPoly, evalMono, SNat.toReal]; ring
  have hval : evalPoly p3_Vpi_diff_int 0 0 W1 W2 =
      5148 - 856 * W2 + 2971 * W2 ^ 2 - 14 * W1 - 2695 * W1 * W2 + 1283 * W1 ^ 2 := by
    simp [p3_Vpi_diff_int, evalPoly, evalMono, SNat.toReal]; ring
  have hstrict : 0 < evalPoly p3_Vpi_diff_int 0 0 W1 W2 := by
    rw [hval]
    nlinarith [sq_nonneg (35 * W1 - (2695 / 70 : ℝ) * W2 - (1 / 5 : ℝ)),
               sq_nonneg (38 * W2 - 12)]
  unfold V3
  rw [hu, hv]
  have hDV : (p3_DV : ℝ) = 10000 := by norm_num [p3_DV]
  rw [hDV]
  linarith

/-- Exact Lie derivative and Putinar SOS dissipation along any `TwoBusGFMSol`. -/
theorem p3_V3_deriv_and_decay {θ ω1 ω2 : ℝ → ℝ} (hsol : TwoBusGFMSol θ ω1 ω2) (t : ℝ) (ht : 0 ≤ t) :
    let u := Real.sin (θ t)
    let v := 1 - Real.cos (θ t)
    let W1 := ω1 t / 10
    let W2 := ω2 t / 10
    let Vdot := evalPoly p3_Vdot_int3 u v W1 W2 / (3 * (p3_DV : ℝ))
    HasDerivAt (fun s => V3 (θ s) (ω1 s) (ω2 s)) Vdot t ∧
    (V3 (θ t) (ω1 t) (ω2 t) ≤ 97 / 100 → Vdot ≤ -alpha3 * V3 (θ t) (ω1 t) (ω2 t)) := by
  set u := Real.sin (θ t)
  set v := 1 - Real.cos (θ t)
  set W1 := ω1 t / 10
  set W2 := ω2 t / 10
  have hc : u ^ 2 + v ^ 2 = 2 * v := circle_id3 (θ t)
  have hθ := hsol.deriv_θ t ht
  have hω1 := hsol.deriv_ω1 t ht
  have hω2 := hsol.deriv_ω2 t ht
  have hsin : Real.sin (delta0_p1 + θ t) = (3 / 5) * (1 - v) + (4 / 5) * u := by
    rw [Real.sin_add, sin_delta0_p1, cos_delta0_p1]; simp only [u, v]; ring
  have hu : HasDerivAt (fun s => Real.sin (θ s)) ((1 - v) * (10 * W1 - 10 * W2)) t := by
    have h1 := hθ.sin; convert h1 using 1; simp only [v, W1, W2]; ring
  have hv : HasDerivAt (fun s => 1 - Real.cos (θ s)) (u * (10 * W1 - 10 * W2)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub hθ.cos; convert h1 using 1; simp only [u, W1, W2]; ring
  have hW1 : HasDerivAt (fun s => ω1 s / 10) (-15 * W1 + 4 * v - (16 / 3) * u) t := by
    have h1 := hω1.div_const 10; convert h1 using 1; rw [hsin]; simp only [W1]; ring
  have hW2 : HasDerivAt (fun s => ω2 s / 10) (-5 * W2 - 8 * v + (32 / 3) * u) t := by
    have h1 := hω2.div_const 10; convert h1 using 1; rw [hsin]; simp only [W2]; ring
  have hV_deriv_raw : HasDerivAt (fun s => V3 (θ s) (ω1 s) (ω2 s)) _ t :=
    (hasDerivAt_evalPoly p3_V_int hu hv hW1 hW2).div_const (p3_DV : ℝ)
  have hdu3 : evalPoly p3_du3 u v W1 W2 = 3 * ((1 - v) * (10 * W1 - 10 * W2)) := by
    simp [p3_du3, evalPoly, evalMono, SNat.toReal]; ring
  have hdv3 : evalPoly p3_dv3 u v W1 W2 = 3 * (u * (10 * W1 - 10 * W2)) := by
    simp [p3_dv3, evalPoly, evalMono, SNat.toReal]; ring
  have hdW1_3 : evalPoly p3_dW1_3 u v W1 W2 = 3 * (-15 * W1 + 4 * v - (16 / 3) * u) := by
    simp [p3_dW1_3, evalPoly, evalMono, SNat.toReal]; ring
  have hdW2_3 : evalPoly p3_dW2_3 u v W1 W2 = 3 * (-5 * W2 - 8 * v + (32 / 3) * u) := by
    simp [p3_dW2_3, evalPoly, evalMono, SNat.toReal]; ring
  have hDV_ne : (p3_DV : ℝ) ≠ 0 := by norm_num [p3_DV]
  have hVdot_eq : evalPoly p3_Vdot_int3 u v W1 W2 / (3 * (p3_DV : ℝ)) = (evalPoly (polyPartialU p3_V_int) u v W1 W2 * ((1 - v) * (10 * W1 - 10 * W2)) +
       evalPoly (polyPartialV p3_V_int) u v W1 W2 * (u * (10 * W1 - 10 * W2)) +
       evalPoly (polyPartialW1 p3_V_int) u v W1 W2 * (-15 * W1 + 4 * v - (16 / 3) * u) +
       evalPoly (polyPartialW2 p3_V_int) u v W1 W2 * (-5 * W2 - 8 * v + (32 / 3) * u)) / (p3_DV : ℝ) := by
    unfold p3_Vdot_int3
    rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
        evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc,
        evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc,
        evalPoly_polyMul _ _ _ _ _ _ hc, hdu3, hdv3, hdW1_3, hdW2_3]
    field_simp; ring
  refine ⟨by rwa [← hVdot_eq] at hV_deriv_raw, ?_⟩
  intro hle
  have hQs := evalPoly_gramToPoly_nonneg (by norm_num [p3_Qs_S2]) p3_Qs_W p3_Qs_R p3_zs
    rfl p3_Qs_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p3_Qs_rows i.val (Nat.zero_le _) i.isLt)
    u v W1 W2 hc
  have hQ0 := evalPoly_gramToPoly_nonneg (by norm_num [p3_Q0_S2]) p3_Q0_W p3_Q0_R p3_zq
    rfl p3_Q0_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p3_Q0_rows i.val (Nat.zero_le _) i.isLt)
    u v W1 W2 hc
  have hv0 : 0 ≤ v := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hs_nonneg : 0 ≤ evalPoly p3_s_int u v W1 W2 := by
    unfold p3_s_int
    rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc]
    simp only [evalPoly, evalMono, SNat.toReal, p3_csv_scaled, pow_zero, pow_one, mul_one, one_mul, add_zero]
    positivity
  have hcV_nonneg : 0 ≤ evalPoly p3_cV_int u v W1 W2 := by
    unfold p3_cV_int
    rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc]
    simp only [evalPoly, evalMono, SNat.toReal, pow_zero, mul_one, add_zero, Nat.cast_ofNat, Nat.cast_one]
    unfold V3 at hle
    change evalPoly p3_V_int u v W1 W2 / (p3_DV : ℝ) ≤ 97 / 100 at hle
    have hDV : (p3_DV : ℝ) = 10000 := by norm_num [p3_DV]
    rw [hDV] at hle; linarith
  have hid := evalPoly_eq_of_check p3_id_Q0 u v W1 W2 hc
  rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
      evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
      evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
      evalPoly_polyMul _ _ _ _ _ _ hc] at hid
  have hrho : evalPoly p3_rho_poly u v W1 W2 = 2 * v + W1 ^ 2 + W2 ^ 2 := by
    simp [p3_rho_poly, evalPoly, evalMono, SNat.toReal]; ring
  rw [hrho] at hid
  simp only [SNat.toReal, Nat.cast_ofNat, Nat.cast_one] at hid
  have hprod := mul_nonneg hs_nonneg hcV_nonneg
  have hDV_eq : (p3_DV : ℝ) = 10000 := by norm_num [p3_DV]
  have hVdot_le_rho :
      evalPoly p3_Vdot_int3 u v W1 W2 / (3 * (p3_DV : ℝ)) ≤ -(1 / 2000 : ℝ) * (2 * v + W1 ^ 2 + W2 ^ 2) := by
    rw [hDV_eq]; linarith
  have hV_low := p3_V3_lower (θ t) (ω1 t) (ω2 t)
  have hW_sum : W1 ^ 2 + W2 ^ 2 ≤ 970 := by
    change (1 / 1000 : ℝ) * (2 * v + W1 ^ 2 + W2 ^ 2) ≤ V3 (θ t) (ω1 t) (ω2 t) at hV_low
    nlinarith
  have hBW_eq : (p3_BW : ℝ) = 35 := by norm_num [p3_BW]
  have hW1_sq : W1 ^ 2 ≤ 970 := by linarith [sq_nonneg W2]
  have hW2_sq : W2 ^ 2 ≤ 970 := by linarith [sq_nonneg W1]
  have hW1_abs : |W1| ≤ (p3_BW : ℝ) := by
    rw [abs_le, hBW_eq]; constructor <;> nlinarith only [hW1_sq]
  have hW2_abs : |W2| ≤ (p3_BW : ℝ) := by
    rw [abs_le, hBW_eq]; constructor <;> nlinarith only [hW2_sq]
  have hV_upper := evalPoly_le_upperBoundRho p3_V_int p3_BW hc hW1_abs hW2_abs p3_V_orderGe2
  have hV_le_K : V3 (θ t) (ω1 t) (ω2 t) ≤ ((p3_K_num : ℝ) / (p3_DV : ℝ)) * (2 * v + W1 ^ 2 + W2 ^ 2) := by
    unfold V3 p3_K_num
    change evalPoly p3_V_int u v W1 W2 / (p3_DV : ℝ) ≤ _
    have hDVpos : (0 : ℝ) < (p3_DV : ℝ) := by norm_num [p3_DV]
    rw [div_le_iff₀ hDVpos]
    have : ((polyUpperBoundRho p3_V_int p3_BW : ℝ) / (p3_DV : ℝ)) * (2 * v + W1 ^ 2 + W2 ^ 2) * (p3_DV : ℝ) =
        (polyUpperBoundRho p3_V_int p3_BW : ℝ) * (2 * v + W1 ^ 2 + W2 ^ 2) := by field_simp
    rw [this]; exact hV_upper
  have hK0 : (p3_K_num : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr p3_K_num_pos)
  unfold alpha3
  have hKpos : (0 : ℝ) < (p3_K_num : ℝ) := Nat.cast_pos.mpr p3_K_num_pos
  have hDVpos : (0 : ℝ) < (p3_DV : ℝ) := by norm_num [p3_DV]
  have h1 := mul_le_mul_of_nonneg_left hV_le_K (by positivity : (0 : ℝ) ≤ (1 / 2000 : ℝ) / ((p3_K_num : ℝ) / (p3_DV : ℝ)))
  have h2 : (1 / 2000 : ℝ) / ((p3_K_num : ℝ) / (p3_DV : ℝ)) * (((p3_K_num : ℝ) / (p3_DV : ℝ)) * (2 * v + W1 ^ 2 + W2 ^ 2)) =
      (1 / 2000 : ℝ) * (2 * v + W1 ^ 2 + W2 ^ 2) := by
    have hK0 : (p3_K_num : ℝ) ≠ 0 := ne_of_gt hKpos
    have hD0 : (p3_DV : ℝ) ≠ 0 := ne_of_gt hDVpos
    field_simp
  linarith

/-- Main Pillar 3 Theorem: Forward invariance, zero pole-slipping, and explicit exponential
convergence `(θ(t), ω₁(t), ω₂(t)) → (0, 0, 0)` for the irreducible 3D 2-bus GFM network. -/
theorem p3_twobus_3d_roa_exp_stable {θ ω1 ω2 : ℝ → ℝ} (hsol : TwoBusGFMSol θ ω1 ω2)
    (hθ0 : |θ 0| < Real.pi) (hV0 : V3 (θ 0) (ω1 0) (ω2 0) ≤ 97 / 100) :
    (∀ t ≥ 0, V3 (θ t) (ω1 t) (ω2 t) ≤ 97 / 100) ∧
    (∀ t ≥ 0, |θ t| < Real.pi) ∧
    (∀ t ≥ 0, V3 (θ t) (ω1 t) (ω2 t) ≤ V3 (θ 0) (ω1 0) (ω2 0) * Real.exp (-alpha3 * t)) ∧
    (∀ t ≥ 0, θ t ^ 2 + (ω1 t / 10) ^ 2 + (ω2 t / 10) ^ 2 ≤
        2500 * V3 (θ 0) (ω1 0) (ω2 0) * Real.exp (-alpha3 * t)) := by
  let V : ℝ → ℝ := fun t => V3 (θ t) (ω1 t) (ω2 t)
  let Vdot : ℝ → ℝ := fun t =>
    evalPoly p3_Vdot_int3 (Real.sin (θ t)) (1 - Real.cos (θ t)) (ω1 t / 10) (ω2 t / 10) / (3 * (p3_DV : ℝ))
  have hd : ∀ t ≥ 0, HasDerivAt V (Vdot t) t := fun t ht => (p3_V3_deriv_and_decay hsol t ht).1
  have hdec : ∀ t ≥ 0, V t ≤ 97 / 100 → Vdot t ≤ -alpha3 * V t := fun t ht =>
    (p3_V3_deriv_and_decay hsol t ht).2
  have hinv := lyapunov_forward_invariant (by norm_num : (0 : ℝ) < 97 / 100) alpha3_pos hd hdec hV0
  have hexp := lyapunov_exp_decay (by norm_num : (0 : ℝ) < 97 / 100) alpha3_pos hd hdec hV0
  have hnopole : ∀ t ≥ 0, |θ t| < Real.pi :=
    no_pole_slipping (fun t ht => (hsol.deriv_θ t ht).continuousAt) hinv
      (fun t _ hpi => p3_V3_wall hpi (ω1 t) (ω2 t)) hθ0
  refine ⟨hinv, hnopole, hexp, fun t ht => ?_⟩
  have hlow := p3_V3_lower (θ t) (ω1 t) (ω2 t)
  have hcos := one_sub_cos_ge_sq_div_five (le_of_lt (hnopole t ht))
  have hdec_t := hexp t ht
  nlinarith

end GFMGrid
