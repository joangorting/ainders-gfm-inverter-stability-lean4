/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.Defs
public import GFMGrid.Dynamics
public import GFMGrid.Pillar2Cert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Pillar 2: Exact Transcendental 3-Mode Hybrid Current-Saturated GFM Inverter Certificate

Certifies forward invariance, zero pole-slipping (`|θ(t)| < π`), and explicit exponential
convergence `(θ(t), ω(t)) → (0, 0)` directly for the true transcendental 3-mode piecewise-smooth
circular current-limited GFM inverter ODE:
  `θ' = ω`, `M ω' = P_m - D ω - PeSat(δ₀ + θ)`
where `‖i(δ)‖ = (2/X) |sin(δ/2)| ≤ I_max = 6/5`, switching continuously at `|sin(δ/2)| = 9/20`
with exact 7-24-25 nominal operating point `sin(δ₀/2) = 7/25`, `cos(δ₀/2) = 24/25`, `P_m = 448/625`.
-/

@[expose] public section

namespace GFMGrid

lemma sin_half_delta0_p2 : Real.sin (delta0_p2 / 2) = 7 / 25 := by
  unfold delta0_p2
  have h : 2 * Real.arcsin (7 / 25) / 2 = Real.arcsin (7 / 25) := by ring
  rw [h]
  exact Real.sin_arcsin (by norm_num) (by norm_num)

lemma cos_half_delta0_p2 : Real.cos (delta0_p2 / 2) = 24 / 25 := by
  unfold delta0_p2
  have h : 2 * Real.arcsin (7 / 25) / 2 = Real.arcsin (7 / 25) := by ring
  rw [h, Real.cos_arcsin]
  have hsq : (1 : ℝ) - (7 / 25) ^ 2 = (24 / 25) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

/-- Common degree-4 exact half-angle Putinar SOS Lyapunov function `V₂(θ, ω)`. -/
noncomputable def V2 (θ ω : ℝ) : ℝ :=
  evalPoly p2_V_int (Real.sin (θ / 2)) (1 - Real.cos (θ / 2)) (ω / 10) 0 / (p2_DV : ℝ)

def p2_BW : Nat := 45
def p2_K_num : Nat := polyUpperBoundRho p2_V_int p2_BW

/-- Certified explicit exponential Lyapunov decay rate `α₂ > 0`. -/
noncomputable def alpha2 : ℝ := (1 / 5000 : ℝ) / ((p2_K_num : ℝ) / (p2_DV : ℝ))

lemma p2_K_num_pos : 0 < p2_K_num := by
  unfold p2_K_num p2_BW
  decide

lemma alpha2_pos : 0 < alpha2 := by
  unfold alpha2
  have hK : (0 : ℝ) < (p2_K_num : ℝ) := Nat.cast_pos.mpr p2_K_num_pos
  have hD : (0 : ℝ) < (p2_DV : ℝ) := by norm_num [p2_DV]
  positivity

private lemma half_circle_id (θ : ℝ) :
    Real.sin (θ / 2) ^ 2 + (1 - Real.cos (θ / 2)) ^ 2 = 2 * (1 - Real.cos (θ / 2)) := by
  have h := Real.sin_sq_add_cos_sq (θ / 2)
  nlinarith

/-- Global coercivity lower bound for `V₂`. -/
theorem p2_V2_lower (θ ω : ℝ) :
    (1 / 2000 : ℝ) * (2 * (1 - Real.cos (θ / 2)) + (ω / 10) ^ 2) ≤ V2 θ ω := by
  set u := Real.sin (θ / 2)
  set v := 1 - Real.cos (θ / 2)
  set W := ω / 10
  have hc : u ^ 2 + v ^ 2 = 2 * v := half_circle_id θ
  have hgram : 0 ≤ evalPoly (gramToPoly p2_QV_W p2_zv) u v W 0 :=
    evalPoly_gramToPoly_nonneg (by norm_num [p2_QV_S2]) p2_QV_W p2_QV_R p2_zv
      rfl p2_QV_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_QV_rows i.val (Nat.zero_le _) i.isLt)
      u v W 0 hc
  have hid := evalPoly_eq_of_check p2_id_QV u v W 0 hc
  rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
      evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc] at hid
  have hrho : evalPoly p2_rho_poly u v W 0 = 2 * v + W ^ 2 := by
    simp [p2_rho_poly, evalPoly, evalMono, SNat.toReal]
  rw [hrho] at hid
  simp only [SNat.toReal, Nat.cast_ofNat, Nat.cast_one] at hid
  unfold V2
  change (1 / 2000 : ℝ) * (2 * v + W ^ 2) ≤ evalPoly p2_V_int u v W 0 / (p2_DV : ℝ)
  have hDV : (p2_DV : ℝ) = 10000 := by norm_num [p2_DV]
  rw [hDV]
  nlinarith

/-- No-pole-slipping wall: at `|θ| = π`, `V₂(θ, ω) > 95/100` for every `ω ∈ ℝ`. -/
theorem p2_V2_wall {θ : ℝ} (hθ : |θ| = Real.pi) (ω : ℝ) :
    (19 / 20 : ℝ) < V2 θ ω := by
  set W := ω / 10
  have hDV : (p2_DV : ℝ) = 10000 := by norm_num [p2_DV]
  rcases abs_eq (le_of_lt Real.pi_pos) |>.mp hθ with hpos | hneg
  · have hu : Real.sin (θ / 2) = 1 := by rw [hpos, Real.sin_pi_div_two]
    have hv : 1 - Real.cos (θ / 2) = 1 := by rw [hpos, Real.cos_pi_div_two]; norm_num
    have hdiff : evalPoly p2_V_int 1 1 W 0 - 9500 = evalPoly p2_Vpi_pos_diff_int 0 0 W 0 := by
      simp [p2_V_int, p2_Vpi_pos_diff_int, evalPoly, evalMono, SNat.toReal]; ring
    have hval : evalPoly p2_Vpi_pos_diff_int 0 0 W 0 =
        36833 + 9258 * W + 1486 * W ^ 2 - 135 * W ^ 3 + 378 * W ^ 4 := by
      simp [p2_Vpi_pos_diff_int, evalPoly, evalMono, SNat.toReal]; ring
    have hstrict : 0 < evalPoly p2_Vpi_pos_diff_int 0 0 W 0 := by
      rw [hval]
      nlinarith [sq_nonneg (19 * W ^ 2 - (135 / 38 : ℝ) * W), sq_nonneg (38 * W + 122)]
    unfold V2
    rw [hu, hv, hDV]
    linarith
  · have hth : θ = -Real.pi := by linarith
    have hu : Real.sin (θ / 2) = -1 := by
      rw [hth, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hv : 1 - Real.cos (θ / 2) = 1 := by
      rw [hth, neg_div, Real.cos_neg, Real.cos_pi_div_two]; norm_num
    have hdiff : evalPoly p2_V_int (-1) 1 W 0 - 9500 = evalPoly p2_Vpi_neg_diff_int 0 0 W 0 := by
      simp [p2_V_int, p2_Vpi_neg_diff_int, evalPoly, evalMono, SNat.toReal]; ring
    have hval : evalPoly p2_Vpi_neg_diff_int 0 0 W 0 =
        16153 - 18424 * W + 11664 * W ^ 2 - 1151 * W ^ 3 + 378 * W ^ 4 := by
      simp [p2_Vpi_neg_diff_int, evalPoly, evalMono, SNat.toReal]; ring
    have hstrict : 0 < evalPoly p2_Vpi_neg_diff_int 0 0 W 0 := by
      rw [hval]
      nlinarith [sq_nonneg (19 * W ^ 2 - (1151 / 38 : ℝ) * W), sq_nonneg (100 * W - 92)]
    unfold V2
    rw [hu, hv, hDV]
    linarith

/-- Exact Lie derivative and 3-mode hybrid Putinar SOS dissipation along any `SatGFMSol`. -/
theorem p2_V2_deriv_and_decay {θ ω : ℝ → ℝ} (hsol : SatGFMSol θ ω) (t : ℝ) (ht : 0 ≤ t) :
    ∃ Vdot : ℝ,
      HasDerivAt (fun s => V2 (θ s) (ω s)) Vdot t ∧
      (V2 (θ t) (ω t) ≤ 19 / 20 → Vdot ≤ -alpha2 * V2 (θ t) (ω t)) := by
  set u := Real.sin (θ t / 2)
  set v := 1 - Real.cos (θ t / 2)
  set W := ω t / 10
  have hc : u ^ 2 + v ^ 2 = 2 * v := half_circle_id (θ t)
  have hθ := hsol.deriv_θ t ht
  have hω := hsol.deriv_ω t ht
  have hθ2 : HasDerivAt (fun s => θ s / 2) (5 * W) t := by
    have h1 := hθ.div_const 2
    convert h1 using 1
    simp only [W]; ring
  have hu : HasDerivAt (fun s => Real.sin (θ s / 2)) ((1 - v) * (5 * W)) t := by
    have h1 := hθ2.sin
    convert h1 using 1
    simp only [v]; ring
  have hv : HasDerivAt (fun s => 1 - Real.cos (θ s / 2)) (u * (5 * W)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub hθ2.cos
    convert h1 using 1
    simp only [u]; ring
  have hW : HasDerivAt (fun s => ω s / 10)
      ((448 / 625 - (9 / 50) * (10 * W) - PeSat (delta0_p2 + θ t)) / (2 / 125) / 10) t := by
    have h1 := hω.div_const 10
    convert h1 using 1
    simp only [W]; ring
  have h0 : HasDerivAt (fun _ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have hV_deriv_raw : HasDerivAt (fun s => V2 (θ s) (ω s)) _ t :=
    (hasDerivAt_evalPoly p2_V_int hu hv hW h0).div_const (p2_DV : ℝ)
  set sh := Real.sin ((delta0_p2 + θ t) / 2)
  set ch := Real.cos ((delta0_p2 + θ t) / 2)
  have hsh_eq : sh = (7 / 25) * (1 - v) + (24 / 25) * u := by
    have hadd : (delta0_p2 + θ t) / 2 = delta0_p2 / 2 + θ t / 2 := by ring
    simp only [sh, hadd, Real.sin_add, sin_half_delta0_p2, cos_half_delta0_p2, u, v]; ring
  have hch_eq : ch = (24 / 25) * (1 - v) - (7 / 25) * u := by
    have hadd : (delta0_p2 + θ t) / 2 = delta0_p2 / 2 + θ t / 2 := by ring
    simp only [ch, hadd, Real.cos_add, sin_half_delta0_p2, cos_half_delta0_p2, u, v]; ring
  have hsh25 : evalPoly p2_sh25 u v W 0 = 25 * sh := by
    rw [hsh_eq]; simp [p2_sh25, evalPoly, evalMono, SNat.toReal]; ring
  have hch25 : evalPoly p2_ch25 u v W 0 = 25 * ch := by
    rw [hch_eq]; simp [p2_ch25, evalPoly, evalMono, SNat.toReal]; ring
  have hdu600 : evalPoly p2_du600 u v W 0 = 600 * ((1 - v) * (5 * W)) := by
    simp [p2_du600, evalPoly, evalMono, SNat.toReal]; ring
  have hdv600 : evalPoly p2_dv600 u v W 0 = 600 * (u * (5 * W)) := by
    simp [p2_dv600, evalPoly, evalMono, SNat.toReal]; ring
  have hDV_eq : (p2_DV : ℝ) = 10000 := by norm_num [p2_DV]
  have hDV_ne : (p2_DV : ℝ) ≠ 0 := by norm_num [p2_DV]
  have hrho : evalPoly p2_rho_poly u v W 0 = 2 * v + W ^ 2 := by
    simp [p2_rho_poly, evalPoly, evalMono, SNat.toReal]
  -- Helper converting Vdot ≤ -(1/5000)*(2v + W^2) into Vdot ≤ -alpha2 * V2
  have finish_decay : ∀ Vdot : ℝ, V2 (θ t) (ω t) ≤ 19 / 20 →
      Vdot ≤ -(1 / 5000 : ℝ) * (2 * v + W ^ 2) → Vdot ≤ -alpha2 * V2 (θ t) (ω t) := by
    intro Vdot hle hVdot_rho
    have hV_low := p2_V2_lower (θ t) (ω t)
    have hv0 : 0 ≤ v := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hW_sq : W ^ 2 ≤ 1900 := by
      change (1 / 2000 : ℝ) * (2 * v + W ^ 2) ≤ V2 (θ t) (ω t) at hV_low
      nlinarith
    have hW_abs : |W| ≤ (p2_BW : ℝ) := by
      rw [abs_le]
      have hBW : (p2_BW : ℝ) = 45 := by norm_num [p2_BW]
      rw [hBW]; constructor <;> nlinarith
    have h0_abs : |(0 : ℝ)| ≤ (p2_BW : ℝ) := by simp
    have hV_upper := evalPoly_le_upperBoundRho p2_V_int p2_BW hc hW_abs h0_abs p2_V_orderGe2
    simp only [sq, mul_zero, add_zero] at hV_upper
    have hV_le_K : V2 (θ t) (ω t) ≤ ((p2_K_num : ℝ) / (p2_DV : ℝ)) * (2 * v + W ^ 2) := by
      unfold V2 p2_K_num
      change evalPoly p2_V_int u v W 0 / (p2_DV : ℝ) ≤ _
      have hDVpos : (0 : ℝ) < (p2_DV : ℝ) := by norm_num [p2_DV]
      rw [div_le_iff₀ hDVpos]
      have : ((polyUpperBoundRho p2_V_int p2_BW : ℝ) / (p2_DV : ℝ)) * (2 * v + W ^ 2) * (p2_DV : ℝ) =
          (polyUpperBoundRho p2_V_int p2_BW : ℝ) * (2 * v + W ^ 2) := by field_simp
      rw [this]; simpa [sq] using hV_upper
    have hK0 : (p2_K_num : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr p2_K_num_pos)
    have hKpos : (0 : ℝ) < (p2_K_num : ℝ) / (p2_DV : ℝ) := by
      have : (0 : ℝ) < (p2_K_num : ℝ) := Nat.cast_pos.mpr p2_K_num_pos
      have : (0 : ℝ) < (p2_DV : ℝ) := by norm_num [p2_DV]
      positivity
    unfold alpha2
    have h1 := mul_le_mul_of_nonneg_left hV_le_K (by positivity : (0 : ℝ) ≤ (1 / 5000 : ℝ) / ((p2_K_num : ℝ) / (p2_DV : ℝ)))
    have h2 : (1 / 5000 : ℝ) / ((p2_K_num : ℝ) / (p2_DV : ℝ)) * (((p2_K_num : ℝ) / (p2_DV : ℝ)) * (2 * v + W ^ 2)) =
        (1 / 5000 : ℝ) * (2 * v + W ^ 2) := by field_simp
    linarith
  have hcV_nonneg : V2 (θ t) (ω t) ≤ 19 / 20 → 0 ≤ evalPoly p2_cV_int u v W 0 := by
    intro hle
    unfold p2_cV_int
    rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc]
    simp only [evalPoly, evalMono, SNat.toReal, pow_zero, mul_one, add_zero, Nat.cast_ofNat, Nat.cast_one]
    unfold V2 at hle
    change evalPoly p2_V_int u v W 0 / (p2_DV : ℝ) ≤ 19 / 20 at hle
    rw [hDV_eq] at hle
    linarith
  -- Case split across the 3 exact physical current-limiting modes!
  by_cases hmode0 : |sh| ≤ 9 / 20
  · -- Mode 0: Unsaturated (`|sin(δ/2)| ≤ 9/20`)
    have hPe : PeSat (delta0_p2 + θ t) = (8 / 3) * sh * ch := by
      unfold PeSat; change (if |sh| ≤ 9 / 20 then (8 / 3) * sh * ch else _) = _; simp [hmode0]
    have hdW600 : evalPoly p2_dW600_u u v W 0 =
        600 * ((448 / 625 - (9 / 50) * (10 * W) - PeSat (delta0_p2 + θ t)) / (2 / 125) / 10) := by
      unfold p2_dW600_u
      rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
          evalPoly_polyMul _ _ _ _ _ _ hc, hsh25, hch25, hPe]
      simp [evalPoly, evalMono, SNat.toReal]; ring
    have hVdot_eq : evalPoly p2_u_Vdot600 u v W 0 / (600 * (p2_DV : ℝ)) = (evalPoly (polyPartialU p2_V_int) u v W 0 * ((1 - v) * (5 * W)) +
       evalPoly (polyPartialV p2_V_int) u v W 0 * (u * (5 * W)) +
       evalPoly (polyPartialW1 p2_V_int) u v W 0 *
         ((448 / 625 - (9 / 50) * (10 * W) - PeSat (delta0_p2 + θ t)) / (2 / 125) / 10) +
       evalPoly (polyPartialW2 p2_V_int) u v W 0 * 0) / (p2_DV : ℝ) := by
      unfold p2_u_Vdot600
      rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
          evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc,
          evalPoly_polyMul _ _ _ _ _ _ hc, hdu600, hdv600, hdW600]
      field_simp; ring
    refine ⟨evalPoly p2_u_Vdot600 u v W 0 / (600 * (p2_DV : ℝ)), ?_, fun hle => finish_decay _ hle ?_⟩
    · rwa [← hVdot_eq] at hV_deriv_raw
    · have hQsv := evalPoly_gramToPoly_nonneg (by norm_num [p2_u_Qsv_S2]) p2_u_Qsv_W p2_u_Qsv_R p2_u_zsv
        rfl p2_u_Qsv_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_u_Qsv_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
      have hQsg := evalPoly_gramToPoly_nonneg (by norm_num [p2_u_Qsg_S2]) p2_u_Qsg_W p2_u_Qsg_R p2_u_zsg
        rfl p2_u_Qsg_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_u_Qsg_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
      have hQ0 := evalPoly_gramToPoly_nonneg (by norm_num [p2_u_Q0_S2]) p2_u_Q0_W p2_u_Q0_R p2_u_zq
        rfl p2_u_Q0_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_u_Q0_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
      have hg0 : 0 ≤ evalPoly p2_g0_10000 u v W 0 := by
        unfold p2_g0_10000
        rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
            evalPoly_polyMul _ _ _ _ _ _ hc, hsh25]
        simp only [evalPoly, evalMono, SNat.toReal, pow_zero, mul_one, add_zero, Nat.cast_ofNat]
        have hsh_sq : sh ^ 2 ≤ (9 / 20) ^ 2 := by
          rw [abs_le] at hmode0; nlinarith
        nlinarith
      have hprod1 := mul_nonneg hQsv (hcV_nonneg hle)
      have hprod2 := mul_nonneg hQsg hg0
      have hid := evalPoly_eq_of_check p2_u_id_Q0 u v W 0 hc
      rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
          evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
          evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
          evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
          evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc, hrho] at hid
      simp only [SNat.toReal, Nat.cast_ofNat, Nat.cast_one] at hid
      rw [hDV_eq]; linarith
  · by_cases hmodep : 9 / 20 < sh
    · -- Mode +: Positive Current Saturation (`sin(δ/2) > 9/20`)
      have hPe : PeSat (delta0_p2 + θ t) = (6 / 5) * ch := by
        unfold PeSat; change (if |sh| ≤ 9 / 20 then _ else if 9 / 20 < sh then (6 / 5) * ch else _) = _
        simp [hmode0, hmodep]
      have hdW600 : evalPoly p2_dW600_p u v W 0 =
          600 * ((448 / 625 - (9 / 50) * (10 * W) - PeSat (delta0_p2 + θ t)) / (2 / 125) / 10) := by
        unfold p2_dW600_p
        rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc, hch25, hPe]
        simp [evalPoly, evalMono, SNat.toReal]; ring
      have hVdot_eq : evalPoly p2_p_Vdot600 u v W 0 / (600 * (p2_DV : ℝ)) = (evalPoly (polyPartialU p2_V_int) u v W 0 * ((1 - v) * (5 * W)) +
       evalPoly (polyPartialV p2_V_int) u v W 0 * (u * (5 * W)) +
       evalPoly (polyPartialW1 p2_V_int) u v W 0 *
         ((448 / 625 - (9 / 50) * (10 * W) - PeSat (delta0_p2 + θ t)) / (2 / 125) / 10) +
       evalPoly (polyPartialW2 p2_V_int) u v W 0 * 0) / (p2_DV : ℝ) := by
        unfold p2_p_Vdot600
        rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
            evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc,
            evalPoly_polyMul _ _ _ _ _ _ hc, hdu600, hdv600, hdW600]
        field_simp; ring
      refine ⟨evalPoly p2_p_Vdot600 u v W 0 / (600 * (p2_DV : ℝ)), ?_, fun hle => finish_decay _ hle ?_⟩
      · rwa [← hVdot_eq] at hV_deriv_raw
      · have hQsv := evalPoly_gramToPoly_nonneg (by norm_num [p2_p_Qsv_S2]) p2_p_Qsv_W p2_p_Qsv_R p2_p_zsv
          rfl p2_p_Qsv_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_p_Qsv_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
        have hQsg := evalPoly_gramToPoly_nonneg (by norm_num [p2_p_Qsg_S2]) p2_p_Qsg_W p2_p_Qsg_R p2_p_zsg
          rfl p2_p_Qsg_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_p_Qsg_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
        have hQ0 := evalPoly_gramToPoly_nonneg (by norm_num [p2_p_Q0_S2]) p2_p_Q0_W p2_p_Q0_R p2_p_zq
          rfl p2_p_Q0_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_p_Q0_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
        have hgp : 0 ≤ evalPoly p2_gp_100 u v W 0 := by
          unfold p2_gp_100
          rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc, hsh25]
          simp only [evalPoly, evalMono, SNat.toReal, pow_zero, mul_one, add_zero, Nat.cast_ofNat]
          linarith
        have hprod1 := mul_nonneg hQsv (hcV_nonneg hle)
        have hprod2 := mul_nonneg hQsg hgp
        have hid := evalPoly_eq_of_check p2_p_id_Q0 u v W 0 hc
        rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
            evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
            evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
            evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
            evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc, hrho] at hid
        simp only [SNat.toReal, Nat.cast_ofNat, Nat.cast_one] at hid
        rw [hDV_eq]; linarith
    · -- Mode -: Negative Current Saturation (`sin(δ/2) < -9/20`)
      have hmodem : sh < -(9 / 20) := by
        have h1 : 9 / 20 < |sh| := lt_of_not_ge hmode0
        rcases le_or_gt 0 sh with hs | hs
        · rw [abs_of_nonneg hs] at h1; exact absurd h1 hmodep
        · rw [abs_of_neg hs] at h1; linarith
      have hPe : PeSat (delta0_p2 + θ t) = -(6 / 5) * ch := by
        unfold PeSat; change (if |sh| ≤ 9 / 20 then _ else if 9 / 20 < sh then _ else -(6 / 5) * ch) = _
        simp [hmode0, hmodep]
      have hdW600 : evalPoly p2_dW600_m u v W 0 =
          600 * ((448 / 625 - (9 / 50) * (10 * W) - PeSat (delta0_p2 + θ t)) / (2 / 125) / 10) := by
        unfold p2_dW600_m
        rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc, hch25, hPe]
        simp [evalPoly, evalMono, SNat.toReal]; ring
      have hVdot_eq : evalPoly p2_m_Vdot600 u v W 0 / (600 * (p2_DV : ℝ)) = (evalPoly (polyPartialU p2_V_int) u v W 0 * ((1 - v) * (5 * W)) +
       evalPoly (polyPartialV p2_V_int) u v W 0 * (u * (5 * W)) +
       evalPoly (polyPartialW1 p2_V_int) u v W 0 *
         ((448 / 625 - (9 / 50) * (10 * W) - PeSat (delta0_p2 + θ t)) / (2 / 125) / 10) +
       evalPoly (polyPartialW2 p2_V_int) u v W 0 * 0) / (p2_DV : ℝ) := by
        unfold p2_m_Vdot600
        rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
            evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc,
            evalPoly_polyMul _ _ _ _ _ _ hc, hdu600, hdv600, hdW600]
        field_simp; ring
      refine ⟨evalPoly p2_m_Vdot600 u v W 0 / (600 * (p2_DV : ℝ)), ?_, fun hle => finish_decay _ hle ?_⟩
      · rwa [← hVdot_eq] at hV_deriv_raw
      · have hQsv := evalPoly_gramToPoly_nonneg (by norm_num [p2_m_Qsv_S2]) p2_m_Qsv_W p2_m_Qsv_R p2_m_zsv
          rfl p2_m_Qsv_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_m_Qsv_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
        have hQsg := evalPoly_gramToPoly_nonneg (by norm_num [p2_m_Qsg_S2]) p2_m_Qsg_W p2_m_Qsg_R p2_m_zsg
          rfl p2_m_Qsg_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_m_Qsg_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
        have hQ0 := evalPoly_gramToPoly_nonneg (by norm_num [p2_m_Q0_S2]) p2_m_Q0_W p2_m_Q0_R p2_m_zq
          rfl p2_m_Q0_meta (fun i => checkRowsRange_sound _ _ _ _ _ _ p2_m_Q0_rows i.val (Nat.zero_le _) i.isLt) u v W 0 hc
        have hgm : 0 ≤ evalPoly p2_gm_100 u v W 0 := by
          unfold p2_gm_100
          rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc, hsh25]
          simp only [evalPoly, evalMono, SNat.toReal, pow_zero, mul_one, add_zero, Nat.cast_ofNat]
          linarith
        have hprod1 := mul_nonneg hQsv (hcV_nonneg hle)
        have hprod2 := mul_nonneg hQsg hgm
        have hid := evalPoly_eq_of_check p2_m_id_Q0 u v W 0 hc
        rw [evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyAdd _ _ _ _ _ _ hc,
            evalPoly_polyAdd _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
            evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
            evalPoly_polyScale _ _ _ _ _ _ hc, evalPoly_polyScale _ _ _ _ _ _ hc,
            evalPoly_polyMul _ _ _ _ _ _ hc, evalPoly_polyMul _ _ _ _ _ _ hc, hrho] at hid
        simp only [SNat.toReal, Nat.cast_ofNat, Nat.cast_one] at hid
        rw [hDV_eq]; linarith

/-- Main Pillar 2 Theorem: Forward invariance, zero pole-slipping, and explicit exponential
convergence for the 3-mode hybrid circular current-saturated GFM inverter. -/
theorem p2_hybrid_sat_roa_exp_stable {θ ω : ℝ → ℝ} (hsol : SatGFMSol θ ω)
    (hθ0 : |θ 0| < Real.pi) (hV0 : V2 (θ 0) (ω 0) ≤ 19 / 20) :
    (∀ t ≥ 0, V2 (θ t) (ω t) ≤ 19 / 20) ∧
    (∀ t ≥ 0, |θ t| < Real.pi) ∧
    (∀ t ≥ 0, V2 (θ t) (ω t) ≤ V2 (θ 0) (ω 0) * Real.exp (-alpha2 * t)) ∧
    (∀ t ≥ 0, θ t ^ 2 + (ω t / 10) ^ 2 ≤ 20000 * V2 (θ 0) (ω 0) * Real.exp (-alpha2 * t)) := by
  let V : ℝ → ℝ := fun t => V2 (θ t) (ω t)
  let Vdot : ℝ → ℝ := fun t => deriv V t
  have hd : ∀ t ≥ 0, HasDerivAt V (Vdot t) t := fun t ht => by
    rcases p2_V2_deriv_and_decay hsol t ht with ⟨d, hd, _⟩
    have heq : Vdot t = d := hd.deriv
    rwa [heq]
  have hdec : ∀ t ≥ 0, V t ≤ 19 / 20 → Vdot t ≤ -alpha2 * V t := fun t ht hle => by
    rcases p2_V2_deriv_and_decay hsol t ht with ⟨d, hd, hdk⟩
    have heq : Vdot t = d := hd.deriv
    rw [heq]
    exact hdk hle
  have hinv := lyapunov_forward_invariant (by norm_num : (0 : ℝ) < 19 / 20) alpha2_pos hd hdec hV0
  have hexp := lyapunov_exp_decay (by norm_num : (0 : ℝ) < 19 / 20) alpha2_pos hd hdec hV0
  have hnopole : ∀ t ≥ 0, |θ t| < Real.pi :=
    no_pole_slipping (fun t ht => (hsol.deriv_θ t ht).continuousAt) hinv
      (fun t _ hpi => p2_V2_wall hpi (ω t)) hθ0
  refine ⟨hinv, hnopole, hexp, fun t ht => ?_⟩
  have hlow := p2_V2_lower (θ t) (ω t)
  have hhalf : |θ t / 2| ≤ Real.pi := by
    have h1 := le_of_lt (hnopole t ht)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.pi_pos]
  have hcos := one_sub_cos_ge_sq_div_five hhalf
  have hdec_t := hexp t ht
  nlinarith

end GFMGrid
