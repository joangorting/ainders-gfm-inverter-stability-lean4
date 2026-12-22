/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Challenge: Certified Transient Stability (RoA Expansion & Critical Clearing Time) for 100% Grid-Forming Inverter Power Grids

Defines three exact transcendental nonlinear ODE models of 100% grid-forming (GFM) inverter power
grids with illustrative exact-rational Bornholm/North Sea-class per-unit parameters:
1. Single-GFM-to-Infinite-Bus (SMIB) Virtual Synchronous Machine (VSM) swing system (`SingleGFMSol`),
2. Single-GFM-to-Infinite-Bus (SMIB) 3-mode circular current-saturated GFM inverter (`SatGFMSol`),
3. Irreducible 3D coupled 2-bus unequal-damping 100% GFM network (`TwoBusGFMSol`, lossless, no current limiting),

together with the bolted 3-phase fault ODE (`FaultSol`) and Classical/Network Energy Function
stability wells (`CEF_RoA_1`, `CEF_RoA_2`, `NEF_RoA_3`), and states three purely physical transient
stability theorems (Region of Attraction Lebesgue-volume expansion and Critical Clearing Time
certification) with zero reference to polynomial or sum-of-squares proof artifacts.
-/

@[expose] public section

namespace GFMGrid

open Set MeasureTheory
open scoped ENNReal

/-! ### Pillar 1: Single Grid-Forming (GFM) Virtual Synchronous Machine (VSM) Swing Dynamics -/

/-- Nominal equilibrium load angle `δ₀ = arcsin(3/5)` (`sin δ₀ = 3/5`, `cos δ₀ = 4/5`). -/
noncomputable def delta0_p1 : ℝ := Real.arcsin (3 / 5)

/-- Exact transcendental Single-GFM-to-Infinite-Bus (SMIB) VSM swing ODE solution on `[0, ∞)`
(lossless line, stiff infinite bus): `M = 2/125`, `D = 9/50`, `P_max = 4/3`, `P_m = 4/5`, relative angle `θ = δ - δ₀`. -/
structure SingleGFMSol (θ ω : ℝ → ℝ) : Prop where
  deriv_θ : ∀ t ≥ 0, HasDerivAt θ (ω t) t
  deriv_ω : ∀ t ≥ 0,
    HasDerivAt ω ((4 / 5 - (9 / 50) * ω t - (4 / 3) * Real.sin (delta0_p1 + θ t)) / (2 / 125)) t

/-! ### Pillar 2: 3-Mode Circular Current-Saturated GFM Inverter Dynamics -/

/-- Nominal equilibrium load angle `δ₀ = 2 arcsin(7/25)` (`sin(δ₀/2) = 7/25`, `cos(δ₀/2) = 24/25`). -/
noncomputable def delta0_p2 : ℝ := 2 * Real.arcsin (7 / 25)

/-- Exact circular current-limited electrical power characteristic (`X = 3/4`, `I_max = 6/5`,
switching continuously at `|sin(δ/2)| = 9/20`, globally Lipschitz with zero Filippov discontinuity). -/
noncomputable def PeSat (δ : ℝ) : ℝ :=
  let sh := Real.sin (δ / 2)
  let ch := Real.cos (δ / 2)
  if |sh| ≤ 9 / 20 then (8 / 3) * sh * ch
  else if 9 / 20 < sh then (6 / 5) * ch
  else -(6 / 5) * ch

/-- Exact transcendental Single-GFM-to-Infinite-Bus (SMIB) 3-mode circular current-saturated GFM ODE
solution on `[0, ∞)` (lossless line, stiff infinite bus): `M = 2/125`, `D = 9/50`, `P_m = 448/625`, `X = 3/4`, `I_max = 6/5`. -/
structure SatGFMSol (θ ω : ℝ → ℝ) : Prop where
  deriv_θ : ∀ t ≥ 0, HasDerivAt θ (ω t) t
  deriv_ω : ∀ t ≥ 0,
    HasDerivAt ω ((448 / 625 - (9 / 50) * ω t - PeSat (delta0_p2 + θ t)) / (2 / 125)) t

/-! ### Pillar 3: Irreducible 3D Coupled 2-Bus Unequal-Damping 100% GFM Network -/

/-- Exact transcendental 3D coupled 2-bus unequal-damping 100% GFM network ODE solution
(lossless tie-line `P₁₂ = 4/3`, no current limiting):
Bus 1 (Sending / Offshore Wind GFM cluster, exporting `+4/5` p.u.): `M₁ = 1/50`, `D₁ = 3/10` (`D₁/M₁ = 15`), `P_m1 = 4/5`;
Bus 2 (Receiving / HVDC-GFM export station, absorbing `-4/5` p.u.): `M₂ = 1/100`, `D₂ = 1/20` (`D₂/M₂ = 5`), `P_m2 = -4/5`;
relative angle `θ = δ₁ - δ₂ - δ₀`. -/
structure TwoBusGFMSol (θ ω1 ω2 : ℝ → ℝ) : Prop where
  deriv_θ : ∀ t ≥ 0, HasDerivAt θ (ω1 t - ω2 t) t
  deriv_ω1 : ∀ t ≥ 0,
    HasDerivAt ω1 ((4 / 5 - (3 / 10) * ω1 t - (4 / 3) * Real.sin (delta0_p1 + θ t)) / (1 / 50)) t
  deriv_ω2 : ∀ t ≥ 0,
    HasDerivAt ω2 ((-(4 / 5) - (1 / 20) * ω2 t + (4 / 3) * Real.sin (delta0_p1 + θ t)) / (1 / 100)) t

/-! ### Bolted 3-Phase Fault Dynamics (`P_e = 0`) -/

/-- Bolted 3-phase fault ODE specification on `[0, T]` starting from nominal equilibrium `(0, 0)`. -/
structure FaultSol (M D Pm T : ℝ) (θ ω : ℝ → ℝ) : Prop where
  init_θ : θ 0 = 0
  init_ω : ω 0 = 0
  deriv_θ : ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t
  deriv_ω : ∀ t ∈ Icc 0 T, HasDerivAt ω ((Pm - D * ω t) / M) t

/-! ### Classical Energy Functions (CEF / NEF) & Their Stability Wells -/

/-- Classical Energy Function `E₁(θ, ω) = ½ M ω² + P_max (cos δ₀ - cos(δ₀ + θ)) - P_m θ`. -/
noncomputable def E1_cef (θ ω : ℝ) : ℝ :=
  (1 / 2) * (2 / 125) * ω ^ 2 + (4 / 3) * (4 / 5 - Real.cos (delta0_p1 + θ)) - (4 / 5) * θ

/-- Critical UEP Energy `E₁(π - 2 δ₀, 0)` at the unstable equilibrium point `δ_u = π - δ₀`. -/
noncomputable def E1_crit : ℝ := E1_cef (Real.pi - 2 * delta0_p1) 0

/-- Pillar 1 Classical Energy Function (CEF) stability well inside `|θ| < π` bounded by the UEP `θ = π - 2 δ₀`. -/
def CEF_RoA_1 : Set (ℝ × ℝ) :=
  {p | |p.1| < Real.pi ∧ p.1 ≤ Real.pi - 2 * delta0_p1 ∧ E1_cef p.1 p.2 ≤ E1_crit}

/-- Current-saturation onset angle `δ_sat = 2 arcsin(9/20)` and saturated UEP `δ_su = 2 arccos(224/375)`. -/
noncomputable def delta_sat : ℝ := 2 * Real.arcsin (9 / 20)
noncomputable def delta_su : ℝ := 2 * Real.arccos (224 / 375)

/-- Exact potential antiderivative `Φ_sat(δ) = ∫_{δ₀}^{δ} (PeSat(s) - 448/625) ds` for `δ ≥ δ_sat`. -/
noncomputable def Phi_sat_pos (δ : ℝ) : ℝ :=
  (4 / 3) * (527 / 625 - 119 / 200) - (448 / 625) * (delta_sat - delta0_p2) +
  (12 / 5) * (Real.sin (δ / 2) - 9 / 20) - (448 / 625) * (δ - delta_sat)

/-- Saturated Classical Energy Function for `δ = δ₀ + θ ≥ δ_sat`. -/
noncomputable def E2_sat_cef (θ ω : ℝ) : ℝ :=
  (1 / 2) * (2 / 125) * ω ^ 2 + Phi_sat_pos (delta0_p2 + θ)

/-- Critical Saturated UEP Energy `E2_sat_crit = Φ_sat(δ_su)`. -/
noncomputable def E2_sat_crit : ℝ := Phi_sat_pos delta_su

/-- Exact piecewise Huber-type potential term for the 3-mode circular current-saturated GFM inverter. -/
noncomputable def huberSat (s : ℝ) : ℝ :=
  if s ≤ 9 / 20 then (8 / 3) * s ^ 2 else (8 / 3) * (9 / 20) ^ 2 + (12 / 5) * (s - 9 / 20)

/-- Global 3-mode Saturated Classical Energy Function `E2_sat_cef_global(θ, ω) = ½ M ω² + Φ_sat(δ₀ + θ)`. -/
noncomputable def E2_sat_cef_global (θ ω : ℝ) : ℝ :=
  (1 / 2) * (2 / 125) * ω ^ 2 +
    huberSat |Real.sin ((delta0_p2 + θ) / 2)| - (8 / 3) * (7 / 25) ^ 2 - (448 / 625) * θ

/-- Pillar 2 Saturated Classical Energy Function stability well bounded by the saturated UEP `δ_su`. -/
def CEF_RoA_2 : Set (ℝ × ℝ) :=
  {p | |p.1| < Real.pi ∧ p.1 ≤ delta_su - delta0_p2 ∧ E2_sat_cef_global p.1 p.2 ≤ E2_sat_crit}

/-- Pillar 3 Classical Network Energy Function (NEF) `½ M₁ ω₁² + ½ M₂ ω₂² + Φ₁(θ)` for the 2-bus network. -/
noncomputable def E3_nef (θ ω1 ω2 : ℝ) : ℝ :=
  (1 / 2) * (1 / 50) * ω1 ^ 2 + (1 / 2) * (1 / 100) * ω2 ^ 2 +
    (4 / 3) * (4 / 5 - Real.cos (delta0_p1 + θ)) - (4 / 5) * θ

/-- Pillar 3 Classical Network Energy Function (NEF) 3D stability well bounded by the UEP `θ = π - 2 δ₀`. -/
def NEF_RoA_3 : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < Real.pi ∧ p.1 ≤ Real.pi - 2 * delta0_p1 ∧ E3_nef p.1 p.2.1 p.2.2 ≤ E1_crit}

/-- **Pillar 1 (Single-GFM VSM Swing System): Certified RoA Expansion & 430 ms CCT.**
There exists a forward-invariant, uniformly exponentially convergent Region of Attraction (qualitative rate `α > 0`) `S ⊆ ℝ × ℝ`
within the single-period strip `|θ| < π` (with global ODE solution existence, zero pole-slipping,
and uniform exponential decay) whose Lebesgue area strictly exceeds:
- `3×` the Classical Energy Function (CEF) well even inside the physical frequency band `|ω| ≤ 5π` rad/s (±2.5 Hz),
- `4×` the CEF well on the full strip `|θ| < π`,
and which certifies bolted 3-phase fault survival for EVERY clearing time `t_cl ∈ [0, 43/100]` (`430 ms`),
whereas the CEF strictly fails at `t_cl = 3/8 s` (`375 ms`). -/
theorem single_gfm_roa_and_cct :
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
  sorry

/-- **Pillar 2 (3-Mode Circular Current-Saturated GFM Inverter): Certified RoA Expansion & 328 ms CCT.**
There exists a forward-invariant, uniformly exponentially convergent Region of Attraction (qualitative rate `α > 0`) `S ⊆ ℝ × ℝ`
for the 3-mode circular current-limited GFM ODE `SatGFMSol` whose Lebesgue area strictly exceeds
`5×` the Saturated Classical Energy Function well even inside `|ω| ≤ 5π` rad/s (±2.5 Hz), and which
certifies bolted 3-phase fault survival for EVERY clearing time `t_cl ∈ [0, 41/125]` (`328 ms`),
whereas the Saturated CEF strictly fails at `t_cl = 47/200 s` (`235 ms`, `+93 ms` / `+39.6%` gain). -/
theorem hybrid_sat_gfm_roa_and_cct :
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
  sorry

/-- **Pillar 3 (Irreducible 3D Coupled 2-Bus Unequal-Damping 100% GFM Network): 3D RoA Expansion.**
There exists a forward-invariant, uniformly exponentially convergent 3D Region of Attraction (qualitative rate `α > 0`)
`S ⊆ ℝ × ℝ × ℝ` for the coupled 2-bus unequal-damping GFM ODE `TwoBusGFMSol` (`D₁/M₁ = 15 ≠ D₂/M₂ = 5`)
with global solution existence, zero pole-slipping, and uniform 3D exponential convergence, whose
3D Lebesgue volume strictly exceeds `4×` the Classical Network Energy Function (NEF) stability well. -/
theorem twobus_3d_gfm_roa_expansion :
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
  sorry

end GFMGrid
