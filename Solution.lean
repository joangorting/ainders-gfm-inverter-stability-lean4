/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.Defs
import GFMGrid.Main

/-!
# Solution: Lean 4.36.0 Verified Exact Rational-SOS Stability Certificates for 100% GFM Inverter Grids

Exposes the exact `Challenge.lean` physical definitions (via `GFMGrid.Defs`) and proves:
- `GFMGrid.single_gfm_roa_and_cct` (Pillar 1: `> 3×` physical / `> 4×` full RoA expansion, `430 ms` CCT vs CEF failure at `375 ms`)
- `GFMGrid.hybrid_sat_gfm_roa_and_cct` (Pillar 2: `> 5×` physical RoA expansion, `328 ms` saturated CCT vs Saturated CEF failure at `235 ms`)
- `GFMGrid.twobus_3d_gfm_roa_expansion` (Pillar 3: `> 4×` 3D Lebesgue volume expansion for irreducible coupled 2-bus unequal-damping 100% GFM network)

Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

@[expose] public section

namespace GFMGrid

open Set MeasureTheory
open scoped ENNReal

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
        E1_crit < E1_cef (θf (3 / 8)) (ωf (3 / 8))) :=
  single_gfm_roa_and_cct_proof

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
        E2_sat_crit < E2_sat_cef (θf (47 / 200)) (ωf (47 / 200))) :=
  hybrid_sat_gfm_roa_and_cct_proof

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
      (4 * volume NEF_RoA_3 < volume S) :=
  twobus_3d_gfm_roa_expansion_proof

end GFMGrid
