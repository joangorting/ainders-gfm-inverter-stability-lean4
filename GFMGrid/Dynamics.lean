/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# General Exact Lyapunov Invariance, Exponential Stability, and No-Pole-Slipping Theorems

Proves four reusable, completely elementary ODE stability theorems on `[0, ∞)` using only
Mathlib `HasDerivAt`, `antitoneOn_of_deriv_nonpos`, and the Intermediate Value Theorem —
requiring zero LaSalle invariance principle and zero Taylor approximation.
-/

@[expose] public section

namespace GFMGrid

open Set Filter

/-- If `V` is differentiable on `[0, ∞)`, `V 0 ≤ c` (`0 < c`), and whenever `V t ≤ c` we have
`Vdot t ≤ -α * V t` (`0 < α`), then `V t ≤ c` for all `t ≥ 0`. -/
theorem lyapunov_forward_invariant {V Vdot : ℝ → ℝ} {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hderiv : ∀ t ≥ 0, HasDerivAt V (Vdot t) t)
    (hdec : ∀ t ≥ 0, V t ≤ c → Vdot t ≤ -α * V t)
    (h0 : V 0 ≤ c) :
    ∀ t ≥ 0, V t ≤ c := by
  intro T hT
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := {t | 0 ≤ t ∧ t ≤ T ∧ V t ≤ c}
  have hS_ne : S.Nonempty := ⟨0, le_refl 0, hT, h0⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht => ht.2.1⟩
  let t0 := sSup S
  have ht0_ge0 : 0 ≤ t0 := le_csSup hS_bdd ⟨le_refl 0, hT, h0⟩
  have ht0_leT : t0 ≤ T := csSup_le hS_ne (fun _ ht => ht.2.1)
  have hcont : ContinuousOn V (Icc 0 T) := fun t ht =>
    (hderiv t ht.1).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := by
    have h1 : S = Icc 0 T ∩ {t | V t ≤ c} := by
      ext t; simp [S, and_assoc]
    rw [h1]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht0_mem : t0 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hVt0_le : V t0 ≤ c := ht0_mem.2.2
  have ht0_ltT : t0 < T := by
    rcases eq_or_lt_of_le ht0_leT with heq | hlt
    · rw [heq] at hVt0_le; linarith
    · exact hlt
  have hgt_right : ∀ t, t0 < t → t ≤ T → c < V t := by
    intro t ht1 ht2
    by_contra hle
    push Not at hle
    have : t ≤ t0 := le_csSup hS_bdd ⟨by linarith, ht2, hle⟩
    linarith
  have hVt0_ge : c ≤ V t0 := by
    by_contra hlt
    push Not at hlt
    have hcont_t0 : ContinuousAt V t0 := (hderiv t0 ht0_ge0).continuousAt
    have hev : ∀ᶠ t in nhds t0, V t < c := hcont_t0.eventually (gt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    let t1 := min T (t0 + δ / 2)
    have ht1_gt : t0 < t1 := lt_min ht0_ltT (by linarith)
    have ht1_le : t1 ≤ T := min_le_left _ _
    have hdist : dist t1 t0 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : t1 ≤ t0 + δ / 2 := min_le_right _ _
      linarith
    have h1 := hball hdist
    have h2 := hgt_right t1 ht1_gt ht1_le
    linarith
  have hVt0_eq : V t0 = c := le_antisymm hVt0_le hVt0_ge
  have hVdot_neg : Vdot t0 < 0 := by
    have := hdec t0 ht0_ge0 hVt0_le
    rw [hVt0_eq] at this
    nlinarith
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hderiv t0 ht0_ge0))
  have hev_neg : ∀ᶠ t in nhdsWithin t0 {t0}ᶜ, slope V t0 t < 0 :=
    hslope.eventually (gt_mem_nhds hVdot_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  rcases hev_neg with ⟨δ, hδ, hball⟩
  let t1 := min T (t0 + δ / 2)
  have ht1_gt : t0 < t1 := lt_min ht0_ltT (by linarith)
  have ht1_le : t1 ≤ T := min_le_left _ _
  have hdist : dist t1 t0 < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have : t1 ≤ t0 + δ / 2 := min_le_right _ _
    linarith
  have hsl : slope V t0 t1 < 0 := hball hdist (ne_of_gt ht1_gt)
  rw [slope_def_field, div_lt_iff₀ (by linarith : 0 < t1 - t0)] at hsl
  have hgt1 := hgt_right t1 ht1_gt ht1_le
  linarith

/-- Explicit exponential decay `V t ≤ V 0 * exp (-α * t)` for all `t ≥ 0`. -/
theorem lyapunov_exp_decay {V Vdot : ℝ → ℝ} {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hderiv : ∀ t ≥ 0, HasDerivAt V (Vdot t) t)
    (hdec : ∀ t ≥ 0, V t ≤ c → Vdot t ≤ -α * V t)
    (h0 : V 0 ≤ c) :
    ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-α * t) := by
  have hinv := lyapunov_forward_invariant hc hα hderiv hdec h0
  let g : ℝ → ℝ := fun t => Real.exp (α * t) * V t
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (α * t) * (Vdot t + α * V t)) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      have hlin : HasDerivAt (fun s => α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      simpa [mul_comm] using hlin.exp
    have hmul := he.mul (hderiv t ht)
    convert hmul using 1
    ring
  have hg_anti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hg_deriv t ht0).deriv]
      have hd := hdec t ht0 (hinv t ht0)
      have hexp : 0 ≤ Real.exp (α * t) := le_of_lt (Real.exp_pos _)
      nlinarith
  intro t ht
  have hle : g t ≤ g 0 := hg_anti (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht) ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
  have hpos : 0 < Real.exp (α * t) := Real.exp_pos _
  have h1 : V t ≤ V 0 / Real.exp (α * t) := (le_div_iff₀' hpos).mpr hle
  rw [div_eq_mul_inv, ← Real.exp_neg] at h1
  simpa [neg_mul] using h1

/-- No-pole-slipping: if `|θ 0| < π`, `V t ≤ c` for all `t ≥ 0`, and `|θ t| = π → c < V t`,
then `|θ t| < π` for all `t ≥ 0`. -/
theorem no_pole_slipping {θ V : ℝ → ℝ} {c : ℝ}
    (hθ_cont : ∀ t ≥ 0, ContinuousAt θ t)
    (hinv : ∀ t ≥ 0, V t ≤ c)
    (hwall : ∀ t ≥ 0, |θ t| = Real.pi → c < V t)
    (hθ0 : |θ 0| < Real.pi) :
    ∀ t ≥ 0, |θ t| < Real.pi := by
  intro T hT
  by_contra hge
  push Not at hge
  have habs_cont : ContinuousOn (fun s => |θ s|) (Icc 0 T) := fun s hs =>
    (hθ_cont s hs.1).abs.continuousWithinAt
  have hmem : Real.pi ∈ Icc |θ 0| |θ T| := ⟨le_of_lt hθ0, hge⟩
  rcases intermediate_value_Icc hT habs_cont hmem with ⟨t1, ht1_mem, ht1_eq⟩
  have h1 := hwall t1 ht1_mem.1 ht1_eq
  have h2 := hinv t1 ht1_mem.1
  linarith

/-- Quantitative lower bound `1 - cos θ ≥ (1 / 5) * θ^2` for `|θ| ≤ π`. -/
theorem one_sub_cos_ge_sq_div_five {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    θ ^ 2 / 5 ≤ 1 - Real.cos θ := by
  suffices hpos : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi → x ^ 2 / 5 ≤ 1 - Real.cos x by
    rcases le_total 0 θ with h | h
    · exact hpos θ h (by rwa [abs_of_nonneg h] at hθ)
    · have h1 := hpos (-θ) (by linarith) (by rwa [abs_of_nonpos h] at hθ)
      simpa [Real.cos_neg] using h1
  intro x hx0 hxpi
  have hu0 : 0 ≤ x / 2 := by linarith
  have hupi : x / 2 ≤ Real.pi / 2 := by linarith
  have hjordan : (2 / Real.pi) * (x / 2) ≤ Real.sin (x / 2) :=
    Real.mul_le_sin hu0 hupi
  have hsin_sq : ((2 / Real.pi) * (x / 2)) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    have hnonneg : 0 ≤ (2 / Real.pi) * (x / 2) := by positivity
    nlinarith
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    nlinarith
  rw [hcos]
  have hpi_lt : Real.pi < 315 / 100 := by
    have := Real.pi_lt_d2
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith
  have hfrac : x ^ 2 / 5 ≤ 2 * ((2 / Real.pi) * (x / 2)) ^ 2 := by
    have heq : 2 * ((2 / Real.pi) * (x / 2)) ^ 2 = 2 * x ^ 2 / Real.pi ^ 2 := by
      field_simp
    rw [heq]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by positivity : (0 : ℝ) < Real.pi ^ 2)]
    nlinarith [sq_nonneg x]
  linarith

end GFMGrid
