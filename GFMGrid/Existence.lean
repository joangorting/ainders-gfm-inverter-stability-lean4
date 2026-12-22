/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.Pillar1
public import GFMGrid.Pillar2
public import GFMGrid.Pillar3
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Global ODE Solution Existence (Non-Vacuousness Guarantee for All Three Pillars)

Proves `exists_global_ode_solution`: any globally Lipschitz autonomous vector field `f : E → E`
on a complete normed space `E` admits a global solution `α : ℝ → E` satisfying
`α 0 = x₀` and `∀ t ≥ 0, HasDerivAt α (f (α t)) t` (in fact on `[-δ, ∞)` so `HasDerivAt` holds
even at `t = 0`).

Instantiates this for:
1. `exists_SingleGFMSol` (Pillar 1: Single-GFM VSM),
2. `exists_SatGFMSol` (Pillar 2: 3-Mode Circular Current-Saturated GFM),
3. `exists_TwoBusGFMSol` (Pillar 3: Irreducible 3D 2-Bus Unequal-Damping GFM Network),
guaranteeing that none of our stability or CCT theorems are vacuously true.
-/

@[expose] public section

namespace GFMGrid

open Set Metric NNReal ODE

section GlobalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Single uniform-length Picard-Lindelöf step on `[t0 - δ, t0 + δ]` for any globally Lipschitz `f`. -/
private lemma local_step_exists {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    (t0 : ℝ) (x0 : E) :
    let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
    ∃ α : ℝ → E, α t0 = x0 ∧
      ∀ t ∈ Icc (t0 - δ) (t0 + δ),
        HasDerivWithinAt α (f (α t)) (Icc (t0 - δ) (t0 + δ)) t := by
  intro δ
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    positivity
  set a_r : ℝ := 2 * δ * (‖f x0‖ + 1)
  have ha_nn : 0 ≤ a_r := by positivity
  set a : ℝ≥0 := ⟨a_r, ha_nn⟩
  set L_r : ℝ := ‖f x0‖ + 1 + (K : ℝ) * a_r
  have hL_nn : 0 ≤ L_r := by positivity
  set L : ℝ≥0 := ⟨L_r, hL_nn⟩
  have ht0_mem : t0 ∈ Icc (t0 - δ) (t0 + δ) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun _ => f) ⟨t0, ht0_mem⟩ x0 a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _
      exact hf.lipschitzOnWith
    · intro _ _
      exact continuousOn_const
    · intro _ _ x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have h1 : ‖f x - f x0‖ ≤ (K : ℝ) * ‖x - x0‖ := by
        simpa [dist_eq_norm] using hf.dist_le_mul x x0
      have h2 : ‖f x‖ ≤ ‖f x0‖ + ‖f x - f x0‖ := by
        calc ‖f x‖ = ‖f x0 + (f x - f x0)‖ := by abel_nf
          _ ≤ ‖f x0‖ + ‖f x - f x0‖ := norm_add_le _ _
      have h3 : (K : ℝ) * ‖x - x0‖ ≤ (K : ℝ) * a_r :=
        mul_le_mul_of_nonneg_left hx K.coe_nonneg
      change ‖f x‖ ≤ L_r
      linarith
    · have hmax : max (t0 + δ - t0) (t0 - (t0 - δ)) = δ := by
        have h1 : t0 + δ - t0 = δ := by ring
        have h2 : t0 - (t0 - δ) = δ := by ring
        rw [h1, h2, max_self]
      rw [hmax]
      simp only [NNReal.coe_zero, sub_zero]
      change L_r * δ ≤ a_r
      have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
        change (K : ℝ) * (1 / (2 * ((K : ℝ) + 1))) ≤ 1 / 2
        have hpos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
        rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hmul : (K : ℝ) * a_r * δ ≤ a_r / 2 := by
        have : (K : ℝ) * a_r * δ = ((K : ℝ) * δ) * a_r := by ring
        rw [this]
        nlinarith
      change (‖f x0‖ + 1 + (K : ℝ) * a_r) * δ ≤ a_r
      have : (‖f x0‖ + 1) * δ = a_r / 2 := by
        dsimp [a_r]; ring
      linarith
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Global ODE existence on `[0, ∞)` (with two-sided `HasDerivAt` at every `t ≥ 0`, including `t = 0`)
for any globally Lipschitz autonomous vector field `f : E → E`. -/
theorem exists_global_ode_solution {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) (x0 : E) :
    ∃ α : ℝ → E, α 0 = x0 ∧ ∀ t ≥ 0, HasDerivAt α (f (α t)) t := by
  classical
  let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    positivity
  -- Define step choice function `step t0 x` returning solution on `[t0 - δ, t0 + δ]`
  have hstep : ∀ (t0 : ℝ) (x : E),
      ∃ g : ℝ → E, g t0 = x ∧
        ∀ t ∈ Icc (t0 - δ) (t0 + δ), HasDerivWithinAt g (f (g t)) (Icc (t0 - δ) (t0 + δ)) t :=
    fun t0 x => local_step_exists hf t0 x
  choose step hstep_val hstep_deriv using hstep
  -- Build recursive sequence of states `xs n` at grid points `n * δ` and local solutions `gs n` on `[(n-1)*δ, (n+1)*δ]`
  let state : ℕ → E := Nat.rec x0 (fun n s => step (n * δ) s ((n + 1 : ℕ) * δ))
  let g (n : ℕ) : ℝ → E := step (n * δ) (state n)
  have hg_init : ∀ n : ℕ, g n (n * δ) = state n := fun n => hstep_val (n * δ) (state n)
  have hg_next : ∀ n : ℕ, g n ((n + 1 : ℕ) * δ) = state (n + 1) := fun _ => rfl
  have hg_deriv : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * δ - δ) ((n : ℝ) * δ + δ) →
      HasDerivWithinAt (g n) (f (g n t)) (Icc ((n : ℝ) * δ - δ) ((n : ℝ) * δ + δ)) t :=
    fun n t ht => hstep_deriv (n * δ) (state n) t ht
  -- Key overlap uniqueness: `g n` and `g (n + 1)` agree on `[n * δ, (n + 1) * δ]`!
  have hg_overlap : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ) →
      g n t = g (n + 1) t := by
    intro n t ht
    have hsub1 : Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ) ⊆ Icc ((n : ℝ) * δ - δ) ((n : ℝ) * δ + δ) := by
      intro s hs
      have hnp : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
      constructor <;> linarith [hs.1, hs.2]
    have hsub2 : Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ) ⊆ Icc (((n + 1 : ℕ) : ℝ) * δ - δ) (((n + 1 : ℕ) : ℝ) * δ + δ) := by
      intro s hs
      have hnp : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
      constructor <;> linarith [hs.1, hs.2]
    have hd1 : ∀ s ∈ Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ),
        HasDerivWithinAt (g n) (f (g n s)) (Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ)) s :=
      fun s hs => (hg_deriv n s (hsub1 hs)).mono hsub1
    have hd2 : ∀ s ∈ Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ),
        HasDerivWithinAt (g (n + 1)) (f (g (n + 1) s)) (Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ)) s :=
      fun s hs => (hg_deriv (n + 1) s (hsub2 hs)).mono hsub2
    have hlip : ∀ s ∈ Ioc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ), LipschitzOnWith K f univ :=
      fun _ _ => hf.lipschitzOnWith
    have hc1 : ContinuousOn (g n) (Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ)) :=
      fun s hs => (hd1 s hs).continuousWithinAt
    have hc2 : ContinuousOn (g (n + 1)) (Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ)) :=
      fun s hs => (hd2 s hs).continuousWithinAt
    have hIic1 : ∀ s ∈ Ioc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ),
        HasDerivWithinAt (g n) (f (g n s)) (Iic s) s := fun s hs => by
      have hnh : Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ) ∈ nhdsWithin s (Iic s) :=
        mem_nhdsWithin.mpr ⟨Ioi ((n : ℝ) * δ), isOpen_Ioi, hs.1,
          fun r hr => ⟨le_of_lt hr.1, le_trans hr.2 hs.2⟩⟩
      exact (hd1 s ⟨le_of_lt hs.1, hs.2⟩).mono_of_mem_nhdsWithin hnh
    have hIic2 : ∀ s ∈ Ioc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ),
        HasDerivWithinAt (g (n + 1)) (f (g (n + 1) s)) (Iic s) s := fun s hs => by
      have hnh : Icc ((n : ℝ) * δ) ((n + 1 : ℕ) * δ) ∈ nhdsWithin s (Iic s) :=
        mem_nhdsWithin.mpr ⟨Ioi ((n : ℝ) * δ), isOpen_Ioi, hs.1,
          fun r hr => ⟨le_of_lt hr.1, le_trans hr.2 hs.2⟩⟩
      exact (hd2 s ⟨le_of_lt hs.1, hs.2⟩).mono_of_mem_nhdsWithin hnh
    have heq_end : g n ((n + 1 : ℕ) * δ) = g (n + 1) ((n + 1 : ℕ) * δ) := by
      rw [hg_next n, hg_init (n + 1)]
    exact ODE_solution_unique_of_mem_Icc_left hlip hc1 hIic1 (fun _ _ => mem_univ _)
      hc2 hIic2 (fun _ _ => mem_univ _) heq_end ht
  -- Define global patched function `α t`:
  -- For `t < 0`, use `g 0 t`; for `t ≥ 0`, let `n = Nat.floor (t / δ)` and use `g n t`.
  let α : ℝ → E := fun t => if t < 0 then g 0 t else g (Nat.floor (t / δ)) t
  have hα_zero : α 0 = x0 := by
    simp only [α, lt_irrefl, ↓reduceIte, zero_div, Nat.floor_zero]
    simpa [state] using hg_init 0
  -- Show that on EVERY open interval `((n : ℝ) * δ - δ, (n : ℝ) * δ + δ)`, `α` coincides with `g n`!
  -- Combine segment solutions using uniqueness on overlapping endpoints
  --   if `t < 0`, `α t = g 0 t`;
  --   if `0 ≤ t < δ`, `0 ≤ t/δ < 1`, so `Nat.floor (t/δ) = 0`, so `α t = g 0 t`!
  -- For `n ≥ 1`, `t ∈ ((n - 1)*δ, (n + 1)*δ)`:
  --   if `(n - 1)*δ < t < n*δ`, `Nat.floor (t/δ) = n - 1`, and `g (n-1) t = g n t` by `hg_overlap (n-1)`!
  --   if `n*δ ≤ t < (n + 1)*δ`, `Nat.floor (t/δ) = n`, so `α t = g n t`!
  have hα_eq_gn : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo ((n : ℝ) * δ - δ) ((n : ℝ) * δ + δ) → α t = g n t := by
    intro n t ht
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add] at ht
      by_cases hneg : t < 0
      · simp [α, hneg]
      · push Not at hneg
        have hfl : Nat.floor (t / δ) = 0 := by
          rw [Nat.floor_eq_zero]
          exact (div_lt_one hδ_pos).mpr ht.2
        simp [α, not_lt_of_ge hneg, hfl]
    | succ m =>
      have hm_eq : ((m + 1 : ℕ) : ℝ) * δ - δ = (m : ℝ) * δ := by push_cast; ring
      have hmp_eq : ((m + 1 : ℕ) : ℝ) * δ + δ = ((m + 2 : ℕ) : ℝ) * δ := by push_cast; ring
      have ht_ge0 : 0 ≤ t := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
        linarith [ht.1]
      have hnotneg : ¬ t < 0 := not_lt_of_ge ht_ge0
      by_cases hlt : t < ((m + 1 : ℕ) : ℝ) * δ
      · have hfl : Nat.floor (t / δ) = m := by
          rw [Nat.floor_eq_iff (div_nonneg ht_ge0 (le_of_lt hδ_pos))]
          constructor
          · rw [le_div_iff₀ hδ_pos]; linarith [ht.1]
          · rw [div_lt_iff₀ hδ_pos]; push_cast at hlt ⊢; linarith
        simp only [α, hnotneg, ↓reduceIte, hfl]
        exact hg_overlap m t ⟨by linarith [ht.1], le_of_lt hlt⟩
      · push Not at hlt
        have hfl : Nat.floor (t / δ) = m + 1 := by
          rw [Nat.floor_eq_iff (div_nonneg ht_ge0 (le_of_lt hδ_pos))]
          constructor
          · rw [le_div_iff₀ hδ_pos]; exact hlt
          · rw [div_lt_iff₀ hδ_pos]; push_cast at ht ⊢; linarith [ht.2]
        simp only [α, hnotneg, ↓reduceIte, hfl]
  refine ⟨α, hα_zero, fun t ht => ?_⟩
  let n : ℕ := Nat.floor (t / δ)
  have hfl_le : (n : ℝ) * δ ≤ t := by
    have := Nat.floor_le (div_nonneg ht (le_of_lt hδ_pos))
    exact (le_div_iff₀ hδ_pos).mp this
  have hlt_fl : t < ((n : ℝ) + 1) * δ := by
    have := Nat.lt_floor_add_one (t / δ)
    exact (div_lt_iff₀ hδ_pos).mp this
  have ht_mem : t ∈ Ioo ((n : ℝ) * δ - δ) ((n : ℝ) * δ + δ) := ⟨by linarith, by linarith⟩
  have hnhds : Ioo ((n : ℝ) * δ - δ) ((n : ℝ) * δ + δ) ∈ nhds t := Ioo_mem_nhds ht_mem.1 ht_mem.2
  have hderiv_gn : HasDerivAt (g n) (f (g n t)) t := by
    have h1 := hg_deriv n t (Ioo_subset_Icc_self ht_mem)
    exact h1.hasDerivAt (Filter.mem_of_superset hnhds Ioo_subset_Icc_self)
  have hcongr : α =ᶠ[nhds t] g n :=
    Filter.eventually_of_mem hnhds (fun s hs => hα_eq_gn n s hs)
  have heq_t : α t = g n t := hα_eq_gn n t ht_mem
  rw [heq_t]
  exact hderiv_gn.congr_of_eventuallyEq hcongr

end GlobalExistence

/-! ### Instantiation for All Three GFM Inverter Pillars -/

/-- Pillar 1 global ODE existence: for every initial state `(θ₀, ω₀)`, there exists a global
`SingleGFMSol` on `[0, ∞)` with `(θ 0, ω 0) = (θ₀, ω₀)`. -/
theorem exists_SingleGFMSol (θ0 ω0 : ℝ) :
    ∃ θ ω : ℝ → ℝ, SingleGFMSol θ ω ∧ θ 0 = θ0 ∧ ω 0 = ω0 := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.2, (4 / 5 - (9 / 50) * p.2 - (4 / 3) * Real.sin (delta0_p1 + p.1)) / (2 / 125))
  have hlip : LipschitzWith 100 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Prod.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    have hsin : |Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)| ≤ |p.1 - q.1| := by
      have h1 := Real.lipschitzWith_sin.dist_le_mul (delta0_p1 + p.1) (delta0_p1 + q.1)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      have h2 : delta0_p1 + p.1 - (delta0_p1 + q.1) = p.1 - q.1 := by ring
      rwa [h2] at h1
    have h1 : |p.2 - q.2| ≤ 100 * max |p.1 - q.1| |p.2 - q.2| := by
      have := le_max_right |p.1 - q.1| |p.2 - q.2|
      linarith [abs_nonneg (p.2 - q.2)]
    have h2 : |(4 / 5 - (9 / 50) * p.2 - (4 / 3) * Real.sin (delta0_p1 + p.1)) / (2 / 125) -
        (4 / 5 - (9 / 50) * q.2 - (4 / 3) * Real.sin (delta0_p1 + q.1)) / (2 / 125)| ≤
        100 * max |p.1 - q.1| |p.2 - q.2| := by
      have hrew : (4 / 5 - (9 / 50) * p.2 - (4 / 3) * Real.sin (delta0_p1 + p.1)) / (2 / 125) -
          (4 / 5 - (9 / 50) * q.2 - (4 / 3) * Real.sin (delta0_p1 + q.1)) / (2 / 125) =
          -(45 / 4) * (p.2 - q.2) - (250 / 3) * (Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)) := by ring
      rw [hrew]
      have htri := abs_sub (-(45 / 4) * (p.2 - q.2)) ((250 / 3) * (Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 45 / 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 250 / 3)] at htri
      have hm1 := le_max_left |p.1 - q.1| |p.2 - q.2|
      have hm2 := le_max_right |p.1 - q.1| |p.2 - q.2|
      linarith
    exact max_le h1 h2
  rcases exists_global_ode_solution hlip (θ0, ω0) with ⟨α, hα0, hαd⟩
  refine ⟨fun t => (α t).1, fun t => (α t).2, ⟨?_, ?_⟩, congrArg Prod.fst hα0, congrArg Prod.snd hα0⟩
  · intro t ht; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hαd t ht)
  · intro t ht; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hαd t ht)

/-- `PeSat` is globally Lipschitz (with constant `2`), since both switching transitions at
`sin(δ/2) = ±9/20` are continuous (`(8/3)*(±9/20)*cos = ±(6/5)*cos`). -/
lemma lipschitzWith_PeSat : LipschitzWith 2 PeSat := by
  -- Express PeSat(δ) = (8/3) * max (-9/20) (min (9/20) (sin(δ/2))) * cos(δ/2)!
  -- Check that identity! That immediately proves Lipschitzness via `min`/`max`!
  have hclamp : ∀ δ : ℝ,
      PeSat δ = (8 / 3) * max (-(9 / 20)) (min (9 / 20) (Real.sin (δ / 2))) * Real.cos (δ / 2) := by
    intro δ
    unfold PeSat
    set sh := Real.sin (δ / 2)
    set ch := Real.cos (δ / 2)
    by_cases h1 : |sh| ≤ 9 / 20
    · rw [abs_le] at h1
      have hmin : min (9 / 20) sh = sh := min_eq_right h1.2
      have hmax : max (-(9 / 20)) sh = sh := max_eq_right h1.1
      simp only [abs_le.mpr h1, ↓reduceIte, hmin, hmax]
    · by_cases h2 : 9 / 20 < sh
      · have hmin : min (9 / 20) sh = 9 / 20 := min_eq_left (le_of_lt h2)
        have hmax : max (-(9 / 20)) (9 / 20) = (9 / 20 : ℝ) := max_eq_right (by norm_num)
        simp only [h1, h2, ↓reduceIte, hmin, hmax]
        ring
      · have h3 : sh < -(9 / 20) := by
          have habs : 9 / 20 < |sh| := lt_of_not_ge h1
          rcases le_or_gt 0 sh with hs | hs
          · rw [abs_of_nonneg hs] at habs; exact absurd habs h2
          · rw [abs_of_neg hs] at habs; linarith
        have hmin : min (9 / 20) sh = sh := min_eq_right (by linarith)
        have hmax : max (-(9 / 20)) sh = -(9 / 20) := max_eq_left (le_of_lt h3)
        simp only [h1, h2, ↓reduceIte, hmin, hmax]
        ring
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, hclamp x, hclamp y]
  set cx := max (-(9 / 20 : ℝ)) (min (9 / 20) (Real.sin (x / 2)))
  set cy := max (-(9 / 20 : ℝ)) (min (9 / 20) (Real.sin (y / 2)))
  have hcx_le : |cx| ≤ 9 / 20 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcy_le : |cy| ≤ 9 / 20 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hc_lip : |cx - cy| ≤ |x - y| / 2 := by
    have h1 : |cx - cy| ≤ |min (9 / 20 : ℝ) (Real.sin (x / 2)) - min (9 / 20) (Real.sin (y / 2))| := by
      simp only [cx, cy, max_comm (-(9 / 20 : ℝ))]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |min (9 / 20 : ℝ) (Real.sin (x / 2)) - min (9 / 20) (Real.sin (y / 2))| ≤
        |Real.sin (x / 2) - Real.sin (y / 2)| := by
      rcases le_total (9 / 20 : ℝ) (Real.sin (x / 2)) with hx | hx <;>
      rcases le_total (9 / 20 : ℝ) (Real.sin (y / 2)) with hy | hy
      · simp [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp [min_eq_right hx, min_eq_right hy]
    have h3 : |Real.sin (x / 2) - Real.sin (y / 2)| ≤ |x / 2 - y / 2| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x / 2) (y / 2)
    have h4 : |x / 2 - y / 2| = |x - y| / 2 := by
      have : x / 2 - y / 2 = (x - y) / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos_lip : |Real.cos (x / 2) - Real.cos (y / 2)| ≤ |x - y| / 2 := by
    have h3 : |Real.cos (x / 2) - Real.cos (y / 2)| ≤ |x / 2 - y / 2| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x / 2) (y / 2)
    have h4 : |x / 2 - y / 2| = |x - y| / 2 := by
      have : x / 2 - y / 2 = (x - y) / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos_le : |Real.cos (x / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hrew : (8 / 3) * cx * Real.cos (x / 2) - (8 / 3) * cy * Real.cos (y / 2) =
      (8 / 3) * ((cx - cy) * Real.cos (x / 2) + cy * (Real.cos (x / 2) - Real.cos (y / 2))) := by ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
  have htri := abs_add_le ((cx - cy) * Real.cos (x / 2)) (cy * (Real.cos (x / 2) - Real.cos (y / 2)))
  rw [abs_mul, abs_mul] at htri
  have hm1 : |cx - cy| * |Real.cos (x / 2)| ≤ (|x - y| / 2) * 1 :=
    mul_le_mul hc_lip hcos_le (abs_nonneg _) (by positivity)
  have hm2 : |cy| * |Real.cos (x / 2) - Real.cos (y / 2)| ≤ (9 / 20) * (|x - y| / 2) :=
    mul_le_mul hcy_le hcos_lip (abs_nonneg _) (by norm_num)
  have hcoe : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [hcoe]
  linarith [htri, hm1, hm2, abs_nonneg (x - y)]

/-- Pillar 2 global ODE existence: for every initial state `(θ₀, ω₀)`, there exists a global
`SatGFMSol` on `[0, ∞)` with `(θ 0, ω 0) = (θ₀, ω₀)`. -/
theorem exists_SatGFMSol (θ0 ω0 : ℝ) :
    ∃ θ ω : ℝ → ℝ, SatGFMSol θ ω ∧ θ 0 = θ0 ∧ ω 0 = ω0 := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.2, (448 / 625 - (9 / 50) * p.2 - PeSat (delta0_p2 + p.1)) / (2 / 125))
  have hlip : LipschitzWith 140 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Prod.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    have hpe : |PeSat (delta0_p2 + p.1) - PeSat (delta0_p2 + q.1)| ≤ 2 * |p.1 - q.1| := by
      have h1 := lipschitzWith_PeSat.dist_le_mul (delta0_p2 + p.1) (delta0_p2 + q.1)
      simp only [Real.dist_eq, NNReal.coe_ofNat] at h1
      have h2 : delta0_p2 + p.1 - (delta0_p2 + q.1) = p.1 - q.1 := by ring
      rwa [h2] at h1
    have h1 : |p.2 - q.2| ≤ 140 * max |p.1 - q.1| |p.2 - q.2| := by
      have := le_max_right |p.1 - q.1| |p.2 - q.2|
      linarith [abs_nonneg (p.2 - q.2)]
    have h2 : |(448 / 625 - (9 / 50) * p.2 - PeSat (delta0_p2 + p.1)) / (2 / 125) -
        (448 / 625 - (9 / 50) * q.2 - PeSat (delta0_p2 + q.1)) / (2 / 125)| ≤
        140 * max |p.1 - q.1| |p.2 - q.2| := by
      have hrew : (448 / 625 - (9 / 50) * p.2 - PeSat (delta0_p2 + p.1)) / (2 / 125) -
          (448 / 625 - (9 / 50) * q.2 - PeSat (delta0_p2 + q.1)) / (2 / 125) =
          -(45 / 4) * (p.2 - q.2) - (125 / 2) * (PeSat (delta0_p2 + p.1) - PeSat (delta0_p2 + q.1)) := by ring
      rw [hrew]
      have htri := abs_sub (-(45 / 4) * (p.2 - q.2)) ((125 / 2) * (PeSat (delta0_p2 + p.1) - PeSat (delta0_p2 + q.1)))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 45 / 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 125 / 2)] at htri
      have hm1 := le_max_left |p.1 - q.1| |p.2 - q.2|
      have hm2 := le_max_right |p.1 - q.1| |p.2 - q.2|
      linarith
    exact max_le h1 h2
  rcases exists_global_ode_solution hlip (θ0, ω0) with ⟨α, hα0, hαd⟩
  refine ⟨fun t => (α t).1, fun t => (α t).2, ⟨?_, ?_⟩, congrArg Prod.fst hα0, congrArg Prod.snd hα0⟩
  · intro t ht; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hαd t ht)
  · intro t ht; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hαd t ht)

/-- Pillar 3 global ODE existence: for every initial state `(θ₀, ω₁₀, ω₂₀)`, there exists a global
`TwoBusGFMSol` on `[0, ∞)` with `(θ 0, ω₁ 0, ω₂ 0) = (θ₀, ω₁₀, ω₂₀)`. -/
theorem exists_TwoBusGFMSol (θ0 ω10 ω20 : ℝ) :
    ∃ θ ω1 ω2 : ℝ → ℝ, TwoBusGFMSol θ ω1 ω2 ∧ θ 0 = θ0 ∧ ω1 0 = ω10 ∧ ω2 0 = ω20 := by
  let f : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
    (p.2.1 - p.2.2,
      ((4 / 5 - (3 / 10) * p.2.1 - (4 / 3) * Real.sin (delta0_p1 + p.1)) / (1 / 50),
       (-(4 / 5) - (1 / 20) * p.2.2 + (4 / 3) * Real.sin (delta0_p1 + p.1)) / (1 / 100)))
  have hlip : LipschitzWith 160 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Prod.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    set M := max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|)
    have hM1 : |p.1 - q.1| ≤ M := le_max_left _ _
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM1
    have hM2 : |p.2.1 - q.2.1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM3 : |p.2.2 - q.2.2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsin : |Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)| ≤ |p.1 - q.1| := by
      have h1 := Real.lipschitzWith_sin.dist_le_mul (delta0_p1 + p.1) (delta0_p1 + q.1)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      have h2 : delta0_p1 + p.1 - (delta0_p1 + q.1) = p.1 - q.1 := by ring
      rwa [h2] at h1
    have h1 : |(p.2.1 - p.2.2) - (q.2.1 - q.2.2)| ≤ 160 * M := by
      have : (p.2.1 - p.2.2) - (q.2.1 - q.2.2) = (p.2.1 - q.2.1) - (p.2.2 - q.2.2) := by ring
      rw [this]
      have := abs_sub (p.2.1 - q.2.1) (p.2.2 - q.2.2)
      linarith [abs_nonneg (p.1 - q.1)]
    have h2 : |(4 / 5 - (3 / 10) * p.2.1 - (4 / 3) * Real.sin (delta0_p1 + p.1)) / (1 / 50) -
        (4 / 5 - (3 / 10) * q.2.1 - (4 / 3) * Real.sin (delta0_p1 + q.1)) / (1 / 50)| ≤ 160 * M := by
      have hrew : (4 / 5 - (3 / 10) * p.2.1 - (4 / 3) * Real.sin (delta0_p1 + p.1)) / (1 / 50) -
          (4 / 5 - (3 / 10) * q.2.1 - (4 / 3) * Real.sin (delta0_p1 + q.1)) / (1 / 50) =
          -15 * (p.2.1 - q.2.1) - (200 / 3) * (Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)) := by ring
      rw [hrew]
      have htri := abs_sub (-15 * (p.2.1 - q.2.1)) ((200 / 3) * (Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15),
          abs_of_pos (by norm_num : (0 : ℝ) < 200 / 3)] at htri
      linarith [htri, hsin, hM1, hM2, hM0]
    have h3 : |(-(4 / 5) - (1 / 20) * p.2.2 + (4 / 3) * Real.sin (delta0_p1 + p.1)) / (1 / 100) -
        (-(4 / 5) - (1 / 20) * q.2.2 + (4 / 3) * Real.sin (delta0_p1 + q.1)) / (1 / 100)| ≤ 160 * M := by
      have hrew : (-(4 / 5) - (1 / 20) * p.2.2 + (4 / 3) * Real.sin (delta0_p1 + p.1)) / (1 / 100) -
          (-(4 / 5) - (1 / 20) * q.2.2 + (4 / 3) * Real.sin (delta0_p1 + q.1)) / (1 / 100) =
          -5 * (p.2.2 - q.2.2) + (400 / 3) * (Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)) := by ring
      rw [hrew]
      have htri := abs_add_le (-5 * (p.2.2 - q.2.2)) ((400 / 3) * (Real.sin (delta0_p1 + p.1) - Real.sin (delta0_p1 + q.1)))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5),
          abs_of_pos (by norm_num : (0 : ℝ) < 400 / 3)] at htri
      linarith [htri, hsin, hM1, hM3, hM0]
    exact max_le h1 (max_le h2 h3)
  rcases exists_global_ode_solution hlip (θ0, (ω10, ω20)) with ⟨α, hα0, hαd⟩
  refine ⟨fun t => (α t).1, fun t => (α t).2.1, fun t => (α t).2.2, ⟨?_, ?_, ?_⟩,
    congrArg Prod.fst hα0, congrArg (fun p => p.2.1) hα0, congrArg (fun p => p.2.2) hα0⟩
  · intro t ht
    exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hαd t ht)
  · intro t ht
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hαd t ht))
  · intro t ht
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hαd t ht))

end GFMGrid
