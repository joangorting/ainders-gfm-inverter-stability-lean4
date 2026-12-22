/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.Existence
public import GFMGrid.IntervalCert
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exact 3-Phase Fault Critical Clearing Time (CCT) Theorems & Classical Energy Failure Witnesses

1. `faultSol_unique`: Proves that any solution of the bolted 3-phase fault swing ODE
   `θ' = ω`, `M ω' = Pm - D ω`, `θ(0) = 0, ω(0) = 0` equals the exact closed-form trajectory
   `(faultTheta M D Pm, faultOmega M D Pm)`.
2. `p1_cct_430ms`: Certifies that for **every** 3-phase fault clearing time `t_cl ∈ [0, 43/100]`
   (`430 ms`), the Single-GFM VSM post-fault trajectory exists globally, stays inside `|θ(t)| < π`
   and `V₁ ≤ 96/100`, and converges exponentially to `(0, 0)`.
3. `p1_cef_fails_375ms`: Proves that the Classical Energy Function (CEF) strictly fails at
   `t = 3/8 s` (`375 ms`), establishing a kernel-verified `+55 ms` CCT margin over CEF.
4. `p2_sat_cct_328ms`: Certifies that for **every** clearing time `t_cl ∈ [0, 41/125]` (`328 ms`),
   the 3-mode circular current-saturated GFM post-fault trajectory exists globally, stays inside
   `|θ(t)| < π` and `V₂ ≤ 19/20`, and converges exponentially to `(0, 0)`.
5. `p2_sat_cef_fails_235ms`: Proves that the Saturated Classical Energy Function strictly fails at
   `t = 47/200 s` (`235 ms`), establishing a kernel-verified `+93 ms` (`+39.6%`) CCT margin over
   the classical saturated energy bound.
-/

@[expose] public section

namespace GFMGrid

open Set

/-! ### Exact Closed-Form Bolted 3-Phase Fault Trajectory & Uniqueness -/

/-- Exact bolted 3-phase fault frequency trajectory (`Pe = 0`, `θ(0) = ω(0) = 0`). -/
noncomputable def faultOmega (M D Pm t : ℝ) : ℝ :=
  (Pm / D) * (1 - Real.exp (-(D / M) * t))

/-- Exact bolted 3-phase fault angle trajectory (`Pe = 0`, `θ(0) = ω(0) = 0`). -/
noncomputable def faultTheta (M D Pm t : ℝ) : ℝ :=
  (Pm / D) * t - (Pm * M / D ^ 2) * (1 - Real.exp (-(D / M) * t))

lemma hasDerivAt_faultOmega {M D Pm : ℝ} (hM : M ≠ 0) (hD : D ≠ 0) (t : ℝ) :
    HasDerivAt (faultOmega M D Pm) ((Pm - D * faultOmega M D Pm t) / M) t := by
  have hlin : HasDerivAt (fun s => -(D / M) * s) (-(D / M)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(D / M))
  have hexp : HasDerivAt (fun s => Real.exp (-(D / M) * s)) (Real.exp (-(D / M) * t) * (-(D / M))) t :=
    hlin.exp
  have hsub : HasDerivAt (fun s => 1 - Real.exp (-(D / M) * s)) (0 - Real.exp (-(D / M) * t) * (-(D / M))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hmul : HasDerivAt (faultOmega M D Pm) ((Pm / D) * (0 - Real.exp (-(D / M) * t) * (-(D / M)))) t :=
    hsub.const_mul (Pm / D)
  convert hmul using 1
  unfold faultOmega
  field_simp
  ring

lemma hasDerivAt_faultTheta {M D Pm : ℝ} (hM : M ≠ 0) (hD : D ≠ 0) (t : ℝ) :
    HasDerivAt (faultTheta M D Pm) (faultOmega M D Pm t) t := by
  have h1 : HasDerivAt (fun s => (Pm / D) * s) (Pm / D) t := by
    simpa using (hasDerivAt_id t).const_mul (Pm / D)
  have hlin : HasDerivAt (fun s => -(D / M) * s) (-(D / M)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(D / M))
  have hs : HasDerivAt (fun s => 1 - Real.exp (-(D / M) * s)) (0 - Real.exp (-(D / M) * t) * (-(D / M))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hlin.exp
  have h2 : HasDerivAt (fun s => (Pm * M / D ^ 2) * (1 - Real.exp (-(D / M) * s)))
      ((Pm * M / D ^ 2) * (0 - Real.exp (-(D / M) * t) * (-(D / M)))) t :=
    hs.const_mul (Pm * M / D ^ 2)
  have hsub : HasDerivAt (faultTheta M D Pm) _ t := h1.sub h2
  convert hsub using 1
  unfold faultOmega
  field_simp
  ring

/-- Exact uniqueness of the bolted 3-phase fault trajectory on `[0, T]`. -/
theorem faultSol_unique {M D Pm T : ℝ} (hM : 0 < M) (hD : 0 < D) (hT : 0 ≤ T)
    {θ ω : ℝ → ℝ} (hf : FaultSol M D Pm T θ ω) :
    ∀ t ∈ Icc 0 T, θ t = faultTheta M D Pm t ∧ ω t = faultOmega M D Pm t := by
  have hMne : M ≠ 0 := ne_of_gt hM
  have hDne : D ≠ 0 := ne_of_gt hD
  let g : ℝ → ℝ := fun t => Real.exp ((D / M) * t) * (ω t - faultOmega M D Pm t)
  have hg_deriv : ∀ t ∈ Icc 0 T, HasDerivAt g 0 t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp ((D / M) * s)) (Real.exp ((D / M) * t) * (D / M)) t := by
      have hlin : HasDerivAt (fun s => (D / M) * s) (D / M) t := by
        simpa using (hasDerivAt_id t).const_mul (D / M)
      exact hlin.exp
    have hdiff : HasDerivAt (fun s => ω s - faultOmega M D Pm s)
        ((Pm - D * ω t) / M - (Pm - D * faultOmega M D Pm t) / M) t :=
      (hf.deriv_ω t ht).sub (hasDerivAt_faultOmega hMne hDne t)
    have hmul : HasDerivAt g _ t := he.mul hdiff
    convert hmul using 1
    field_simp
    ring
  have hg_mono : MonotoneOn g (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hg_deriv s (interior_subset hs)).deriv])
  have hg_anti : AntitoneOn g (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hg_deriv s (interior_subset hs)).deriv])
  have hg_const : ∀ t ∈ Icc 0 T, g t = g 0 := fun t ht =>
    le_antisymm (hg_anti ⟨le_refl 0, hT⟩ ht ht.1) (hg_mono ⟨le_refl 0, hT⟩ ht ht.1)
  have hω_eq : ∀ t ∈ Icc 0 T, ω t = faultOmega M D Pm t := by
    intro t ht
    have hgt := hg_const t ht
    have hg0 : g 0 = 0 := by simp [g, faultOmega, hf.init_ω]
    rw [hg0] at hgt
    have hexp_ne : Real.exp ((D / M) * t) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hsub0 : ω t - faultOmega M D Pm t = 0 := (mul_eq_zero.mp hgt).resolve_left hexp_ne
    linarith
  let h : ℝ → ℝ := fun t => θ t - faultTheta M D Pm t
  have hh_deriv : ∀ t ∈ Icc 0 T, HasDerivAt h 0 t := by
    intro t ht
    have hd := (hf.deriv_θ t ht).sub (hasDerivAt_faultTheta (Pm := Pm) hMne hDne t)
    rw [hω_eq t ht, sub_self] at hd
    exact hd
  have hh_mono : MonotoneOn h (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hh_deriv s (interior_subset hs)).deriv])
  have hh_anti : AntitoneOn h (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hh_deriv s (interior_subset hs)).deriv])
  have hh_const : ∀ t ∈ Icc 0 T, h t = h 0 := fun t ht =>
    le_antisymm (hh_anti ⟨le_refl 0, hT⟩ ht ht.1) (hh_mono ⟨le_refl 0, hT⟩ ht ht.1)
  intro t ht
  refine ⟨?_, hω_eq t ht⟩
  have hht := hh_const t ht
  have hh0 : h 0 = 0 := by simp [h, faultTheta, hf.init_θ]
  rw [hh0] at hht
  linarith

lemma faultOmega_monotone {M D Pm : ℝ} (hM : 0 < M) (hD : 0 < D) (hPm : 0 < Pm) :
    MonotoneOn (faultOmega M D Pm) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun t _ => (hasDerivAt_faultOmega (ne_of_gt hM) (ne_of_gt hD) t).continuousAt.continuousWithinAt
  · exact fun t _ => (hasDerivAt_faultOmega (ne_of_gt hM) (ne_of_gt hD) t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_faultOmega (ne_of_gt hM) (ne_of_gt hD) t).deriv]
    unfold faultOmega
    have hDne : D ≠ 0 := ne_of_gt hD
    have heq : (Pm - D * ((Pm / D) * (1 - Real.exp (-(D / M) * t)))) / M =
        (Pm / M) * Real.exp (-(D / M) * t) := by field_simp; ring
    rw [heq]
    positivity

lemma faultOmega_nonneg {M D Pm t : ℝ} (hM : 0 < M) (hD : 0 < D) (hPm : 0 < Pm) (ht : 0 ≤ t) :
    0 ≤ faultOmega M D Pm t := by
  have hmono := faultOmega_monotone hM hD hPm (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht) ht
  simpa [faultOmega] using hmono

lemma faultTheta_monotone {M D Pm : ℝ} (hM : 0 < M) (hD : 0 < D) (hPm : 0 < Pm) :
    MonotoneOn (faultTheta M D Pm) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun t _ => (hasDerivAt_faultTheta (ne_of_gt hM) (ne_of_gt hD) t).continuousAt.continuousWithinAt
  · exact fun t _ => (hasDerivAt_faultTheta (ne_of_gt hM) (ne_of_gt hD) t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_faultTheta (ne_of_gt hM) (ne_of_gt hD) t).deriv]
    exact faultOmega_nonneg hM hD hPm (interior_subset ht)

/-! ### Pillar 1 Certified 3-Phase Fault CCT (`430 ms = 43/100 s`, 86 × 5 ms intervals) -/

/-- Exact interval enclosure of `(faultTheta, faultOmega / 10)` for Pillar 1 on `[tLo/10^6, tHi/10^6]`. -/
def p1FaultIV (tLo tHi : Nat) : IV × IV :=
  let eAtLo := ivExpTight ⟨SNat.divFloor (SNat.m (Nat.mul 45 tLo)) 4, SNat.divCeil (SNat.m (Nat.mul 45 tLo)) 4⟩
  let eAtHi := ivExpTight ⟨SNat.divFloor (SNat.m (Nat.mul 45 tHi)) 4, SNat.divCeil (SNat.m (Nat.mul 45 tHi)) 4⟩
  let omLo := IV.sub (IV.const (SNat.p 1)) eAtLo
  let omHi := IV.sub (IV.const (SNat.p 1)) eAtHi
  let WLo := IV.scaleSNat (SNat.p 4) omLo
  let WHi := IV.scaleSNat (SNat.p 4) omHi
  let IW : IV := ⟨SNat.divFloor WLo.lo 9, SNat.divCeil WHi.hi 9⟩
  let thAtLo := IV.sub
    ⟨SNat.divFloor (SNat.p (Nat.mul 40 tLo)) 9, SNat.divCeil (SNat.p (Nat.mul 40 tLo)) 9⟩
    ⟨SNat.divFloor (IV.scaleSNat (SNat.p 32) omLo).lo 81, SNat.divCeil (IV.scaleSNat (SNat.p 32) omLo).hi 81⟩
  let thAtHi := IV.sub
    ⟨SNat.divFloor (SNat.p (Nat.mul 40 tHi)) 9, SNat.divCeil (SNat.p (Nat.mul 40 tHi)) 9⟩
    ⟨SNat.divFloor (IV.scaleSNat (SNat.p 32) omHi).lo 81, SNat.divCeil (IV.scaleSNat (SNat.p 32) omHi).hi 81⟩
  (⟨thAtLo.lo, thAtHi.hi⟩, IW)

def p1_dU : Poly := polyPartialU p1_V_int
def p1_dV : Poly := polyPartialV p1_V_int
def p1_dW1 : Poly := polyPartialW1 p1_V_int
def p1_dW2 : Poly := polyPartialW2 p1_V_int

def checkP1FaultSub (k : Nat) : Bool :=
  let tLo := Nat.mul k 5000
  let tHi := Nat.mul (Nat.add k 1) 5000
  let (Ith, IW) := p1FaultIV tLo tHi
  let (Iu, Ic) := ivSinCosTight Ith
  let Iv := IV.sub (IV.const (SNat.p 1)) Ic
  let vHi := evalPolyCenteredHi p1_V_int p1_dU p1_dV p1_dW1 p1_dW2 Iu Iv IW ⟨SNat.p 0, SNat.p 0⟩
  SNat.leBool (SNat.m 10000) Ith.lo &&
  SNat.leBool Ith.hi (SNat.p 3140000) &&
  SNat.leBool vHi (SNat.p 9600000000)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem p1_cct_grid_ok : (List.range 86).all checkP1FaultSub = true := by rfl

private lemma mem_p1FaultIV {tLo tHi : Nat} {t : ℝ}
    (htLo : (tLo : ℝ) / (IV_S : ℝ) ≤ t) (htHi : t ≤ (tHi : ℝ) / (IV_S : ℝ))
    (hHi_le : tHi ≤ 500000) :
    (p1FaultIV tLo tHi).1.mem (faultTheta (2 / 125) (9 / 50) (4 / 5) t) ∧
    (p1FaultIV tLo tHi).2.mem (faultOmega (2 / 125) (9 / 50) (4 / 5) t / 10) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hM : (0 : ℝ) < 2 / 125 := by norm_num
  have hD : (0 : ℝ) < 9 / 50 := by norm_num
  have hPm : (0 : ℝ) < 4 / 5 := by norm_num
  have hLo_nn : 0 ≤ (tLo : ℝ) / (IV_S : ℝ) := by positivity
  have hHi_nn : 0 ≤ (tHi : ℝ) / (IV_S : ℝ) := by positivity
  have ht_nn : 0 ≤ t := le_trans hLo_nn htLo
  -- Point enclosures at endpoints tLo and tHi
  have pt_enc : ∀ (n : Nat), n ≤ 500000 →
      let tn : ℝ := (n : ℝ) / (IV_S : ℝ)
      let eI := ivExpTight ⟨SNat.divFloor (SNat.m (Nat.mul 45 n)) 4, SNat.divCeil (SNat.m (Nat.mul 45 n)) 4⟩
      let omI := IV.sub (IV.const (SNat.p 1)) eI
      omI.mem (1 - Real.exp (-(45 / 4 * tn))) := by
    intro n hn
    set tn : ℝ := (n : ℝ) / (IV_S : ℝ)
    have hxn : (⟨SNat.divFloor (SNat.m (Nat.mul 45 n)) 4,
        SNat.divCeil (SNat.m (Nat.mul 45 n)) 4⟩ : IV).mem (-(45 / 4 * tn)) := by
      unfold IV.mem
      have hfl := SNat.divFloor_le (SNat.m (Nat.mul 45 n)) (by norm_num : 0 < 4)
      have hcl := SNat.le_divCeil (SNat.m (Nat.mul 45 n)) (by norm_num : 0 < 4)
      simp only [SNat.toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hfl hcl
      have heq : -(45 / 4 * tn) = (-(45 * (n : ℝ)) / 4) / (IV_S : ℝ) := by simp [tn]; ring
      rw [heq]
      exact ⟨div_le_div_of_nonneg_right hfl (le_of_lt hS), div_le_div_of_nonneg_right hcl (le_of_lt hS)⟩
    have hxb : |-(45 / 4 * tn)| ≤ 8 := by
      have hnR : (n : ℝ) ≤ 500000 := Nat.cast_le.mpr hn
      have htn0 : 0 ≤ tn := by positivity
      have htn_le : tn ≤ 1 / 2 := by
        simp only [tn]; rw [div_le_iff₀ hS]; norm_num [IV_S]; linarith
      rw [abs_of_nonpos (by nlinarith)]; linarith
    have he := mem_ivExpTight hxn hxb
    exact IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) he
  have hLo_le : tLo ≤ 500000 := by
    have : (tLo : ℝ) / (IV_S : ℝ) ≤ (tHi : ℝ) / (IV_S : ℝ) := le_trans htLo htHi
    have hlt : (tLo : ℝ) ≤ (tHi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    have : tLo ≤ tHi := Nat.cast_le.mp hlt
    omega
  have homLo := pt_enc tLo hLo_le
  have homHi := pt_enc tHi hHi_le
  -- Monotonicity of faultOmega and faultTheta
  have hw_lo := faultOmega_monotone hM hD hPm (mem_Ici.mpr hLo_nn) (mem_Ici.mpr ht_nn) htLo
  have hw_hi := faultOmega_monotone hM hD hPm (mem_Ici.mpr ht_nn) (mem_Ici.mpr hHi_nn) htHi
  have hth_lo := faultTheta_monotone hM hD hPm (mem_Ici.mpr hLo_nn) (mem_Ici.mpr ht_nn) htLo
  have hth_hi := faultTheta_monotone hM hD hPm (mem_Ici.mpr ht_nn) (mem_Ici.mpr hHi_nn) htHi
  have h_lam : (9 / 50 : ℝ) / (2 / 125) = 45 / 4 := by norm_num
  have h_w_eq : ∀ s : ℝ, faultOmega (2 / 125) (9 / 50) (4 / 5) s / 10 =
      (4 * (1 - Real.exp (-(45 / 4 * s)))) / 9 := fun s => by
    unfold faultOmega; rw [h_lam, neg_mul]; ring
  have h_th_eq : ∀ s : ℝ, faultTheta (2 / 125) (9 / 50) (4 / 5) s =
      (40 * s) / 9 - (32 * (1 - Real.exp (-(45 / 4 * s)))) / 81 := fun s => by
    unfold faultTheta; rw [h_lam, neg_mul]; ring
  -- Helper for div by nat on IV
  have mem_div : ∀ (I : IV) (x : ℝ) (d : Nat), 0 < d → I.mem x →
      (⟨SNat.divFloor I.lo d, SNat.divCeil I.hi d⟩ : IV).mem (x / (d : ℝ)) := fun I x d hd hx => by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hfl := SNat.divFloor_le I.lo hd
    have hcl := SNat.le_divCeil I.hi hd
    constructor
    · calc (SNat.divFloor I.lo d).toReal / IV_S ≤ (I.lo.toReal / d) / IV_S :=
            div_le_div_of_nonneg_right hfl (le_of_lt hS)
        _ = (I.lo.toReal / IV_S) / d := by ring
        _ ≤ x / d := div_le_div_of_nonneg_right hx.1 (le_of_lt hdR)
    · calc x / d ≤ (I.hi.toReal / IV_S) / d := div_le_div_of_nonneg_right hx.2 (le_of_lt hdR)
        _ = (I.hi.toReal / d) / IV_S := by ring
        _ ≤ (SNat.divCeil I.hi d).toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
  have pt_40 : ∀ (n : Nat),
      (⟨SNat.divFloor (SNat.p (Nat.mul 40 n)) 9, SNat.divCeil (SNat.p (Nat.mul 40 n)) 9⟩ : IV).mem
        (40 * ((n : ℝ) / (IV_S : ℝ)) / 9) := fun n => by
    have hfl := SNat.divFloor_le (SNat.p (Nat.mul 40 n)) (by norm_num : 0 < 9)
    have hcl := SNat.le_divCeil (SNat.p (Nat.mul 40 n)) (by norm_num : 0 < 9)
    simp only [SNat.toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hfl hcl
    unfold IV.mem
    have heq : 40 * ((n : ℝ) / (IV_S : ℝ)) / 9 = ((40 * (n : ℝ)) / 9) / (IV_S : ℝ) := by ring
    rw [heq]
    exact ⟨div_le_div_of_nonneg_right hfl (le_of_lt hS), div_le_div_of_nonneg_right hcl (le_of_lt hS)⟩
  constructor
  · -- Theta enclosure
    have h32_lo := mem_div _ _ 81 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 32) homLo)
    have h32_hi := mem_div _ _ 81 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 32) homHi)
    simp only [Nat.cast_ofNat] at h32_lo h32_hi
    have hsub_lo := IV.mem_sub (pt_40 tLo) h32_lo
    have hsub_hi := IV.mem_sub (pt_40 tHi) h32_hi
    rw [← h_th_eq ((tLo : ℝ) / IV_S)] at hsub_lo
    rw [← h_th_eq ((tHi : ℝ) / IV_S)] at hsub_hi
    exact ⟨le_trans hsub_lo.1 hth_lo, le_trans hth_hi hsub_hi.2⟩
  · -- W enclosure
    have h4_lo := mem_div _ _ 9 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 4) homLo)
    have h4_hi := mem_div _ _ 9 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 4) homHi)
    simp only [Nat.cast_ofNat] at h4_lo h4_hi
    rw [← h_w_eq ((tLo : ℝ) / IV_S)] at h4_lo
    rw [← h_w_eq ((tHi : ℝ) / IV_S)] at h4_hi
    exact ⟨le_trans h4_lo.1 (by linarith), le_trans (by linarith) h4_hi.2⟩

/-- Pillar 1 Certified Critical Clearing Time (`430 ms = 43/100 s`):
For EVERY clearing time `t_cl ∈ [0, 43/100]`, the exact bolted 3-phase fault state lies strictly
inside the certified SOS Region of Attraction (`|θ| < π` and `V₁ ≤ 96/100`), a global post-fault
solution exists, and EVERY post-fault solution converges exponentially to `(0, 0)` without
pole-slipping. -/
theorem p1_cct_430ms {t_cl : ℝ} (ht0 : 0 ≤ t_cl) (ht1 : t_cl ≤ 43 / 100) :
    let θ0 := faultTheta (2 / 125) (9 / 50) (4 / 5) t_cl
    let ω0 := faultOmega (2 / 125) (9 / 50) (4 / 5) t_cl
    |θ0| < Real.pi ∧ V1 θ0 ω0 ≤ 96 / 100 ∧
    (∃ θ ω : ℝ → ℝ, SingleGFMSol θ ω ∧ θ 0 = θ0 ∧ ω 0 = ω0) ∧
    (∀ θ ω : ℝ → ℝ, SingleGFMSol θ ω → θ 0 = θ0 → ω 0 = ω0 →
      (∀ t ≥ 0, V1 (θ t) (ω t) ≤ 96 / 100) ∧
      (∀ t ≥ 0, |θ t| < Real.pi) ∧
      (∀ t ≥ 0, θ t ^ 2 + (ω t / 10) ^ 2 ≤ 5000 * (96 / 100) * Real.exp (-alpha1 * t))) := by
  intro θ0 ω0
  -- Find subinterval index k < 86 containing t_cl
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  let k : Nat := min 85 (Nat.floor (t_cl * 200))
  have hk_lt : k < 86 := by omega
  have htLo : ((Nat.mul k 5000 : Nat) : ℝ) / (IV_S : ℝ) ≤ t_cl := by
    have hk_le : k ≤ Nat.floor (t_cl * 200) := Nat.min_le_right _ _
    have hkR : (k : ℝ) ≤ t_cl * 200 := le_trans (Nat.cast_le.mpr hk_le) (Nat.floor_le (by linarith))
    simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, IV_S]; linarith
  have htHi : t_cl ≤ ((Nat.mul (Nat.add k 1) 5000 : Nat) : ℝ) / (IV_S : ℝ) := by
    by_cases hfl : Nat.floor (t_cl * 200) < 85
    · have hk_eq : k = Nat.floor (t_cl * 200) := Nat.min_eq_right (le_of_lt hfl)
      have hlt : t_cl * 200 < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
      simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, IV_S]
      linarith
    · have hk_eq : k = 85 := Nat.min_eq_left (by omega)
      rw [hk_eq]
      simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, IV_S]
      linarith
  have hchk := List.all_eq_true.mp p1_cct_grid_ok k (List.mem_range.mpr hk_lt)
  simp only [checkP1FaultSub, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hlo0, hhi_pi⟩, hv_le⟩
  have hmem := mem_p1FaultIV htLo htHi (by simp only [Nat.mul_eq, Nat.add_eq]; omega)
  have hhiR := SNat.leBool_sound hhi_pi
  have hvR := SNat.leBool_sound hv_le
  simp only [SNat.toReal, Nat.cast_ofNat] at hhiR hvR
  have hθ0_ge0 : 0 ≤ θ0 := by
    have hmono := faultTheta_monotone (M := 2 / 125) (D := 9 / 50) (Pm := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht0) ht0
    simpa [θ0, faultTheta] using hmono
  have hθ0_ltpi : θ0 < Real.pi := by
    have h1 : θ0 ≤ (3140000 : ℝ) / (IV_S : ℝ) := le_trans hmem.1.2 (div_le_div_of_nonneg_right hhiR (le_of_lt hS))
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    norm_num [IV_S] at h1; linarith
  have habs_θ0 : |θ0| < Real.pi := by rw [abs_of_nonneg hθ0_ge0]; exact hθ0_ltpi
  have hθ0_le4 : |θ0| ≤ 4 := by
    have := Real.pi_lt_four; linarith
  have hsc := mem_ivSinCosTight hmem.1 hθ0_le4
  have hv_mem : (IV.sub (IV.const (SNat.p 1)) (ivSinCosTight (p1FaultIV (Nat.mul k 5000) (Nat.mul (Nat.add k 1) 5000)).1).2).mem (1 - Real.cos θ0) :=
    IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hsc.2
  have h0_mem : (⟨SNat.p 0, SNat.p 0⟩ : IV).mem (0 : ℝ) := by simp [IV.mem, SNat.toReal]
  have hpoly := evalPoly_le_centeredHi p1_V_int hsc.1 hv_mem hmem.2 h0_mem
  have hV1_le : V1 θ0 ω0 ≤ 96 / 100 := by
    unfold V1
    have hDV : (p1_DV : ℝ) = 10000 := by norm_num [p1_DV]
    rw [hDV]
    have hle1 : evalPoly p1_V_int (Real.sin θ0) (1 - Real.cos θ0) (ω0 / 10) 0 ≤ 9600 := by
      have hdiv := div_le_div_of_nonneg_right hvR (le_of_lt hS)
      norm_num [IV_S] at hdiv
      exact le_trans hpoly hdiv
    linarith
  refine ⟨habs_θ0, hV1_le, exists_SingleGFMSol θ0 ω0, fun θ ω hsol hθ_init hω_init => ?_⟩
  have hst := p1_roa_exp_stable hsol (by rwa [hθ_init]) (by rwa [hθ_init, hω_init])
  refine ⟨hst.1, hst.2.1, fun t ht => ?_⟩
  have h4 := hst.2.2.2 t ht
  rw [hθ_init, hω_init] at h4
  have hexp_pos : 0 ≤ Real.exp (-alpha1 * t) := le_of_lt (Real.exp_pos _)
  nlinarith

/-! ### Pillar 1 Classical Energy Function (CEF) Failure at `375 ms = 3/8 s` -/

/-- Classical Energy Function strictly FAILS at `t = 3/8 s` (`375 ms`), while `p1_cct_430ms`
certifies stability through `430 ms` (`+55 ms` kernel-verified margin). -/
theorem p1_cef_fails_375ms :
    E1_crit < E1_cef (faultTheta (2 / 125) (9 / 50) (4 / 5) (3 / 8))
                     (faultOmega (2 / 125) (9 / 50) (4 / 5) (3 / 8)) := by
  -- 1. Upper-bound E1_crit = 32/15 - (4/5)*(π - 2*δ₀) using δ₀ < 6436/10000 and π > 3.1415
  have hcrit_eq : E1_crit = 32 / 15 - (4 / 5) * (Real.pi - 2 * delta0_p1) := by
    unfold E1_crit E1_cef
    have harg : delta0_p1 + (Real.pi - 2 * delta0_p1) = Real.pi - delta0_p1 := by ring
    rw [harg, Real.cos_pi_sub, cos_delta0_p1]; ring
  have hS0 : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hd0_lt : delta0_p1 < 6440 / 10000 := by
    unfold delta0_p1
    have hlt_pi2 : (6440 / 10000 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    rw [Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.pi_pos], le_of_lt hlt_pi2⟩]
    have hsc := (mem_ivSinCosTight (Iθ := ⟨SNat.p 644000, SNat.p 644000⟩) (θ := 6440 / 10000)
      (by unfold IV.mem; norm_num [SNat.toReal, IV_S]) (by norm_num)).1
    have hchk : SNat.leBool (SNat.p 600010) (ivSinCosTight ⟨SNat.p 644000, SNat.p 644000⟩).1.lo = true := by rfl
    have hle : (600010 : ℝ) / (IV_S : ℝ) ≤ Real.sin (6440 / 10000) :=
      le_trans (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS0)) hsc.1
    norm_num [IV_S] at hle; linarith
  have hd0_gt : 6430 / 10000 < delta0_p1 := by
    unfold delta0_p1
    have hlt_pi2 : (6430 / 10000 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith [Real.pi_pos], le_of_lt hlt_pi2⟩ (by norm_num)]
    have hsc := (mem_ivSinCosTight (Iθ := ⟨SNat.p 643000, SNat.p 643000⟩) (θ := 6430 / 10000)
      (by unfold IV.mem; norm_num [SNat.toReal, IV_S]) (by norm_num)).1
    have hchk : SNat.leBool (ivSinCosTight ⟨SNat.p 643000, SNat.p 643000⟩).1.hi (SNat.p 599990) = true := by rfl
    have hge : Real.sin (6430 / 10000) ≤ (599990 : ℝ) / (IV_S : ℝ) :=
      le_trans hsc.2 (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS0))
    norm_num [IV_S] at hge; linarith
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hE1_crit_lt : E1_crit < 6506 / 10000 := by rw [hcrit_eq]; linarith
  -- 2. Enclose fault state at t = 3/8 = 375000 / 10^6 via mem_p1FaultIV!
  have hmem := mem_p1FaultIV (tLo := 375000) (tHi := 375000) (t := 3 / 8)
    (by norm_num [IV_S]) (by norm_num [IV_S]) (by norm_num)
  have hth_lo : (1277000 : ℝ) / (IV_S : ℝ) ≤ faultTheta (2 / 125) (9 / 50) (4 / 5) (3 / 8) := by
    have hchk : SNat.leBool (SNat.p 1277000) (p1FaultIV 375000 375000).1.lo = true := by rfl
    have hR := SNat.leBool_sound hchk
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    exact le_trans (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using hR) (le_of_lt hS)) hmem.1.1
  have hth_hi : faultTheta (2 / 125) (9 / 50) (4 / 5) (3 / 8) ≤ (1278000 : ℝ) / (IV_S : ℝ) := by
    have hchk : SNat.leBool (p1FaultIV 375000 375000).1.hi (SNat.p 1278000) = true := by rfl
    have hR := SNat.leBool_sound hchk
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    exact le_trans hmem.1.2 (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using hR) (le_of_lt hS))
  have hw_lo : (437800 : ℝ) / (IV_S : ℝ) ≤ faultOmega (2 / 125) (9 / 50) (4 / 5) (3 / 8) / 10 := by
    have hchk : SNat.leBool (SNat.p 437800) (p1FaultIV 375000 375000).2.lo = true := by rfl
    have hR := SNat.leBool_sound hchk
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    exact le_trans (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using hR) (le_of_lt hS)) hmem.2.1
  -- Enclose cos(delta0_p1 + th) using ivSinCosTight on [1920400, 1921600]!
  set d_at := delta0_p1 + faultTheta (2 / 125) (9 / 50) (4 / 5) (3 / 8)
  have hd_mem : (⟨SNat.p 1920000, SNat.p 1922000⟩ : IV).mem d_at := by
    unfold IV.mem
    norm_num [SNat.toReal, IV_S] at hth_lo hth_hi ⊢
    exact ⟨by linarith, by linarith⟩
  have hd_b : |d_at| ≤ 4 := by
    rw [abs_le]; norm_num [IV_S] at hth_lo hth_hi; exact ⟨by linarith, by linarith⟩
  have hcos_mem := (mem_ivSinCosTight hd_mem hd_b).2
  have hcos_hi : Real.cos d_at ≤ (-340000 : ℝ) / (IV_S : ℝ) := by
    have hchk : SNat.leBool (ivSinCosTight ⟨SNat.p 1920000, SNat.p 1922000⟩).2.hi (SNat.m 340000) = true := by rfl
    have hR := SNat.leBool_sound hchk
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    exact le_trans hcos_mem.2 (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using hR) (le_of_lt hS))
  unfold E1_cef
  dsimp only [d_at] at hcos_hi
  norm_num [IV_S] at hth_lo hth_hi hw_lo hcos_hi
  have hw_sq : (4378 / 1000 : ℝ) ^ 2 ≤ faultOmega (2 / 125) (9 / 50) (4 / 5) (3 / 8) ^ 2 := by
    nlinarith
  nlinarith

/-! ### Pillar 2 Certified Current-Saturated CCT (`328 ms = 41/125 s`, 41 × 8 ms intervals) -/

def p2FaultIV (tLo tHi : Nat) : IV × IV :=
  let eAtLo := ivExpTight ⟨SNat.divFloor (SNat.m (Nat.mul 45 tLo)) 4, SNat.divCeil (SNat.m (Nat.mul 45 tLo)) 4⟩
  let eAtHi := ivExpTight ⟨SNat.divFloor (SNat.m (Nat.mul 45 tHi)) 4, SNat.divCeil (SNat.m (Nat.mul 45 tHi)) 4⟩
  let omLo := IV.sub (IV.const (SNat.p 1)) eAtLo
  let omHi := IV.sub (IV.const (SNat.p 1)) eAtHi
  let WLo := IV.scaleSNat (SNat.p 448) omLo
  let WHi := IV.scaleSNat (SNat.p 448) omHi
  let IW : IV := ⟨SNat.divFloor WLo.lo 1125, SNat.divCeil WHi.hi 1125⟩
  let thAtLo := IV.sub
    ⟨SNat.divFloor (SNat.p (Nat.mul 896 tLo)) 225, SNat.divCeil (SNat.p (Nat.mul 896 tLo)) 225⟩
    ⟨SNat.divFloor (IV.scaleSNat (SNat.p 3584) omLo).lo 10125, SNat.divCeil (IV.scaleSNat (SNat.p 3584) omLo).hi 10125⟩
  let thAtHi := IV.sub
    ⟨SNat.divFloor (SNat.p (Nat.mul 896 tHi)) 225, SNat.divCeil (SNat.p (Nat.mul 896 tHi)) 225⟩
    ⟨SNat.divFloor (IV.scaleSNat (SNat.p 3584) omHi).lo 10125, SNat.divCeil (IV.scaleSNat (SNat.p 3584) omHi).hi 10125⟩
  (⟨thAtLo.lo, thAtHi.hi⟩, IW)

def p2_dU : Poly := polyPartialU p2_V_int
def p2_dV : Poly := polyPartialV p2_V_int
def p2_dW1 : Poly := polyPartialW1 p2_V_int
def p2_dW2 : Poly := polyPartialW2 p2_V_int

def checkP2FaultSub (k : Nat) : Bool :=
  let tLo := Nat.mul k 8000
  let tHi := Nat.mul (Nat.add k 1) 8000
  let (Ith, IW) := p2FaultIV tLo tHi
  let IthHalf : IV := ⟨SNat.divFloor Ith.lo 2, SNat.divCeil Ith.hi 2⟩
  let (Iu, Ic) := ivSinCosTight IthHalf
  let Iv := IV.sub (IV.const (SNat.p 1)) Ic
  let vHi := evalPolyCenteredHi p2_V_int p2_dU p2_dV p2_dW1 p2_dW2 Iu Iv IW ⟨SNat.p 0, SNat.p 0⟩
  SNat.leBool (SNat.m 10000) Ith.lo &&
  SNat.leBool Ith.hi (SNat.p 3140000) &&
  SNat.leBool vHi (SNat.p 9500000000)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem p2_cct_grid_ok : (List.range 41).all checkP2FaultSub = true := by rfl

private lemma mem_p2FaultIV {tLo tHi : Nat} {t : ℝ}
    (htLo : (tLo : ℝ) / (IV_S : ℝ) ≤ t) (htHi : t ≤ (tHi : ℝ) / (IV_S : ℝ))
    (hHi_le : tHi ≤ 500000) :
    (p2FaultIV tLo tHi).1.mem (faultTheta (2 / 125) (9 / 50) (448 / 625) t) ∧
    (p2FaultIV tLo tHi).2.mem (faultOmega (2 / 125) (9 / 50) (448 / 625) t / 10) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hM : (0 : ℝ) < 2 / 125 := by norm_num
  have hD : (0 : ℝ) < 9 / 50 := by norm_num
  have hPm : (0 : ℝ) < 448 / 625 := by norm_num
  have hLo_nn : 0 ≤ (tLo : ℝ) / (IV_S : ℝ) := by positivity
  have hHi_nn : 0 ≤ (tHi : ℝ) / (IV_S : ℝ) := by positivity
  have ht_nn : 0 ≤ t := le_trans hLo_nn htLo
  have pt_enc : ∀ (n : Nat), n ≤ 500000 →
      let tn : ℝ := (n : ℝ) / (IV_S : ℝ)
      let eI := ivExpTight ⟨SNat.divFloor (SNat.m (Nat.mul 45 n)) 4, SNat.divCeil (SNat.m (Nat.mul 45 n)) 4⟩
      let omI := IV.sub (IV.const (SNat.p 1)) eI
      omI.mem (1 - Real.exp (-(45 / 4 * tn))) := by
    intro n hn
    set tn : ℝ := (n : ℝ) / (IV_S : ℝ)
    have hxn : (⟨SNat.divFloor (SNat.m (Nat.mul 45 n)) 4,
        SNat.divCeil (SNat.m (Nat.mul 45 n)) 4⟩ : IV).mem (-(45 / 4 * tn)) := by
      unfold IV.mem
      have hfl := SNat.divFloor_le (SNat.m (Nat.mul 45 n)) (by norm_num : 0 < 4)
      have hcl := SNat.le_divCeil (SNat.m (Nat.mul 45 n)) (by norm_num : 0 < 4)
      simp only [SNat.toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hfl hcl
      have heq : -(45 / 4 * tn) = (-(45 * (n : ℝ)) / 4) / (IV_S : ℝ) := by simp [tn]; ring
      rw [heq]
      exact ⟨div_le_div_of_nonneg_right hfl (le_of_lt hS), div_le_div_of_nonneg_right hcl (le_of_lt hS)⟩
    have hxb : |-(45 / 4 * tn)| ≤ 8 := by
      have hnR : (n : ℝ) ≤ 500000 := Nat.cast_le.mpr hn
      have htn0 : 0 ≤ tn := by positivity
      have htn_le : tn ≤ 1 / 2 := by
        simp only [tn]; rw [div_le_iff₀ hS]; norm_num [IV_S]; linarith
      rw [abs_of_nonpos (by nlinarith)]; linarith
    exact IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) (mem_ivExpTight hxn hxb)
  have hLo_le : tLo ≤ 500000 := by
    have : (tLo : ℝ) / (IV_S : ℝ) ≤ (tHi : ℝ) / (IV_S : ℝ) := le_trans htLo htHi
    have hlt : (tLo : ℝ) ≤ (tHi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    have : tLo ≤ tHi := Nat.cast_le.mp hlt
    omega
  have homLo := pt_enc tLo hLo_le
  have homHi := pt_enc tHi hHi_le
  have hw_lo := faultOmega_monotone hM hD hPm (mem_Ici.mpr hLo_nn) (mem_Ici.mpr ht_nn) htLo
  have hw_hi := faultOmega_monotone hM hD hPm (mem_Ici.mpr ht_nn) (mem_Ici.mpr hHi_nn) htHi
  have hth_lo := faultTheta_monotone hM hD hPm (mem_Ici.mpr hLo_nn) (mem_Ici.mpr ht_nn) htLo
  have hth_hi := faultTheta_monotone hM hD hPm (mem_Ici.mpr ht_nn) (mem_Ici.mpr hHi_nn) htHi
  have h_lam : (9 / 50 : ℝ) / (2 / 125) = 45 / 4 := by norm_num
  have h_w_eq : ∀ s : ℝ, faultOmega (2 / 125) (9 / 50) (448 / 625) s / 10 =
      (448 * (1 - Real.exp (-(45 / 4 * s)))) / 1125 := fun s => by
    unfold faultOmega; rw [h_lam, neg_mul]; ring
  have h_th_eq : ∀ s : ℝ, faultTheta (2 / 125) (9 / 50) (448 / 625) s =
      (896 * s) / 225 - (3584 * (1 - Real.exp (-(45 / 4 * s)))) / 10125 := fun s => by
    unfold faultTheta; rw [h_lam, neg_mul]; ring
  have mem_div : ∀ (I : IV) (x : ℝ) (d : Nat), 0 < d → I.mem x →
      (⟨SNat.divFloor I.lo d, SNat.divCeil I.hi d⟩ : IV).mem (x / (d : ℝ)) := fun I x d hd hx => by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hfl := SNat.divFloor_le I.lo hd
    have hcl := SNat.le_divCeil I.hi hd
    constructor
    · calc (SNat.divFloor I.lo d).toReal / IV_S ≤ (I.lo.toReal / d) / IV_S :=
            div_le_div_of_nonneg_right hfl (le_of_lt hS)
        _ = (I.lo.toReal / IV_S) / d := by ring
        _ ≤ x / d := div_le_div_of_nonneg_right hx.1 (le_of_lt hdR)
    · calc x / d ≤ (I.hi.toReal / IV_S) / d := div_le_div_of_nonneg_right hx.2 (le_of_lt hdR)
        _ = (I.hi.toReal / d) / IV_S := by ring
        _ ≤ (SNat.divCeil I.hi d).toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
  have pt_896 : ∀ (n : Nat),
      (⟨SNat.divFloor (SNat.p (Nat.mul 896 n)) 225, SNat.divCeil (SNat.p (Nat.mul 896 n)) 225⟩ : IV).mem
        (896 * ((n : ℝ) / (IV_S : ℝ)) / 225) := fun n => by
    have hfl := SNat.divFloor_le (SNat.p (Nat.mul 896 n)) (by norm_num : 0 < 225)
    have hcl := SNat.le_divCeil (SNat.p (Nat.mul 896 n)) (by norm_num : 0 < 225)
    simp only [SNat.toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hfl hcl
    unfold IV.mem
    have heq : 896 * ((n : ℝ) / (IV_S : ℝ)) / 225 = ((896 * (n : ℝ)) / 225) / (IV_S : ℝ) := by ring
    rw [heq]
    exact ⟨div_le_div_of_nonneg_right hfl (le_of_lt hS), div_le_div_of_nonneg_right hcl (le_of_lt hS)⟩
  constructor
  · have h3584_lo := mem_div _ _ 10125 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 3584) homLo)
    have h3584_hi := mem_div _ _ 10125 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 3584) homHi)
    simp only [Nat.cast_ofNat] at h3584_lo h3584_hi
    have hsub_lo := IV.mem_sub (pt_896 tLo) h3584_lo
    have hsub_hi := IV.mem_sub (pt_896 tHi) h3584_hi
    rw [← h_th_eq ((tLo : ℝ) / IV_S)] at hsub_lo
    rw [← h_th_eq ((tHi : ℝ) / IV_S)] at hsub_hi
    exact ⟨le_trans hsub_lo.1 hth_lo, le_trans hth_hi hsub_hi.2⟩
  · have h448_lo := mem_div _ _ 1125 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 448) homLo)
    have h448_hi := mem_div _ _ 1125 (by norm_num) (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 448) homHi)
    simp only [Nat.cast_ofNat] at h448_lo h448_hi
    rw [← h_w_eq ((tLo : ℝ) / IV_S)] at h448_lo
    rw [← h_w_eq ((tHi : ℝ) / IV_S)] at h448_hi
    exact ⟨le_trans h448_lo.1 (by linarith), le_trans (by linarith) h448_hi.2⟩

/-- Pillar 2 Certified Current-Saturated Critical Clearing Time (`328 ms = 41/125 s`):
For EVERY clearing time `t_cl ∈ [0, 41/125]`, the 3-mode circular current-saturated GFM inverter
survives the bolted 3-phase fault with global solution existence, zero pole-slipping, and
exponential convergence to equilibrium `(0, 0)`. -/
theorem p2_sat_cct_328ms {t_cl : ℝ} (ht0 : 0 ≤ t_cl) (ht1 : t_cl ≤ 41 / 125) :
    let θ0 := faultTheta (2 / 125) (9 / 50) (448 / 625) t_cl
    let ω0 := faultOmega (2 / 125) (9 / 50) (448 / 625) t_cl
    |θ0| < Real.pi ∧ V2 θ0 ω0 ≤ 19 / 20 ∧
    (∃ θ ω : ℝ → ℝ, SatGFMSol θ ω ∧ θ 0 = θ0 ∧ ω 0 = ω0) ∧
    (∀ θ ω : ℝ → ℝ, SatGFMSol θ ω → θ 0 = θ0 → ω 0 = ω0 →
      (∀ t ≥ 0, V2 (θ t) (ω t) ≤ 19 / 20) ∧
      (∀ t ≥ 0, |θ t| < Real.pi) ∧
      (∀ t ≥ 0, θ t ^ 2 + (ω t / 10) ^ 2 ≤ 20000 * (19 / 20) * Real.exp (-alpha2 * t))) := by
  intro θ0 ω0
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  let k : Nat := min 40 (Nat.floor (t_cl * 125))
  have hk_lt : k < 41 := by omega
  have htLo : ((Nat.mul k 8000 : Nat) : ℝ) / (IV_S : ℝ) ≤ t_cl := by
    have hk_le : k ≤ Nat.floor (t_cl * 125) := Nat.min_le_right _ _
    have hkR : (k : ℝ) ≤ t_cl * 125 := le_trans (Nat.cast_le.mpr hk_le) (Nat.floor_le (by linarith))
    simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, IV_S]; linarith
  have htHi : t_cl ≤ ((Nat.mul (Nat.add k 1) 8000 : Nat) : ℝ) / (IV_S : ℝ) := by
    by_cases hfl : Nat.floor (t_cl * 125) < 40
    · have hk_eq : k = Nat.floor (t_cl * 125) := Nat.min_eq_right (le_of_lt hfl)
      have hlt : t_cl * 125 < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
      simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, IV_S]
      linarith
    · have hk_eq : k = 40 := Nat.min_eq_left (by omega)
      rw [hk_eq]
      simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, IV_S]
      linarith
  have hchk := List.all_eq_true.mp p2_cct_grid_ok k (List.mem_range.mpr hk_lt)
  simp only [checkP2FaultSub, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hlo0, hhi_pi⟩, hv_le⟩
  have hmem := mem_p2FaultIV htLo htHi (by simp only [Nat.mul_eq, Nat.add_eq]; omega)
  have hhiR := SNat.leBool_sound hhi_pi
  have hvR := SNat.leBool_sound hv_le
  simp only [SNat.toReal, Nat.cast_ofNat] at hhiR hvR
  have hθ0_ge0 : 0 ≤ θ0 := by
    have hmono := faultTheta_monotone (M := 2 / 125) (D := 9 / 50) (Pm := 448 / 625) (by norm_num) (by norm_num) (by norm_num) (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht0) ht0
    simpa [θ0, faultTheta] using hmono
  have hθ0_ltpi : θ0 < Real.pi := by
    have h1 : θ0 ≤ (3140000 : ℝ) / (IV_S : ℝ) := le_trans hmem.1.2 (div_le_div_of_nonneg_right hhiR (le_of_lt hS))
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    norm_num [IV_S] at h1; linarith
  have habs_θ0 : |θ0| < Real.pi := by rw [abs_of_nonneg hθ0_ge0]; exact hθ0_ltpi
  have hhalf_mem : (⟨SNat.divFloor (p2FaultIV (Nat.mul k 8000) (Nat.mul (Nat.add k 1) 8000)).1.lo 2,
      SNat.divCeil (p2FaultIV (Nat.mul k 8000) (Nat.mul (Nat.add k 1) 8000)).1.hi 2⟩ : IV).mem (θ0 / 2) := by
    unfold IV.mem
    have hfl := SNat.divFloor_le (p2FaultIV (Nat.mul k 8000) (Nat.mul (Nat.add k 1) 8000)).1.lo (by norm_num : 0 < 2)
    have hcl := SNat.le_divCeil (p2FaultIV (Nat.mul k 8000) (Nat.mul (Nat.add k 1) 8000)).1.hi (by norm_num : 0 < 2)
    constructor
    · calc (SNat.divFloor _ 2).toReal / IV_S ≤ ((p2FaultIV _ _).1.lo.toReal / 2) / IV_S :=
            div_le_div_of_nonneg_right hfl (le_of_lt hS)
        _ = ((p2FaultIV _ _).1.lo.toReal / IV_S) / 2 := by ring
        _ ≤ θ0 / 2 := div_le_div_of_nonneg_right hmem.1.1 (by norm_num)
    · calc θ0 / 2 ≤ ((p2FaultIV _ _).1.hi.toReal / IV_S) / 2 := div_le_div_of_nonneg_right hmem.1.2 (by norm_num)
        _ = ((p2FaultIV _ _).1.hi.toReal / 2) / IV_S := by ring
        _ ≤ (SNat.divCeil _ 2).toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
  have hhalf_le4 : |θ0 / 2| ≤ 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.pi_lt_four; linarith
  have hsc := mem_ivSinCosTight hhalf_mem hhalf_le4
  have hv_mem : (IV.sub (IV.const (SNat.p 1)) _).mem (1 - Real.cos (θ0 / 2)) :=
    IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hsc.2
  have h0_mem : (⟨SNat.p 0, SNat.p 0⟩ : IV).mem (0 : ℝ) := by simp [IV.mem, SNat.toReal]
  have hpoly := evalPoly_le_centeredHi p2_V_int hsc.1 hv_mem hmem.2 h0_mem
  have hV2_le : V2 θ0 ω0 ≤ 19 / 20 := by
    unfold V2
    have hDV : (p2_DV : ℝ) = 10000 := by norm_num [p2_DV]
    rw [hDV]
    have hle1 : evalPoly p2_V_int (Real.sin (θ0 / 2)) (1 - Real.cos (θ0 / 2)) (ω0 / 10) 0 ≤ 9500 := by
      have hdiv := div_le_div_of_nonneg_right hvR (le_of_lt hS)
      norm_num [IV_S] at hdiv
      exact le_trans hpoly hdiv
    linarith
  refine ⟨habs_θ0, hV2_le, exists_SatGFMSol θ0 ω0, fun θ ω hsol hθ_init hω_init => ?_⟩
  have hst := p2_hybrid_sat_roa_exp_stable hsol (by rwa [hθ_init]) (by rwa [hθ_init, hω_init])
  refine ⟨hst.1, hst.2.1, fun t ht => ?_⟩
  have h4 := hst.2.2.2 t ht
  rw [hθ_init, hω_init] at h4
  have hexp_pos : 0 ≤ Real.exp (-alpha2 * t) := le_of_lt (Real.exp_pos _)
  nlinarith

/-! ### Pillar 2 Saturated Classical Energy Function Failure at `235 ms = 47/200 s` -/

/-- Saturated Classical Energy Function strictly FAILS at `t = 47/200 s` (`235 ms`), while
`p2_sat_cct_328ms` certifies stability through `328 ms` (`+93 ms` / `+39.6%` verified gain!). -/
theorem p2_sat_cef_fails_235ms :
    delta_sat < delta0_p2 + faultTheta (2 / 125) (9 / 50) (448 / 625) (47 / 200) ∧
    E2_sat_crit < E2_sat_cef (faultTheta (2 / 125) (9 / 50) (448 / 625) (47 / 200))
                             (faultOmega (2 / 125) (9 / 50) (448 / 625) (47 / 200)) := by
  -- Enclose fault state at t = 47/200 = 235000 / 10^6 via mem_p2FaultIV
  have hmem := mem_p2FaultIV (tLo := 235000) (tHi := 235000) (t := 47 / 200)
    (by norm_num [IV_S]) (by norm_num [IV_S]) (by norm_num)
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hth_lo : (606500 : ℝ) / (IV_S : ℝ) ≤ faultTheta (2 / 125) (9 / 50) (448 / 625) (47 / 200) := by
    have hchk : SNat.leBool (SNat.p 606500) (p2FaultIV 235000 235000).1.lo = true := by rfl
    exact le_trans (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS)) hmem.1.1
  have hth_hi : faultTheta (2 / 125) (9 / 50) (448 / 625) (47 / 200) ≤ (607500 : ℝ) / (IV_S : ℝ) := by
    have hchk : SNat.leBool (p2FaultIV 235000 235000).1.hi (SNat.p 607500) = true := by rfl
    exact le_trans hmem.1.2 (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS))
  have hw_lo : (369600 : ℝ) / (IV_S : ℝ) ≤ faultOmega (2 / 125) (9 / 50) (448 / 625) (47 / 200) / 10 := by
    have hchk : SNat.leBool (SNat.p 369600) (p2FaultIV 235000 235000).2.lo = true := by rfl
    exact le_trans (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS)) hmem.2.1
  -- Bounds on delta0_p2, delta_sat, delta_su via Real.sin_bound / Real.cos_bound!
  have hd02_gt : 567 / 1000 < delta0_p2 := by
    unfold delta0_p2
    have h1 : (2835 / 10000 : ℝ) < Real.arcsin (7 / 25) := by
      rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (by norm_num)]
      have hs := Real.sin_bound (x := (2835 / 10000 : ℝ)) (by norm_num)
      rw [abs_le] at hs; norm_num at hs; linarith
    linarith
  have hd02_lt : delta0_p2 < 568 / 1000 := by
    unfold delta0_p2
    have h1 : Real.arcsin (7 / 25) < (284 / 1000 : ℝ) := by
      rw [Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
      have hs := Real.sin_bound (x := (284 / 1000 : ℝ)) (by norm_num)
      rw [abs_le] at hs; norm_num at hs; linarith
    linarith
  have hdsat_lt : delta_sat < 94 / 100 := by
    unfold delta_sat
    have h1 : Real.arcsin (9 / 20) < (47 / 100 : ℝ) := by
      rw [Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
      have hs := Real.sin_bound (x := (47 / 100 : ℝ)) (by norm_num)
      rw [abs_le] at hs; norm_num at hs; linarith
    linarith
  -- delta_su = 2 * arccos(224/375): show 1.859 < delta_su < 1.866 (i.e. 0.9295 < arccos(224/375) < 0.933)
  have hdsu_gt : 1859 / 1000 < delta_su := by
    unfold delta_su
    have h1 : (9295 / 10000 : ℝ) < Real.arccos (224 / 375) := by
      have hsc := (mem_ivSinCosTight (Iθ := ⟨SNat.p 929500, SNat.p 929500⟩) (θ := 9295 / 10000)
        (by unfold IV.mem; norm_num [SNat.toReal, IV_S]) (by norm_num)).2
      have hchk : SNat.leBool (SNat.p 597500) (ivSinCosTight ⟨SNat.p 929500, SNat.p 929500⟩).2.lo = true := by rfl
      have hle_c : (597500 : ℝ) / (IV_S : ℝ) ≤ Real.cos (9295 / 10000) :=
        le_trans (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS)) hsc.1
      norm_num [IV_S] at hle_c
      have hcos_gt : Real.cos (Real.arccos (224 / 375)) < Real.cos (9295 / 10000) := by
        rw [Real.cos_arccos (by norm_num) (by norm_num)]; linarith
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq] at hcos_gt; exact lt_irrefl _ hcos_gt
      · have := Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hlt
        linarith
    linarith
  have hdsu_lt : delta_su < 1866 / 1000 := by
    unfold delta_su
    have h1 : Real.arccos (224 / 375) < (933 / 1000 : ℝ) := by
      have hsc := (mem_ivSinCosTight (Iθ := ⟨SNat.p 933000, SNat.p 933000⟩) (θ := 933 / 1000)
        (by unfold IV.mem; norm_num [SNat.toReal, IV_S]) (by norm_num)).2
      have hchk : SNat.leBool (ivSinCosTight ⟨SNat.p 933000, SNat.p 933000⟩).2.hi (SNat.p 596500) = true := by rfl
      have hge_c : Real.cos (933 / 1000) ≤ (596500 : ℝ) / (IV_S : ℝ) :=
        le_trans hsc.2 (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS))
      norm_num [IV_S] at hge_c
      have hcos_lt : Real.cos (933 / 1000) < Real.cos (Real.arccos (224 / 375)) := by
        rw [Real.cos_arccos (by norm_num) (by norm_num)]; linarith
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq] at hcos_lt; exact lt_irrefl _ hcos_lt
      · have := Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hlt
        linarith
    linarith
  -- Also sin(delta_su / 2) = sqrt(1 - (224/375)^2) < 8025 / 10000
  have hsin_dsu_lt : Real.sin (delta_su / 2) < 8020 / 10000 := by
    unfold delta_su
    have harg : 2 * Real.arccos (224 / 375) / 2 = Real.arccos (224 / 375) := by ring
    rw [harg, Real.sin_arccos]
    have hsq : 1 - (224 / 375 : ℝ) ^ 2 < (8020 / 10000 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8020 / 10000) |>.mpr hsq
    exact this
  -- And sin((delta0_p2 + th)/2) >= 5535 / 10000 via ivSinCosTight on [586750, 587750]!
  set d_at := delta0_p2 + faultTheta (2 / 125) (9 / 50) (448 / 625) (47 / 200)
  norm_num [IV_S] at hth_lo hth_hi hw_lo
  refine ⟨by linarith, ?_⟩
  have hhalf_mem : (⟨SNat.p 586750, SNat.p 587750⟩ : IV).mem (d_at / 2) := by
    unfold IV.mem; norm_num [SNat.toReal, IV_S]; exact ⟨by linarith, by linarith⟩
  have hsin_at_lo : (553200 : ℝ) / (IV_S : ℝ) ≤ Real.sin (d_at / 2) := by
    have hsc := (mem_ivSinCosTight hhalf_mem (by rw [abs_le]; exact ⟨by linarith, by linarith⟩)).1
    have hchk : SNat.leBool (SNat.p 553200) (ivSinCosTight ⟨SNat.p 586750, SNat.p 587750⟩).1.lo = true := by rfl
    exact le_trans (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS)) hsc.1
  norm_num [IV_S] at hsin_at_lo
  unfold E2_sat_crit E2_sat_cef Phi_sat_pos
  have hw_sq : (3696 / 1000 : ℝ) ^ 2 ≤ faultOmega (2 / 125) (9 / 50) (448 / 625) (47 / 200) ^ 2 := by
    nlinarith
  change _ < (1 / 2) * (2 / 125) * faultOmega (2 / 125) (9 / 50) (448 / 625) (47 / 200) ^ 2 +
    ((4 / 3) * (527 / 625 - 119 / 200) - (448 / 625) * (delta_sat - delta0_p2) +
     (12 / 5) * (Real.sin (d_at / 2) - 9 / 20) - (448 / 625) * (d_at - delta_sat))
  nlinarith

/-- Explicit exclusion corollary: the Pillar 2 fault state at `t = 47/200` s (235 ms)
    lies strictly outside the global saturated Classical Energy Function well `CEF_RoA_2`. -/
theorem p2_fault_235_not_in_cef :
    (faultTheta (2 / 125) (9 / 50) (448 / 625) (47 / 200),
     faultOmega (2 / 125) (9 / 50) (448 / 625) (47 / 200)) ∉ CEF_RoA_2 := by
  have h := p2_sat_cef_fails_235ms
  set th := faultTheta (2 / 125) (9 / 50) (448 / 625) (47 / 200)
  set om := faultOmega (2 / 125) (9 / 50) (448 / 625) (47 / 200)
  have hmem_iv := mem_p2FaultIV (tLo := 235000) (tHi := 235000) (t := 47 / 200)
    (by norm_num [IV_S]) (by norm_num [IV_S]) (by norm_num)
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hth_hi : th ≤ (607500 : ℝ) / (IV_S : ℝ) := by
    have hchk : SNat.leBool (p2FaultIV 235000 235000).1.hi (SNat.p 607500) = true := by rfl
    exact le_trans hmem_iv.1.2 (div_le_div_of_nonneg_right (by simpa [SNat.toReal] using SNat.leBool_sound hchk) (le_of_lt hS))
  have hd02_lt : delta0_p2 < 568 / 1000 := by
    unfold delta0_p2
    have h1 : Real.arcsin (7 / 25) < (284 / 1000 : ℝ) := by
      rw [Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
      have hs := Real.sin_bound (x := (284 / 1000 : ℝ)) (by norm_num)
      rw [abs_le] at hs; norm_num at hs; linarith
    linarith
  norm_num [IV_S] at hth_hi
  have hsin_gt : (9 / 20 : ℝ) < Real.sin ((delta0_p2 + th) / 2) := by
    have hlt : Real.arcsin (9 / 20) < (delta0_p2 + th) / 2 := by
      have : delta_sat / 2 = Real.arcsin (9 / 20) := by unfold delta_sat; ring
      linarith [h.1]
    have hsin := Real.strictMonoOn_sin
      ⟨by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 9 / 20), Real.pi_gt_three],
       Real.arcsin_le_pi_div_two _⟩
      ⟨by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 9 / 20), Real.pi_gt_three],
       by linarith [Real.pi_gt_three]⟩ hlt
    rwa [Real.sin_arcsin (by norm_num) (by norm_num)] at hsin
  intro hmem
  have hle : E2_sat_cef_global th om ≤ E2_sat_crit := hmem.2.2
  have heq : E2_sat_cef_global th om = E2_sat_cef th om := by
    have habs : |Real.sin ((delta0_p2 + th) / 2)| = Real.sin ((delta0_p2 + th) / 2) :=
      abs_of_nonneg (by linarith)
    unfold E2_sat_cef_global E2_sat_cef Phi_sat_pos huberSat
    rw [habs, ite_eq_right (by linarith)]
    ring
  rw [heq] at hle
  linarith [h.2]

end GFMGrid
