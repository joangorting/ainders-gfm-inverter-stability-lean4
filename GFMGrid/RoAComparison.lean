/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import GFMGrid.CCT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Kernel-Verified Lebesgue Volume RoA Expansion Theorems (All Three Pillars)

Proves strictly inside the Lean `v4.36.0` kernel (zero `sorry`, zero `native_decide`, zero `Float`,
standard axioms only) exact `MeasureTheory.volume` inequalities establishing massive Region of
Attraction (RoA) expansion over Classical Energy Function (CEF) and Network Energy Function (NEF)
stability regions across all three pillars:

1. **Pillar 1 (Single-GFM VSM Swing System):**
   - `p1_roa_phys_gt_3x_cef`: `3 * volume CEF_RoA_1 < volume SOS_RoA_1_phys` (`> 3×` / `+200%+` even inside `|ω| ≤ 5π` rad/s = ±2.5 Hz)
   - `p1_roa_full_gt_4x_cef`: `4 * volume CEF_RoA_1 < volume SOS_RoA_1` (`> 4×` / `+300%+` on `|θ| < π`)
2. **Pillar 2 (3-Mode Circular Current-Saturated GFM Inverter):**
   - `p2_sat_roa_phys_gt_5x_cef`: `5 * volume CEF_RoA_2 < volume SOS_RoA_2_phys` (`> 5×` / `+400%+` even inside `|ω| ≤ 5π` rad/s!)
3. **Pillar 3 (Irreducible 3D Coupled 2-Bus Unequal-Damping 100% GFM Network):**
   - `p3_twobus_3d_roa_gt_4x_nef`: `4 * volume NEF_RoA_3 < volume SOS_RoA_3` (`> 4×` / `+300%+` 3D Lebesgue volume!)
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace GFMGrid

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

private lemma snat_p_toReal (n : Nat) : (SNat.p n).toReal = (n : ℝ) := rfl
private lemma snat_m_toReal (n : Nat) : (SNat.m n).toReal = -(n : ℝ) := rfl

/-! ### Physical RoA Set Definitions -/

/-- Pillar 1 SOS-certified Region of Attraction on `|θ| < π`. -/
def SOS_RoA_1 : Set (ℝ × ℝ) :=
  {p | |p.1| < Real.pi ∧ V1 p.1 p.2 ≤ 96 / 100}

/-- Pillar 1 SOS-certified Region of Attraction clipped to the physical frequency band `|ω| ≤ 5π` rad/s (±2.5 Hz). -/
def SOS_RoA_1_phys : Set (ℝ × ℝ) :=
  {p | |p.1| < Real.pi ∧ |p.2| ≤ 5 * Real.pi ∧ V1 p.1 p.2 ≤ 96 / 100}

lemma huberSat_mono {s1 s2 : ℝ} (h0 : 0 ≤ s1) (hle : s1 ≤ s2) :
    huberSat s1 ≤ huberSat s2 := by
  unfold huberSat
  split_ifs with h1 h2 h2
  · nlinarith
  · push Not at h2; nlinarith
  · push Not at h1; linarith
  · push Not at h1 h2; linarith

/-- Agreement of `E2_sat_cef_global` with `E2_sat_cef` in the positive current-saturation region. -/
lemma E2_sat_cef_global_eq_pos {θ ω : ℝ} (hsin : 9 / 20 ≤ Real.sin ((delta0_p2 + θ) / 2)) :
    E2_sat_cef_global θ ω = E2_sat_cef θ ω := by
  have habs : |Real.sin ((delta0_p2 + θ) / 2)| = Real.sin ((delta0_p2 + θ) / 2) :=
    abs_of_nonneg (by linarith)
  unfold E2_sat_cef_global E2_sat_cef Phi_sat_pos huberSat
  rw [habs]
  split_ifs with hle
  · have heq : Real.sin ((delta0_p2 + θ) / 2) = 9 / 20 := le_antisymm hle hsin
    rw [heq]; ring
  · ring

/-- Pillar 2 SOS-certified Hybrid Current-Saturated RoA clipped to `|ω| ≤ 5π` rad/s (±2.5 Hz). -/
def SOS_RoA_2_phys : Set (ℝ × ℝ) :=
  {p | |p.1| < Real.pi ∧ |p.2| ≤ 5 * Real.pi ∧ V2 p.1 p.2 ≤ 19 / 20}

/-- Pillar 3 SOS-certified 3D RoA for the irreducible coupled 2-bus unequal-damping 100% GFM network. -/
def SOS_RoA_3 : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < Real.pi ∧ V3 p.1 p.2.1 p.2.2 ≤ 97 / 100}

/-! ### Pure-`Nat`/`SNat` Strip-Packing & Volume Infrastructure -/

def snatDiffNat (a b : SNat) : Nat :=
  (SNat.add b a.neg).absNat

lemma snatDiffNat_toReal {a b : SNat} (hle : SNat.leBool a b = true) :
    (snatDiffNat a b : ℝ) = b.toReal - a.toReal := by
  have hab : a.toReal ≤ b.toReal := SNat.leBool_sound hle
  have h1 : (SNat.add b a.neg).toReal = b.toReal - a.toReal := by
    rw [SNat.add_toReal, SNat.neg_toReal]; ring
  have hnn : 0 ≤ (SNat.add b a.neg).toReal := by linarith
  unfold snatDiffNat
  cases hz : SNat.add b a.neg with
  | p n =>
    rw [hz] at h1; simp only [SNat.absNat, SNat.toReal] at h1 ⊢; linarith
  | m n =>
    rw [hz] at h1 hnn
    have hnn' : (0 : ℝ) ≤ -(n : ℝ) := by simpa [SNat.toReal] using hnn
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    subst hn0
    have h0 : (SNat.m 0).toReal = 0 := by simp [SNat.toReal]
    rw [h0] at h1
    simp only [SNat.absNat, Nat.cast_zero]
    linarith

lemma ofReal_sub_scaled {a b : SNat} (hle : SNat.leBool a b = true) :
    ENNReal.ofReal (b.toReal / (IV_S : ℝ) - a.toReal / (IV_S : ℝ)) =
      ((snatDiffNat a b : Nat) : ℝ≥0∞) / (IV_S : ℝ≥0∞) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  rw [← sub_div, ← snatDiffNat_toReal hle, ENNReal.ofReal_div_of_pos hS]
  simp [ENNReal.ofReal_natCast]

lemma ofReal_sub_scaled10 {a b : SNat} (hle : SNat.leBool a b = true) :
    ENNReal.ofReal (10 * (b.toReal / (IV_S : ℝ)) - 10 * (a.toReal / (IV_S : ℝ))) =
      10 * (((snatDiffNat a b : Nat) : ℝ≥0∞) / (IV_S : ℝ≥0∞)) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have heq : 10 * (b.toReal / (IV_S : ℝ)) - 10 * (a.toReal / (IV_S : ℝ)) =
      10 * ((snatDiffNat a b : ℝ) / (IV_S : ℝ)) := by
    rw [snatDiffNat_toReal hle]; ring
  rw [heq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10), ENNReal.ofReal_div_of_pos hS]
  simp [ENNReal.ofReal_natCast]

def checkIVs1Disjoint : List (SNat × SNat) → Bool
  | [] => true
  | [(a, b)] => SNat.leBool a b
  | (a, b) :: (c, d) :: rest =>
      SNat.leBool a b && SNat.leBool b c && checkIVs1Disjoint ((c, d) :: rest)

def sumLen1 : List (SNat × SNat) → Nat
  | [] => 0
  | (a, b) :: rest => Nat.add (snatDiffNat a b) (sumLen1 rest)

noncomputable def unionIVs10 : List (SNat × SNat) → Set ℝ
  | [] => ∅
  | (a, b) :: rest => Ico (10 * (a.toReal / (IV_S : ℝ))) (10 * (b.toReal / (IV_S : ℝ))) ∪ unionIVs10 rest

lemma measurableSet_unionIVs10 : ∀ l, MeasurableSet (unionIVs10 l)
  | [] => MeasurableSet.empty
  | (_, _) :: rest => measurableSet_Ico.union (measurableSet_unionIVs10 rest)

lemma mem_unionIVs10_ge : ∀ {l : List (SNat × SNat)} {bound : SNat} {x : ℝ},
    checkIVs1Disjoint l = true →
    (match l with | [] => true | (a, _) :: _ => SNat.leBool bound a) = true →
    x ∈ unionIVs10 l → 10 * (bound.toReal / (IV_S : ℝ)) ≤ x
  | [], _, _, _, _, hx => by simp [unionIVs10] at hx
  | [(a, b)], bound, x, _, hb, hx => by
    simp only [unionIVs10, union_empty, mem_Ico] at hx
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    have hdiv := div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)
    linarith [hx.1]
  | (a, b) :: (c, d) :: rest, bound, x, hchk, hb, hx => by
    simp only [checkIVs1Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hab, hbc⟩, hrest⟩
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    simp only [unionIVs10, mem_union, mem_Ico] at hx
    rcases hx with hx1 | hx2
    · have hdiv := div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)
      linarith [hx1.1]
    · have h1 := mem_unionIVs10_ge hrest hbc hx2
      have hdiv := div_le_div_of_nonneg_right (le_trans (SNat.leBool_sound hb) (SNat.leBool_sound hab)) (le_of_lt hS)
      linarith

lemma volume_unionIVs10 : ∀ {l : List (SNat × SNat)},
    checkIVs1Disjoint l = true →
    volume (unionIVs10 l) = 10 * (((sumLen1 l : Nat) : ℝ≥0∞) / (IV_S : ℝ≥0∞))
  | [] => fun _ => by simp [unionIVs10, sumLen1]
  | [(a, b)] => fun hchk => by
    simp only [checkIVs1Disjoint] at hchk
    simp only [unionIVs10, union_empty, Real.volume_Ico, sumLen1, Nat.add_eq, Nat.add_zero]
    exact ofReal_sub_scaled10 hchk
  | (a, b) :: (c, d) :: rest => fun hchk => by
    simp only [checkIVs1Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hab, hbc⟩, hrest⟩
    have hdisj : Disjoint (Ico (10 * (a.toReal / (IV_S : ℝ))) (10 * (b.toReal / (IV_S : ℝ))))
        (unionIVs10 ((c, d) :: rest)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hge := mem_unionIVs10_ge hrest hbc hx2
      linarith [hx1.2]
    change volume (Ico (10 * (a.toReal / (IV_S : ℝ))) (10 * (b.toReal / (IV_S : ℝ))) ∪
      unionIVs10 ((c, d) :: rest)) = _
    rw [measure_union hdisj (measurableSet_unionIVs10 _), Real.volume_Ico,
      ofReal_sub_scaled10 hab, volume_unionIVs10 hrest]
    simp only [sumLen1, Nat.add_eq, Nat.cast_add, ENNReal.add_div, mul_add]

abbrev Strip2 := SNat × SNat × List (SNat × SNat)

def checkStrips2Disjoint : List Strip2 → Bool
  | [] => true
  | [(x0, x1, ys)] => SNat.leBool x0 x1 && checkIVs1Disjoint ys
  | (x0, x1, ys) :: (x2, x3, ys2) :: rest =>
      SNat.leBool x0 x1 && checkIVs1Disjoint ys && SNat.leBool x1 x2 &&
        checkStrips2Disjoint ((x2, x3, ys2) :: rest)

def sumArea2 : List Strip2 → Nat
  | [] => 0
  | (x0, x1, ys) :: rest => Nat.add (Nat.mul (snatDiffNat x0 x1) (sumLen1 ys)) (sumArea2 rest)

noncomputable def unionStrips2 : List Strip2 → Set (ℝ × ℝ)
  | [] => ∅
  | (x0, x1, ys) :: rest =>
      (Ico (x0.toReal / (IV_S : ℝ)) (x1.toReal / (IV_S : ℝ)) ×ˢ unionIVs10 ys) ∪ unionStrips2 rest

lemma measurableSet_unionStrips2 : ∀ l, MeasurableSet (unionStrips2 l)
  | [] => MeasurableSet.empty
  | (_, _, ys) :: rest =>
      (measurableSet_Ico.prod (measurableSet_unionIVs10 ys)).union (measurableSet_unionStrips2 rest)

lemma mem_unionStrips2_ge : ∀ {l : List Strip2} {bound : SNat} {p : ℝ × ℝ},
    checkStrips2Disjoint l = true →
    (match l with | [] => true | (x0, _, _) :: _ => SNat.leBool bound x0) = true →
    p ∈ unionStrips2 l → bound.toReal / (IV_S : ℝ) ≤ p.1
  | [], _, _, _, _, hp => by simp [unionStrips2] at hp
  | [(x0, x1, ys)], bound, p, _, hb, hp => by
    simp only [unionStrips2, union_empty, mem_prod, mem_Ico] at hp
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    exact le_trans (div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)) hp.1.1
  | (x0, x1, ys) :: (x2, x3, ys2) :: rest, bound, p, hchk, hb, hp => by
    simp only [checkStrips2Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hx01, _⟩, hx12⟩, hrest⟩
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    simp only [unionStrips2, mem_union, mem_prod, mem_Ico] at hp
    rcases hp with hp1 | hp2
    · exact le_trans (div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)) hp1.1.1
    · have h1 := mem_unionStrips2_ge hrest hx12 hp2
      exact le_trans (div_le_div_of_nonneg_right (le_trans (SNat.leBool_sound hb) (SNat.leBool_sound hx01)) (le_of_lt hS)) h1

lemma volume_unionStrips2 : ∀ {l : List Strip2},
    checkStrips2Disjoint l = true →
    volume (unionStrips2 l) =
      10 * ((sumArea2 l : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))
  | [] => fun _ => by simp [unionStrips2, sumArea2]
  | [(x0, x1, ys)] => fun hchk => by
    simp only [checkStrips2Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hx01, hys⟩
    simp only [unionStrips2, union_empty, sumArea2, Nat.add_eq, Nat.add_zero, Nat.mul_eq]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      ofReal_sub_scaled hx01, volume_unionIVs10 hys]
    have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
    have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
    rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
    ring
  | (x0, x1, ys) :: (x2, x3, ys2) :: rest => fun hchk => by
    simp only [checkStrips2Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hx01, hys⟩, hx12⟩, hrest⟩
    have hdisj : Disjoint
        (Ico (x0.toReal / (IV_S : ℝ)) (x1.toReal / (IV_S : ℝ)) ×ˢ unionIVs10 ys)
        (unionStrips2 ((x2, x3, ys2) :: rest)) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have hge := mem_unionStrips2_ge hrest hx12 hp2
      linarith [hp1.1.2]
    change volume ((Ico (x0.toReal / (IV_S : ℝ)) (x1.toReal / (IV_S : ℝ)) ×ˢ unionIVs10 ys) ∪
      unionStrips2 ((x2, x3, ys2) :: rest)) = _
    rw [measure_union hdisj (measurableSet_unionStrips2 _), volume_unionStrips2 hrest,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, ofReal_sub_scaled hx01,
      volume_unionIVs10 hys]
    have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
    have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
    simp only [sumArea2, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
    ring

abbrev Strip3 := SNat × SNat × List Strip2

def checkStrips3Disjoint : List Strip3 → Bool
  | [] => true
  | [(x0, x1, yz)] => SNat.leBool x0 x1 && checkStrips2Disjoint yz
  | (x0, x1, yz) :: (x2, x3, yz2) :: rest =>
      SNat.leBool x0 x1 && checkStrips2Disjoint yz && SNat.leBool x1 x2 &&
        checkStrips3Disjoint ((x2, x3, yz2) :: rest)

def sumVol3 : List Strip3 → Nat
  | [] => 0
  | (x0, x1, yz) :: rest => Nat.add (Nat.mul (snatDiffNat x0 x1) (sumArea2 yz)) (sumVol3 rest)

noncomputable def unionStrips2Scaled10 : List Strip2 → Set (ℝ × ℝ)
  | [] => ∅
  | (y0, y1, zs) :: rest =>
      (Ico (10 * (y0.toReal / (IV_S : ℝ))) (10 * (y1.toReal / (IV_S : ℝ))) ×ˢ unionIVs10 zs) ∪
        unionStrips2Scaled10 rest

lemma measurableSet_unionStrips2Scaled10 : ∀ l, MeasurableSet (unionStrips2Scaled10 l)
  | [] => MeasurableSet.empty
  | (_, _, zs) :: rest =>
      (measurableSet_Ico.prod (measurableSet_unionIVs10 zs)).union (measurableSet_unionStrips2Scaled10 rest)

lemma mem_unionStrips2Scaled10_ge : ∀ {l : List Strip2} {bound : SNat} {p : ℝ × ℝ},
    checkStrips2Disjoint l = true →
    (match l with | [] => true | (y0, _, _) :: _ => SNat.leBool bound y0) = true →
    p ∈ unionStrips2Scaled10 l → 10 * (bound.toReal / (IV_S : ℝ)) ≤ p.1
  | [], _, _, _, _, hp => by simp [unionStrips2Scaled10] at hp
  | [(y0, y1, zs)], bound, p, _, hb, hp => by
    simp only [unionStrips2Scaled10, union_empty, mem_prod, mem_Ico] at hp
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    have hdiv := div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)
    linarith [hp.1.1]
  | (y0, y1, zs) :: (y2, y3, zs2) :: rest, bound, p, hchk, hb, hp => by
    simp only [checkStrips2Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hy01, _⟩, hy12⟩, hrest⟩
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    simp only [unionStrips2Scaled10, mem_union, mem_prod, mem_Ico] at hp
    rcases hp with hp1 | hp2
    · have hdiv := div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)
      linarith [hp1.1.1]
    · have h1 := mem_unionStrips2Scaled10_ge hrest hy12 hp2
      have hdiv := div_le_div_of_nonneg_right (le_trans (SNat.leBool_sound hb) (SNat.leBool_sound hy01)) (le_of_lt hS)
      linarith

lemma volume_unionStrips2Scaled10 : ∀ {l : List Strip2},
    checkStrips2Disjoint l = true →
    volume (unionStrips2Scaled10 l) =
      100 * ((sumArea2 l : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))
  | [] => fun _ => by simp [unionStrips2Scaled10, sumArea2]
  | [(y0, y1, zs)] => fun hchk => by
    simp only [checkStrips2Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hy01, hzs⟩
    simp only [unionStrips2Scaled10, union_empty, sumArea2, Nat.add_eq, Nat.add_zero, Nat.mul_eq]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      ofReal_sub_scaled10 hy01, volume_unionIVs10 hzs]
    have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
    have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
    rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
    ring
  | (y0, y1, zs) :: (y2, y3, zs2) :: rest => fun hchk => by
    simp only [checkStrips2Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hy01, hzs⟩, hy12⟩, hrest⟩
    have hdisj : Disjoint
        (Ico (10 * (y0.toReal / (IV_S : ℝ))) (10 * (y1.toReal / (IV_S : ℝ))) ×ˢ unionIVs10 zs)
        (unionStrips2Scaled10 ((y2, y3, zs2) :: rest)) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have hge := mem_unionStrips2Scaled10_ge hrest hy12 hp2
      linarith [hp1.1.2]
    change volume ((Ico (10 * (y0.toReal / (IV_S : ℝ))) (10 * (y1.toReal / (IV_S : ℝ))) ×ˢ unionIVs10 zs) ∪
      unionStrips2Scaled10 ((y2, y3, zs2) :: rest)) = _
    rw [measure_union hdisj (measurableSet_unionStrips2Scaled10 _), volume_unionStrips2Scaled10 hrest,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, ofReal_sub_scaled10 hy01,
      volume_unionIVs10 hzs]
    have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
    have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
    simp only [sumArea2, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
    ring

noncomputable def unionStrips3 : List Strip3 → Set (ℝ × ℝ × ℝ)
  | [] => ∅
  | (x0, x1, yz) :: rest =>
      (Ico (x0.toReal / (IV_S : ℝ)) (x1.toReal / (IV_S : ℝ)) ×ˢ unionStrips2Scaled10 yz) ∪ unionStrips3 rest

lemma measurableSet_unionStrips3 : ∀ l, MeasurableSet (unionStrips3 l)
  | [] => MeasurableSet.empty
  | (_, _, yz) :: rest =>
      (measurableSet_Ico.prod (measurableSet_unionStrips2Scaled10 yz)).union (measurableSet_unionStrips3 rest)

lemma mem_unionStrips3_ge : ∀ {l : List Strip3} {bound : SNat} {p : ℝ × ℝ × ℝ},
    checkStrips3Disjoint l = true →
    (match l with | [] => true | (x0, _, _) :: _ => SNat.leBool bound x0) = true →
    p ∈ unionStrips3 l → bound.toReal / (IV_S : ℝ) ≤ p.1
  | [], _, _, _, _, hp => by simp [unionStrips3] at hp
  | [(x0, x1, yz)], bound, p, _, hb, hp => by
    simp only [unionStrips3, union_empty, mem_prod, mem_Ico] at hp
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    exact le_trans (div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)) hp.1.1
  | (x0, x1, yz) :: (x2, x3, yz2) :: rest, bound, p, hchk, hb, hp => by
    simp only [checkStrips3Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hx01, _⟩, hx12⟩, hrest⟩
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    simp only [unionStrips3, mem_union, mem_prod, mem_Ico] at hp
    rcases hp with hp1 | hp2
    · exact le_trans (div_le_div_of_nonneg_right (SNat.leBool_sound hb) (le_of_lt hS)) hp1.1.1
    · have h1 := mem_unionStrips3_ge hrest hx12 hp2
      exact le_trans (div_le_div_of_nonneg_right (le_trans (SNat.leBool_sound hb) (SNat.leBool_sound hx01)) (le_of_lt hS)) h1

lemma volume_unionStrips3 : ∀ {l : List Strip3},
    checkStrips3Disjoint l = true →
    volume (unionStrips3 l) =
      100 * ((sumVol3 l : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))
  | [] => fun _ => by simp [unionStrips3, sumVol3]
  | [(x0, x1, yz)] => fun hchk => by
    simp only [checkStrips3Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hx01, hyz⟩
    simp only [unionStrips3, union_empty, sumVol3, Nat.add_eq, Nat.add_zero, Nat.mul_eq]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      ofReal_sub_scaled hx01, volume_unionStrips2Scaled10 hyz]
    have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
    have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
    have hS2_0 : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ 0 := mul_ne_zero hS0 hS0
    have hS2_t : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hSt hSt
    rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hS2_0) (Or.inl hS2_t), ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
    ring
  | (x0, x1, yz) :: (x2, x3, yz2) :: rest => fun hchk => by
    simp only [checkStrips3Disjoint, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hx01, hyz⟩, hx12⟩, hrest⟩
    have hdisj : Disjoint
        (Ico (x0.toReal / (IV_S : ℝ)) (x1.toReal / (IV_S : ℝ)) ×ˢ unionStrips2Scaled10 yz)
        (unionStrips3 ((x2, x3, yz2) :: rest)) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have hge := mem_unionStrips3_ge hrest hx12 hp2
      linarith [hp1.1.2]
    change volume ((Ico (x0.toReal / (IV_S : ℝ)) (x1.toReal / (IV_S : ℝ)) ×ˢ unionStrips2Scaled10 yz) ∪
      unionStrips3 ((x2, x3, yz2) :: rest)) = _
    rw [measure_union hdisj (measurableSet_unionStrips3 _), volume_unionStrips3 hrest,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, ofReal_sub_scaled hx01,
      volume_unionStrips2Scaled10 hyz]
    have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
    have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
    have hS2_0 : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ 0 := mul_ne_zero hS0 hS0
    have hS2_t : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hSt hSt
    simp only [sumVol3, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hS2_0) (Or.inl hS2_t),
      ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
    ring

/-! ### Generic Inclusion Checkers via `evalPolyCenteredHi` -/

def checkStrip2Poly (p dpU dpV dpW1 dpW2 : Poly) (thresh : SNat) (halfAngle : Bool)
    (yLim : Option SNat) (s : Strip2) : Bool :=
  let (x0, x1, ys) := s
  let Ix : IV := if halfAngle then ⟨SNat.divFloor x0 2, SNat.divCeil x1 2⟩ else ⟨x0, x1⟩
  let sc := ivSinCosTight Ix
  let Iu := sc.1
  let Iv := IV.sub (IV.const (SNat.p 1)) sc.2
  SNat.leBool (SNat.m 3140000) x0 && SNat.leBool x1 (SNat.p 3140000) &&
    ys.all (fun (y0, y1) =>
      let yOk := match yLim with
        | none => true
        | some lim => SNat.leBool lim.neg y0 && SNat.leBool y1 lim
      yOk && SNat.leBool (evalPolyCenteredHi p dpU dpV dpW1 dpW2 Iu Iv ⟨y0, y1⟩ (IV.const (SNat.p 0))) thresh)

lemma mem_unionIVs10_imp {ys : List (SNat × SNat)} {y : ℝ}
    (hy : y ∈ unionIVs10 ys) :
    ∃ y0 y1, (y0, y1) ∈ ys ∧ (⟨y0, y1⟩ : IV).mem (y / 10) := by
  induction ys with
  | nil => simp [unionIVs10] at hy
  | cons hd tl ih =>
    rcases hd with ⟨y0, y1⟩
    simp only [unionIVs10, mem_union, mem_Ico] at hy
    rcases hy with h1 | h2
    · refine ⟨y0, y1, List.mem_cons_self .., ?_⟩
      unfold IV.mem; constructor <;> linarith
    · rcases ih h2 with ⟨a, b, hmem, hiv⟩
      exact ⟨a, b, List.mem_cons_of_mem _ hmem, hiv⟩

def yBoundProp (yLim : Option SNat) (y : ℝ) : Prop :=
  match yLim with
  | none => True
  | some lim => |y| ≤ 10 * (lim.toReal / (IV_S : ℝ))

lemma unionStrips2_subset_poly (p : Poly) (thresh : SNat) (halfAngle : Bool) (yLim : Option SNat)
    (l : List Strip2)
    (hchk : l.all (checkStrip2Poly p (polyPartialU p) (polyPartialV p) (polyPartialW1 p) (polyPartialW2 p)
      thresh halfAngle yLim) = true) :
    ∀ q ∈ unionStrips2 l,
      |q.1| < Real.pi ∧
      yBoundProp yLim q.2 ∧
      (if halfAngle then evalPoly p (Real.sin (q.1 / 2)) (1 - Real.cos (q.1 / 2)) (q.2 / 10) 0
       else evalPoly p (Real.sin q.1) (1 - Real.cos q.1) (q.2 / 10) 0) ≤ thresh.toReal / (IV_S : ℝ) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  induction l with
  | nil => intro q hq; simp [unionStrips2] at hq
  | cons hd tl ih =>
    rcases hd with ⟨x0, x1, ys⟩
    simp only [List.all_cons, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhd, htl⟩
    intro q hq
    simp only [unionStrips2, mem_union] at hq
    rcases hq with hq1 | hq2
    · rcases hq1 with ⟨hx, hy⟩
      simp only [mem_Ico] at hx
      unfold checkStrip2Poly at hhd
      simp only [Bool.and_eq_true] at hhd
      rcases hhd with ⟨⟨hxlo, hxhi⟩, hys_ok⟩
      have hxloR := SNat.leBool_sound hxlo
      have hxhiR := SNat.leBool_sound hxhi
      simp only [snat_p_toReal, snat_m_toReal, Nat.cast_ofNat] at hxloR hxhiR
      have hq1_lo : -(3140000 : ℝ) / (IV_S : ℝ) ≤ q.1 :=
        le_trans (div_le_div_of_nonneg_right hxloR (le_of_lt hS)) hx.1
      have hq1_hi : q.1 ≤ (3140000 : ℝ) / (IV_S : ℝ) :=
        le_trans (le_of_lt hx.2) (div_le_div_of_nonneg_right hxhiR (le_of_lt hS))
      norm_num [IV_S] at hq1_lo hq1_hi
      have habs_q1 : |q.1| < Real.pi := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      rcases mem_unionIVs10_imp hy with ⟨y0, y1, hy_mem, hy_iv⟩
      have hy_chk := List.all_eq_true.mp hys_ok (y0, y1) hy_mem
      simp only [Bool.and_eq_true] at hy_chk
      rcases hy_chk with ⟨hyLimOk, hv_ok⟩
      have hyLimProp : yBoundProp yLim q.2 := by
        cases yLim with
        | none => trivial
        | some lim =>
          dsimp only [yBoundProp]
          simp only [Bool.and_eq_true] at hyLimOk
          have h1 := SNat.leBool_sound hyLimOk.1
          have h2 := SNat.leBool_sound hyLimOk.2
          rw [SNat.neg_toReal] at h1
          have d1 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
          have d2 := div_le_div_of_nonneg_right h2 (le_of_lt hS)
          rw [neg_div] at d1
          rw [abs_le]; constructor <;> linarith [hy_iv.1, hy_iv.2]
      have hzero : (IV.const (SNat.p 0)).mem 0 := by simpa [SNat.toReal] using IV.mem_const (SNat.p 0)
      have hvR := div_le_div_of_nonneg_right (SNat.leBool_sound hv_ok) (le_of_lt hS)
      refine ⟨habs_q1, hyLimProp, ?_⟩
      cases halfAngle
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvR ⊢
        have hx_iv : (⟨x0, x1⟩ : IV).mem q.1 := ⟨hx.1, le_of_lt hx.2⟩
        have hsc := mem_ivSinCosTight hx_iv (by rw [abs_le]; exact ⟨by linarith, by linarith⟩)
        have hv_iv := IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hsc.2
        exact le_trans (evalPoly_le_centeredHi p hsc.1 hv_iv hy_iv hzero) hvR
      · simp only [↓reduceIte] at hvR ⊢
        have hfl := SNat.divFloor_le x0 (by norm_num : 0 < 2)
        have hcl := SNat.le_divCeil x1 (by norm_num : 0 < 2)
        have hx_iv : (⟨SNat.divFloor x0 2, SNat.divCeil x1 2⟩ : IV).mem (q.1 / 2) := by
          unfold IV.mem
          constructor
          · calc (SNat.divFloor x0 2).toReal / IV_S ≤ (x0.toReal / 2) / IV_S :=
                  div_le_div_of_nonneg_right hfl (le_of_lt hS)
              _ = (x0.toReal / IV_S) / 2 := by ring
              _ ≤ q.1 / 2 := by linarith [hx.1]
          · calc q.1 / 2 ≤ (x1.toReal / IV_S) / 2 := by linarith [hx.2]
              _ = (x1.toReal / 2) / IV_S := by ring
              _ ≤ (SNat.divCeil x1 2).toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
        have hsc := mem_ivSinCosTight hx_iv (by rw [abs_le]; exact ⟨by linarith, by linarith⟩)
        have hv_iv := IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hsc.2
        exact le_trans (evalPoly_le_centeredHi p hsc.1 hv_iv hy_iv hzero) hvR
    · exact ih htl q hq2

def checkStrip3Poly (p dpU dpV dpW1 dpW2 : Poly) (thresh : SNat) (s : Strip3) : Bool :=
  let (x0, x1, ys) := s
  let sc := ivSinCosTight ⟨x0, x1⟩
  let Iu := sc.1
  let Iv := IV.sub (IV.const (SNat.p 1)) sc.2
  SNat.leBool (SNat.m 3140000) x0 && SNat.leBool x1 (SNat.p 3140000) &&
    ys.all (fun (y0, y1, zs) =>
      zs.all (fun (z0, z1) =>
        SNat.leBool (evalPolyCenteredHi p dpU dpV dpW1 dpW2 Iu Iv ⟨y0, y1⟩ ⟨z0, z1⟩) thresh))

lemma mem_unionStrips2Scaled10_imp {ys : List Strip2} {q : ℝ × ℝ}
    (hq : q ∈ unionStrips2Scaled10 ys) :
    ∃ y0 y1 zs z0 z1, (y0, y1, zs) ∈ ys ∧ (z0, z1) ∈ zs ∧
      (⟨y0, y1⟩ : IV).mem (q.1 / 10) ∧ (⟨z0, z1⟩ : IV).mem (q.2 / 10) := by
  induction ys with
  | nil => simp [unionStrips2Scaled10] at hq
  | cons hd tl ih =>
    rcases hd with ⟨y0, y1, zs⟩
    simp only [unionStrips2Scaled10, mem_union] at hq
    rcases hq with h1 | h2
    · rcases h1 with ⟨hy, hz⟩
      simp only [mem_Ico] at hy
      rcases mem_unionIVs10_imp hz with ⟨z0, z1, hzm, hzi⟩
      refine ⟨y0, y1, zs, z0, z1, List.mem_cons_self .., hzm, ?_, hzi⟩
      unfold IV.mem; constructor <;> linarith
    · rcases ih h2 with ⟨a, b, zs', c, d, hm1, hm2, hi1, hi2⟩
      exact ⟨a, b, zs', c, d, List.mem_cons_of_mem _ hm1, hm2, hi1, hi2⟩

lemma unionStrips3_subset_V3 (l : List Strip3)
    (hchk : l.all (checkStrip3Poly p3_V_int (polyPartialU p3_V_int) (polyPartialV p3_V_int)
      (polyPartialW1 p3_V_int) (polyPartialW2 p3_V_int) (SNat.p (Nat.mul 9700 IV_S))) = true) :
    unionStrips3 l ⊆ SOS_RoA_3 := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  induction l with
  | nil => intro p hp; simp [unionStrips3] at hp
  | cons hd tl ih =>
    rcases hd with ⟨x0, x1, ys⟩
    simp only [List.all_cons, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhd, htl⟩
    intro p hp
    simp only [unionStrips3, mem_union] at hp
    rcases hp with hp1 | hp2
    · rcases hp1 with ⟨hx, hyz⟩
      simp only [mem_Ico] at hx
      unfold checkStrip3Poly at hhd
      simp only [Bool.and_eq_true] at hhd
      rcases hhd with ⟨⟨hxlo, hxhi⟩, hys_ok⟩
      have hxloR := SNat.leBool_sound hxlo
      have hxhiR := SNat.leBool_sound hxhi
      simp only [snat_p_toReal, snat_m_toReal, Nat.cast_ofNat] at hxloR hxhiR
      have hp1_lo : -(3140000 : ℝ) / (IV_S : ℝ) ≤ p.1 :=
        le_trans (div_le_div_of_nonneg_right hxloR (le_of_lt hS)) hx.1
      have hp1_hi : p.1 ≤ (3140000 : ℝ) / (IV_S : ℝ) :=
        le_trans (le_of_lt hx.2) (div_le_div_of_nonneg_right hxhiR (le_of_lt hS))
      norm_num [IV_S] at hp1_lo hp1_hi
      have habs : |p.1| < Real.pi := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      rcases mem_unionStrips2Scaled10_imp hyz with ⟨y0, y1, zs, z0, z1, hym, hzm, hyi, hzi⟩
      have h1 := List.all_eq_true.mp hys_ok (y0, y1, zs) hym
      have h2 := List.all_eq_true.mp h1 (z0, z1) hzm
      have hsc := mem_ivSinCosTight (Iθ := ⟨x0, x1⟩) ⟨hx.1, le_of_lt hx.2⟩
        (by rw [abs_le]; exact ⟨by linarith, by linarith⟩)
      have hv_iv := IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hsc.2
      have hpoly := evalPoly_le_centeredHi p3_V_int hsc.1 hv_iv hyi hzi
      have hvR := div_le_div_of_nonneg_right (SNat.leBool_sound h2) (le_of_lt hS)
      simp only [snat_p_toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hvR
      have hV3 : V3 p.1 p.2.1 p.2.2 ≤ 97 / 100 := by
        unfold V3 p3_DV; have hle := le_trans hpoly hvR
        have hr : ((9700 : ℝ) * (IV_S : ℝ)) / (IV_S : ℝ) = 9700 := by field_simp [ne_of_gt hS]
        rw [hr] at hle; linarith
      exact ⟨habs, hV3⟩
    · exact ih htl hp2

/-! ### Outer Strip-Cover Infrastructure for CEF / NEF Volume Upper Bounds -/

def checkContig1 : SNat → SNat → List (SNat × SNat × Nat × Nat × Nat) → Bool
  | cur, stop, [] => SNat.leBool stop cur
  | cur, stop, (a, b, _, _, _) :: rest =>
      SNat.leBool a cur && SNat.leBool a b && checkContig1 b stop rest

def checkContig2 : SNat → SNat → List (SNat × SNat × Nat) → Bool
  | cur, stop, [] => SNat.leBool stop cur
  | cur, stop, (a, b, _) :: rest =>
      SNat.leBool a cur && SNat.leBool a b && checkContig2 b stop rest

def sumCover1 : List (SNat × SNat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (a, b, W, _, _) :: rest => Nat.add (Nat.mul (snatDiffNat a b) (Nat.mul 2 W)) (sumCover1 rest)

noncomputable def unionCover1 : List (SNat × SNat × Nat × Nat × Nat) → Set (ℝ × ℝ)
  | [] => ∅
  | (a, b, W, _, _) :: rest =>
      (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ
        Icc (-((W : ℝ) / 1000)) ((W : ℝ) / 1000)) ∪ unionCover1 rest

lemma volume_unionCover1_le : ∀ {l : List (SNat × SNat × Nat × Nat × Nat)},
    (l.all fun (a, b, _, _, _) => SNat.leBool a b) = true →
    volume (unionCover1 l) ≤ ((sumCover1 l : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)
  | [] => fun _ => by simp [unionCover1, sumCover1]
  | (a, b, W, _, _) :: rest => fun hchk => by
    simp only [List.all_cons, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hab, hrest⟩
    have h1 := measure_union_le (μ := volume)
      (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ Icc (-((W : ℝ) / 1000)) ((W : ℝ) / 1000))
      (unionCover1 rest)
    have hbox : volume (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ
        Icc (-((W : ℝ) / 1000)) ((W : ℝ) / 1000)) =
        (((Nat.mul (snatDiffNat a b) (Nat.mul 2 W) : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ofReal_sub_scaled hab]
      have hw : (W : ℝ) / 1000 - -((W : ℝ) / 1000) = ((Nat.mul 2 W : Nat) : ℝ) / 1000 := by
        simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hw, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000), ENNReal.ofReal_natCast]
      simp only [ENNReal.ofReal_ofNat, Nat.mul_eq, Nat.cast_mul]
      have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
      have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
      ring
    calc volume (unionCover1 ((a, b, W, _, _) :: rest))
        ≤ _ := h1
      _ ≤ _ := add_le_add (le_of_eq hbox) (volume_unionCover1_le hrest)
      _ = ((sumCover1 ((a, b, W, _, _) :: rest) : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000) := by
        simp only [sumCover1, Nat.add_eq, Nat.cast_add, ENNReal.add_div]

def sumCover2 : List (SNat × SNat × Nat) → Nat
  | [] => 0
  | (a, b, W) :: rest => Nat.add (Nat.mul (snatDiffNat a b) (Nat.mul 2 W)) (sumCover2 rest)

noncomputable def unionCover2 : List (SNat × SNat × Nat) → Set (ℝ × ℝ)
  | [] => ∅
  | (a, b, W) :: rest =>
      (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ
        Icc (-((W : ℝ) / 1000)) ((W : ℝ) / 1000)) ∪ unionCover2 rest

lemma volume_unionCover2_le : ∀ {l : List (SNat × SNat × Nat)},
    (l.all fun (a, b, _) => SNat.leBool a b) = true →
    volume (unionCover2 l) ≤ ((sumCover2 l : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)
  | [] => fun _ => by simp [unionCover2, sumCover2]
  | (a, b, W) :: rest => fun hchk => by
    simp only [List.all_cons, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hab, hrest⟩
    have h1 := measure_union_le (μ := volume)
      (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ Icc (-((W : ℝ) / 1000)) ((W : ℝ) / 1000))
      (unionCover2 rest)
    have hbox : volume (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ
        Icc (-((W : ℝ) / 1000)) ((W : ℝ) / 1000)) =
        (((Nat.mul (snatDiffNat a b) (Nat.mul 2 W) : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ofReal_sub_scaled hab]
      have hw : (W : ℝ) / 1000 - -((W : ℝ) / 1000) = ((Nat.mul 2 W : Nat) : ℝ) / 1000 := by
        simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hw, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000), ENNReal.ofReal_natCast]
      simp only [ENNReal.ofReal_ofNat, Nat.mul_eq, Nat.cast_mul]
      have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
      have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
      ring
    calc volume (unionCover2 ((a, b, W) :: rest))
        ≤ _ := h1
      _ ≤ _ := add_le_add (le_of_eq hbox) (volume_unionCover2_le hrest)
      _ = ((sumCover2 ((a, b, W) :: rest) : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000) := by
        simp only [sumCover2, Nat.add_eq, Nat.cast_add, ENNReal.add_div]

def sumCover3 : List (SNat × SNat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (a, b, _, W1, W2) :: rest =>
      Nat.add (Nat.mul (snatDiffNat a b) (Nat.mul 4 (Nat.mul W1 W2))) (sumCover3 rest)

noncomputable def unionCover3 : List (SNat × SNat × Nat × Nat × Nat) → Set (ℝ × ℝ × ℝ)
  | [] => ∅
  | (a, b, _, W1, W2) :: rest =>
      (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ
        (Icc (-((W1 : ℝ) / 1000)) ((W1 : ℝ) / 1000) ×ˢ Icc (-((W2 : ℝ) / 1000)) ((W2 : ℝ) / 1000))) ∪
        unionCover3 rest

lemma volume_unionCover3_le : ∀ {l : List (SNat × SNat × Nat × Nat × Nat)},
    (l.all fun (a, b, _, _, _) => SNat.leBool a b) = true →
    volume (unionCover3 l) ≤ ((sumCover3 l : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000000)
  | [] => fun _ => by simp [unionCover3, sumCover3]
  | (a, b, W, W1, W2) :: rest => fun hchk => by
    simp only [List.all_cons, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hab, hrest⟩
    have h1 := measure_union_le (μ := volume)
      (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ
        (Icc (-((W1 : ℝ) / 1000)) ((W1 : ℝ) / 1000) ×ˢ Icc (-((W2 : ℝ) / 1000)) ((W2 : ℝ) / 1000)))
      (unionCover3 rest)
    have hbox : volume (Icc (a.toReal / (IV_S : ℝ)) (b.toReal / (IV_S : ℝ)) ×ˢ
        (Icc (-((W1 : ℝ) / 1000)) ((W1 : ℝ) / 1000) ×ˢ Icc (-((W2 : ℝ) / 1000)) ((W2 : ℝ) / 1000))) =
        (((Nat.mul (snatDiffNat a b) (Nat.mul 4 (Nat.mul W1 W2)) : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000000)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, ofReal_sub_scaled hab]
      have hw1 : (W1 : ℝ) / 1000 - -((W1 : ℝ) / 1000) = ((Nat.mul 2 W1 : Nat) : ℝ) / 1000 := by
        simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
      have hw2 : (W2 : ℝ) / 1000 - -((W2 : ℝ) / 1000) = ((Nat.mul 2 W2 : Nat) : ℝ) / 1000 := by
        simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hw1, hw2, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
      simp only [ENNReal.ofReal_ofNat, Nat.mul_eq, Nat.cast_mul]
      have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
      have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
      have h1000_0 : (1000 : ℝ≥0∞) ≠ 0 := by norm_num
      have h1000_t : (1000 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have hmil : (1000000 : ℝ≥0∞) = 1000 * 1000 := by norm_num
      rw [hmil, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt),
        ENNReal.mul_inv (Or.inl h1000_0) (Or.inl h1000_t)]
      ring
    calc volume (unionCover3 ((a, b, W, W1, W2) :: rest))
        ≤ _ := h1
      _ ≤ _ := add_le_add (le_of_eq hbox) (volume_unionCover3_le hrest)
      _ = ((sumCover3 ((a, b, W, W1, W2) :: rest) : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000000) := by
        simp only [sumCover3, Nat.add_eq, Nat.cast_add, ENNReal.add_div]

/-! ### Certified RoA Box Lists & Outer Strip Covers -/

def p1PhysStrips : List Strip2 := [
  (SNat.m 2616668, SNat.m 2442224, [(SNat.m 292431, SNat.m 151109), (SNat.m 151109, SNat.p 185681), (SNat.p 185681, SNat.p 680333), (SNat.p 680333, SNat.p 1157473), (SNat.p 1157473, SNat.p 1464953), (SNat.p 1464953, SNat.p 1569993)]),
  (SNat.m 2442224, SNat.m 2267780, [(SNat.m 586593, SNat.m 392776), (SNat.m 392776, SNat.p 120368), (SNat.p 120368, SNat.p 889666), (SNat.p 889666, SNat.p 1557084), (SNat.p 1557084, SNat.p 1569999)]),
  (SNat.m 2267780, SNat.m 2093336, [(SNat.m 796352, SNat.m 557588), (SNat.m 557588, SNat.p 80012), (SNat.p 80012, SNat.p 1015266), (SNat.p 1015266, SNat.p 1569966)]),
  (SNat.m 2093336, SNat.m 1918892, [(SNat.m 983051, SNat.m 718669), (SNat.m 718669, SNat.m 11500), (SNat.m 11500, SNat.p 1046666), (SNat.p 1046666, SNat.p 1569968)]),
  (SNat.m 1918892, SNat.m 1744448, [(SNat.m 1164897, SNat.m 892425), (SNat.m 892425, SNat.m 173058), (SNat.m 173058, SNat.p 973400), (SNat.p 973400, SNat.p 1569963)]),
  (SNat.m 1744448, SNat.m 1570004, [(SNat.m 1348105, SNat.m 1081194), (SNat.m 1081194, SNat.m 378701), (SNat.m 378701, SNat.p 858266), (SNat.p 858266, SNat.p 1569956)]),
  (SNat.m 1570004, SNat.m 1395560, [(SNat.m 1536165, SNat.m 1285707), (SNat.m 1285707, SNat.m 620188), (SNat.m 620188, SNat.p 722200), (SNat.p 722200, SNat.p 1569948)]),
  (SNat.m 1395560, SNat.m 1221116, [(SNat.m 1569994, SNat.m 1471109), (SNat.m 1471109, SNat.m 806089), (SNat.m 806089, SNat.p 607066), (SNat.p 607066, SNat.p 1569941)]),
  (SNat.m 1221116, SNat.m 1046672, [(SNat.m 1569963, SNat.m 962470), (SNat.m 962470, SNat.p 523333), (SNat.p 523333, SNat.p 1569936)]),
  (SNat.m 1046672, SNat.m 872228, [(SNat.m 1569972, SNat.m 1108348), (SNat.m 1108348, SNat.p 481466), (SNat.p 481466, SNat.p 1569933)]),
  (SNat.m 872228, SNat.m 697784, [(SNat.m 1569982, SNat.m 1264600), (SNat.m 1264600, SNat.p 450066), (SNat.p 450066, SNat.p 1569931)]),
  (SNat.m 697784, SNat.m 523340, [(SNat.m 1569994, SNat.m 1460922), (SNat.m 1460922, SNat.p 376800), (SNat.p 376800, SNat.p 1569927)]),
  (SNat.m 523340, SNat.m 348896, [(SNat.m 1569889, SNat.p 261666), (SNat.p 261666, SNat.p 1569920)]),
  (SNat.m 348896, SNat.m 174452, [(SNat.m 1569898, SNat.p 104666), (SNat.p 104666, SNat.p 1569910)]),
  (SNat.m 174452, SNat.m 8, [(SNat.m 1569905, SNat.p 0), (SNat.p 0, SNat.p 1569904)]),
  (SNat.m 8, SNat.p 174436, [(SNat.m 1569905, SNat.p 0), (SNat.p 0, SNat.p 1569904)]),
  (SNat.p 174436, SNat.p 348880, [(SNat.m 1569913, SNat.m 136067), (SNat.m 136067, SNat.p 1569895)]),
  (SNat.p 348880, SNat.p 523324, [(SNat.m 1569923, SNat.m 303534), (SNat.m 303534, SNat.p 1387722), (SNat.p 1387722, SNat.p 1569988)]),
  (SNat.p 523324, SNat.p 697768, [(SNat.m 1569933, SNat.m 471000), (SNat.m 471000, SNat.p 1127087), (SNat.p 1127087, SNat.p 1496051), (SNat.p 1496051, SNat.p 1538597)]),
  (SNat.p 697768, SNat.p 872212, [(SNat.m 1569944, SNat.m 638467), (SNat.m 638467, SNat.p 856480), (SNat.p 856480, SNat.p 1244952), (SNat.p 1244952, SNat.p 1313313)]),
  (SNat.p 872212, SNat.p 1046656, [(SNat.m 1569954, SNat.m 805934), (SNat.m 805934, SNat.p 523364), (SNat.p 523364, SNat.p 947797), (SNat.p 947797, SNat.p 1037785)]),
  (SNat.p 1046656, SNat.p 1221100, [(SNat.m 1569963, SNat.m 962934), (SNat.m 962934, SNat.p 176416), (SNat.p 176416, SNat.p 643873), (SNat.p 643873, SNat.p 748109)]),
  (SNat.p 1221100, SNat.p 1395544, [(SNat.m 1569972, SNat.m 1109467), (SNat.m 1109467, SNat.m 154269), (SNat.m 154269, SNat.p 338244), (SNat.p 338244, SNat.p 458877)]),
  (SNat.p 1395544, SNat.p 1569988, [(SNat.m 1569979, SNat.m 1224600), (SNat.m 1224600, SNat.m 459674), (SNat.m 459674, SNat.p 18682), (SNat.p 18682, SNat.p 169731)]),
  (SNat.p 1569988, SNat.p 1744432, [(SNat.m 1569984, SNat.m 1297867), (SNat.m 1297867, SNat.m 711280), (SNat.m 711280, SNat.m 317470), (SNat.m 317470, SNat.m 147570)]),
  (SNat.p 1744432, SNat.p 1918876, [(SNat.m 1569985, SNat.m 1318800), (SNat.m 1318800, SNat.m 928540), (SNat.m 928540, SNat.m 650406), (SNat.m 650406, SNat.m 501848)]),
  (SNat.p 1918876, SNat.p 2093320, [(SNat.m 1569998, SNat.m 1536927), (SNat.m 1536927, SNat.m 1427806), (SNat.m 1427806, SNat.m 1297867), (SNat.m 1297867, SNat.m 1172219), (SNat.m 1172219, SNat.m 1066771), (SNat.m 1066771, SNat.m 988163)])
]

def p1FullStrips : List Strip2 := [
  (SNat.m 2616668, SNat.m 2442224, [(SNat.m 293808, SNat.m 154831), (SNat.m 154831, SNat.p 178360), (SNat.p 178360, SNat.p 672000), (SNat.p 672000, SNat.p 1150490), (SNat.p 1150490, SNat.p 1460734), (SNat.p 1460734, SNat.p 1639456)]),
  (SNat.m 2442224, SNat.m 2267780, [(SNat.m 586830, SNat.m 393470), (SNat.m 393470, SNat.p 118758), (SNat.p 118758, SNat.p 888000), (SNat.p 888000, SNat.p 1555970), (SNat.p 1555970, SNat.p 1991387), (SNat.p 1991387, SNat.p 2250467)]),
  (SNat.m 2267780, SNat.m 2093336, [(SNat.m 797530, SNat.m 561076), (SNat.m 561076, SNat.p 72265), (SNat.p 72265, SNat.p 1008000), (SNat.p 1008000, SNat.p 1770264), (SNat.p 1770264, SNat.p 2280041), (SNat.p 2280041, SNat.p 2592895)]),
  (SNat.m 2093336, SNat.m 1918892, [(SNat.m 984871, SNat.m 723988), (SNat.m 723988, SNat.m 25032), (SNat.m 25032, SNat.p 1032000), (SNat.p 1032000, SNat.p 1857020), (SNat.p 1857020, SNat.p 2416919), (SNat.p 2416919, SNat.p 2762965)]),
  (SNat.m 1918892, SNat.m 1744448, [(SNat.m 1163520, SNat.m 888368), (SNat.m 888368, SNat.m 162865), (SNat.m 162865, SNat.p 984000), (SNat.p 984000, SNat.p 1863075), (SNat.p 1863075, SNat.p 2457374), (SNat.p 2457374, SNat.p 2826748)]),
  (SNat.m 1744448, SNat.m 1570004, [(SNat.m 1347327, SNat.m 1078912), (SNat.m 1078912, SNat.m 373177), (SNat.m 373177, SNat.p 864000), (SNat.p 864000, SNat.p 1810742), (SNat.p 1810742, SNat.p 2442952), (SNat.p 2442952, SNat.p 2833910)]),
  (SNat.m 1570004, SNat.m 1395560, [(SNat.m 1536464, SNat.m 1286610), (SNat.m 1286610, SNat.m 622381), (SNat.m 622381, SNat.p 720000), (SNat.p 720000, SNat.p 1750049), (SNat.p 1750049, SNat.p 2412936), (SNat.p 2412936, SNat.p 2822817)]),
  (SNat.m 1395560, SNat.m 1221116, [(SNat.m 1720733, SNat.m 1472753), (SNat.m 1472753, SNat.m 810105), (SNat.m 810105, SNat.p 600000), (SNat.p 600000, SNat.p 1721849), (SNat.p 1721849, SNat.p 2419468), (SNat.p 2419468, SNat.p 2829625)]),
  (SNat.m 1221116, SNat.m 1046672, [(SNat.m 1908226, SNat.m 1649705), (SNat.m 1649705, SNat.m 959946), (SNat.m 959946, SNat.p 528000), (SNat.p 528000, SNat.p 1741937), (SNat.p 1741937, SNat.p 2465743), (SNat.p 2465743, SNat.p 2851805)]),
  (SNat.m 1046672, SNat.m 872228, [(SNat.m 2109600, SNat.m 1836094), (SNat.m 1836094, SNat.m 1109110), (SNat.m 1109110, SNat.p 480000), (SNat.p 480000, SNat.p 1791128), (SNat.p 1791128, SNat.p 2511857), (SNat.p 2511857, SNat.p 2858733)]),
  (SNat.m 872228, SNat.m 697784, [(SNat.m 2330167, SNat.m 2036557), (SNat.m 2036557, SNat.m 1261384), (SNat.m 1261384, SNat.p 456000), (SNat.p 456000, SNat.p 1860531), (SNat.p 1860531, SNat.p 2550304), (SNat.p 2550304, SNat.p 2831292)]),
  (SNat.m 697784, SNat.m 523340, [(SNat.m 2575595, SNat.m 2268030), (SNat.m 2268030, SNat.m 1457005), (SNat.m 1457005, SNat.p 384000), (SNat.p 384000, SNat.p 1907136), (SNat.p 1907136, SNat.p 2550013), (SNat.p 2550013, SNat.p 2759453)]),
  (SNat.m 523340, SNat.m 348896, [(SNat.m 2814590, SNat.m 2524538), (SNat.m 2524538, SNat.m 1692174), (SNat.m 1692174, SNat.p 264000), (SNat.p 264000, SNat.p 1931431), (SNat.p 1931431, SNat.p 2508532), (SNat.p 2508532, SNat.p 2648028)]),
  (SNat.m 348896, SNat.m 174452, [(SNat.m 3048488, SNat.m 2776692), (SNat.m 2776692, SNat.m 1956475), (SNat.m 1956475, SNat.p 96000), (SNat.p 96000, SNat.p 1935110), (SNat.p 1935110, SNat.p 2428249), (SNat.p 2428249, SNat.p 2495995)]),
  (SNat.m 174452, SNat.m 8, [(SNat.m 3256105, SNat.m 2992009), (SNat.m 2992009, SNat.m 2175725), (SNat.m 2175725, SNat.p 0), (SNat.p 0, SNat.p 1945596), (SNat.p 1945596, SNat.p 2319380), (SNat.p 2319380, SNat.p 2351998)]),
  (SNat.m 8, SNat.p 174436, [(SNat.m 3350940, SNat.m 3056924), (SNat.m 3056924, SNat.m 2203635), (SNat.m 2203635, SNat.p 0), (SNat.p 0, SNat.p 1813930), (SNat.p 1813930, SNat.p 2146269), (SNat.p 2146269, SNat.p 2159999)]),
  (SNat.p 174436, SNat.p 348880, [(SNat.m 3296421, SNat.m 2947513), (SNat.m 2947513, SNat.m 2096344), (SNat.m 2096344, SNat.m 144000), (SNat.m 144000, SNat.p 1611702), (SNat.p 1611702, SNat.p 1938662), (SNat.p 1938662, SNat.p 1967998)]),
  (SNat.p 348880, SNat.p 523324, [(SNat.m 3170346, SNat.m 2799935), (SNat.m 2799935, SNat.m 1995098), (SNat.m 1995098, SNat.m 312000), (SNat.m 312000, SNat.p 1385407), (SNat.p 1385407, SNat.p 1722374), (SNat.p 1722374, SNat.p 1751998)]),
  (SNat.p 523324, SNat.p 697768, [(SNat.m 3004784, SNat.m 2640805), (SNat.m 2640805, SNat.m 1902988), (SNat.m 1902988, SNat.m 456000), (SNat.m 456000, SNat.p 1131496), (SNat.p 1131496, SNat.p 1496669), (SNat.p 1496669, SNat.p 1535997)]),
  (SNat.p 697768, SNat.p 872212, [(SNat.m 2844324, SNat.m 2508981), (SNat.m 2508981, SNat.m 1851832), (SNat.m 1851832, SNat.m 624000), (SNat.m 624000, SNat.p 860815), (SNat.p 860815, SNat.p 1245896), (SNat.p 1245896, SNat.p 1313408)]),
  (SNat.p 872212, SNat.p 1046656, [(SNat.m 2715769, SNat.m 2420005), (SNat.m 2420005, SNat.m 1847257), (SNat.m 1847257, SNat.m 816000), (SNat.m 816000, SNat.p 516360), (SNat.p 516360, SNat.p 946220), (SNat.p 946220, SNat.p 1037478)]),
  (SNat.p 1046656, SNat.p 1221100, [(SNat.m 2612768, SNat.m 2350383), (SNat.m 2350383, SNat.m 1845505), (SNat.m 1845505, SNat.m 960000), (SNat.m 960000, SNat.p 178429), (SNat.p 178429, SNat.p 644356), (SNat.p 644356, SNat.p 748212)]),
  (SNat.p 1221100, SNat.p 1395544, [(SNat.m 2527588, SNat.m 2299095), (SNat.m 2299095, SNat.m 1859843), (SNat.m 1859843, SNat.m 1104000), (SNat.m 1104000, SNat.m 149676), (SNat.m 149676, SNat.p 339567), (SNat.p 339567, SNat.p 459161)]),
  (SNat.p 1395544, SNat.p 1569988, [(SNat.m 2432342, SNat.m 2236904), (SNat.m 2236904, SNat.m 1861383), (SNat.m 1861383, SNat.m 1224000), (SNat.m 1224000, SNat.m 459134), (SNat.m 459134, SNat.p 18883), (SNat.p 18883, SNat.p 169777)]),
  (SNat.p 1569988, SNat.p 1744432, [(SNat.m 2291215, SNat.m 2127398), (SNat.m 2127398, SNat.m 1815870), (SNat.m 1815870, SNat.m 1296000), (SNat.m 1296000, SNat.m 709776), (SNat.m 709776, SNat.m 316695), (SNat.m 316695, SNat.m 147304)]),
  (SNat.p 1744432, SNat.p 1918876, [(SNat.m 2059993, SNat.m 1931188), (SNat.m 1931188, SNat.m 1696371), (SNat.m 1696371, SNat.m 1320000), (SNat.m 1320000, SNat.m 929574), (SNat.m 929574, SNat.m 651025), (SNat.m 651025, SNat.m 502148)]),
  (SNat.p 1918876, SNat.p 2093320, [(SNat.m 1610224, SNat.m 1535657), (SNat.m 1535657, SNat.m 1426016), (SNat.m 1426016, SNat.m 1296000), (SNat.m 1296000, SNat.m 1170546), (SNat.m 1170546, SNat.m 1065454), (SNat.m 1065454, SNat.m 987231)])
]

def p2PhysStrips : List Strip2 := [
  (SNat.m 2267780, SNat.m 2093336, [(SNat.p 287892, SNat.p 386341), (SNat.p 386341, SNat.p 502654), (SNat.p 502654, SNat.p 628000), (SNat.p 628000, SNat.p 751674), (SNat.p 751674, SNat.p 863817), (SNat.p 863817, SNat.p 957499)]),
  (SNat.m 2093336, SNat.m 1918892, [(SNat.m 118009, SNat.p 66344), (SNat.p 66344, SNat.p 315223), (SNat.p 315223, SNat.p 586133), (SNat.p 586133, SNat.p 844281), (SNat.p 844281, SNat.p 1062328), (SNat.p 1062328, SNat.p 1215281)]),
  (SNat.m 1918892, SNat.m 1744448, [(SNat.m 445656, SNat.m 229792), (SNat.m 229792, SNat.p 120346), (SNat.p 120346, SNat.p 523333), (SNat.p 523333, SNat.p 895324), (SNat.p 895324, SNat.p 1189752), (SNat.p 1189752, SNat.p 1386071)]),
  (SNat.m 1744448, SNat.m 1570004, [(SNat.m 736542, SNat.m 488203), (SNat.m 488203, SNat.m 66361), (SNat.m 66361, SNat.p 460533), (SNat.p 460533, SNat.p 936781), (SNat.p 936781, SNat.p 1295516), (SNat.p 1295516, SNat.p 1523240)]),
  (SNat.m 1570004, SNat.m 1395560, [(SNat.m 990073, SNat.m 713122), (SNat.m 713122, SNat.m 232063), (SNat.m 232063, SNat.p 408200), (SNat.p 408200, SNat.p 984206), (SNat.p 984206, SNat.p 1395268), (SNat.p 1395268, SNat.p 1569989)]),
  (SNat.m 1395560, SNat.m 1221116, [(SNat.m 1198725, SNat.m 907923), (SNat.m 907923, SNat.m 377972), (SNat.m 377972, SNat.p 376800), (SNat.p 376800, SNat.p 1050959), (SNat.p 1050959, SNat.p 1496945), (SNat.p 1496945, SNat.p 1569995)]),
  (SNat.m 1221116, SNat.m 1046672, [(SNat.m 1348080, SNat.m 1054189), (SNat.m 1054189, SNat.m 480706), (SNat.m 480706, SNat.p 376800), (SNat.p 376800, SNat.p 1135438), (SNat.p 1135438, SNat.p 1569973)]),
  (SNat.m 1046672, SNat.m 872228, [(SNat.m 1450978, SNat.m 1173397), (SNat.m 1173397, SNat.m 575360), (SNat.m 575360, SNat.p 387266), (SNat.p 387266, SNat.p 1222267), (SNat.p 1222267, SNat.p 1569978)]),
  (SNat.m 872228, SNat.m 697784, [(SNat.m 1519755, SNat.m 1282852), (SNat.m 1282852, SNat.m 695201), (SNat.m 695201, SNat.p 366333), (SNat.p 366333, SNat.p 1282747), (SNat.p 1282747, SNat.p 1569982)]),
  (SNat.m 697784, SNat.m 523340, [(SNat.m 1562452, SNat.m 1379683), (SNat.m 1379683, SNat.m 835098), (SNat.m 835098, SNat.p 314000), (SNat.p 314000, SNat.p 1315870), (SNat.p 1315870, SNat.p 1569984)]),
  (SNat.m 523340, SNat.m 348896, [(SNat.m 1569994, SNat.m 1463978), (SNat.m 1463978, SNat.m 983150), (SNat.m 983150, SNat.p 240733), (SNat.p 240733, SNat.p 1326359), (SNat.p 1326359, SNat.p 1569985)]),
  (SNat.m 348896, SNat.m 174452, [(SNat.m 1569999, SNat.m 1542328), (SNat.m 1542328, SNat.m 1141858), (SNat.m 1141858, SNat.p 125600), (SNat.p 125600, SNat.p 1305169), (SNat.p 1305169, SNat.p 1569983)]),
  (SNat.m 174452, SNat.m 8, [(SNat.m 1569983, SNat.m 1291438), (SNat.m 1291438, SNat.p 0), (SNat.p 0, SNat.p 1262868), (SNat.p 1262868, SNat.p 1486040), (SNat.p 1486040, SNat.p 1496732)]),
  (SNat.m 8, SNat.p 174436, [(SNat.m 1569984, SNat.m 1295389), (SNat.m 1295389, SNat.m 10467), (SNat.m 10467, SNat.p 1139476), (SNat.p 1139476, SNat.p 1327472), (SNat.p 1327472, SNat.p 1339732)]),
  (SNat.p 174436, SNat.p 348880, [(SNat.m 1569984, SNat.m 1301451), (SNat.m 1301451, SNat.m 146534), (SNat.m 146534, SNat.p 944973), (SNat.p 944973, SNat.p 1131503), (SNat.p 1131503, SNat.p 1140865)]),
  (SNat.p 348880, SNat.p 523324, [(SNat.m 1569986, SNat.m 1324732), (SNat.m 1324732, SNat.m 303534), (SNat.m 303534, SNat.p 725888), (SNat.p 725888, SNat.p 919620), (SNat.p 919620, SNat.p 931532)]),
  (SNat.p 523324, SNat.p 697768, [(SNat.m 1569988, SNat.m 1357711), (SNat.m 1357711, SNat.m 460534), (SNat.m 460534, SNat.p 490858), (SNat.p 490858, SNat.p 694515), (SNat.p 694515, SNat.p 711731)]),
  (SNat.p 697768, SNat.p 872212, [(SNat.m 1569990, SNat.m 1397460), (SNat.m 1397460, SNat.m 617534), (SNat.m 617534, SNat.p 220331), (SNat.p 220331, SNat.p 455693), (SNat.p 455693, SNat.p 481464)]),
  (SNat.p 872212, SNat.p 1046656, [(SNat.m 1569992, SNat.m 1435319), (SNat.m 1435319, SNat.m 764067), (SNat.m 764067, SNat.m 41906), (SNat.m 41906, SNat.p 210660), (SNat.p 210660, SNat.p 247977)]),
  (SNat.p 1046656, SNat.p 1221100, [(SNat.m 1569994, SNat.m 1471115), (SNat.m 1471115, SNat.m 910600), (SNat.m 910600, SNat.m 334195), (SNat.m 334195, SNat.m 61542), (SNat.m 61542, SNat.m 4)]),
  (SNat.p 1221100, SNat.p 1395544, [(SNat.m 1569996, SNat.m 1494172), (SNat.m 1494172, SNat.m 1046667), (SNat.m 1046667, SNat.m 613299), (SNat.m 613299, SNat.m 352136), (SNat.m 352136, SNat.m 267602)]),
  (SNat.p 1395544, SNat.p 1569988, [(SNat.m 1569994, SNat.m 1462246), (SNat.m 1462246, SNat.m 1161800), (SNat.m 1161800, SNat.m 873458), (SNat.m 873458, SNat.m 656343), (SNat.m 656343, SNat.m 554210)]),
  (SNat.p 1569988, SNat.p 1744432, [(SNat.m 1569997, SNat.m 1517232), (SNat.m 1517232, SNat.m 1399635), (SNat.m 1399635, SNat.m 1266467), (SNat.m 1266467, SNat.m 1136903), (SNat.m 1136903, SNat.m 1026371), (SNat.m 1026371, SNat.m 942165)])
]

def p3Strips : List Strip3 := [
  (SNat.m 1570000, SNat.m 1177500, [(SNat.m 866668, SNat.m 433335, [(SNat.m 1243118, SNat.m 1123118), (SNat.m 1123118, SNat.m 784000), (SNat.m 784000, SNat.m 428204), (SNat.m 428204, SNat.m 337622)]), (SNat.m 433335, SNat.m 2, [(SNat.m 1172966, SNat.m 1034743), (SNat.m 1034743, SNat.m 504000), (SNat.m 504000, SNat.m 40387), (SNat.m 40387, SNat.p 55976)]), (SNat.m 2, SNat.p 433331, [(SNat.m 1007972, SNat.m 893185), (SNat.m 893185, SNat.m 280000), (SNat.m 280000, SNat.p 259751), (SNat.p 259751, SNat.p 335981)]), (SNat.p 433331, SNat.p 866664, [(SNat.m 783978, SNat.m 691797), (SNat.m 691797, SNat.m 112000), (SNat.m 112000, SNat.p 498339), (SNat.p 498339, SNat.p 615971)]), (SNat.p 866664, SNat.p 1299997, [(SNat.m 537471, SNat.m 388145), (SNat.m 388145, SNat.p 280000), (SNat.p 280000, SNat.p 750859), (SNat.p 750859, SNat.p 833731)]), (SNat.p 1299997, SNat.p 1733330, [(SNat.m 215982, SNat.m 74704), (SNat.m 74704, SNat.p 504000), (SNat.p 504000, SNat.p 925435), (SNat.p 925435, SNat.p 999109)]), (SNat.p 1733330, SNat.p 2166663, [(SNat.p 224028, SNat.p 339609), (SNat.p 339609, SNat.p 672000), (SNat.p 672000, SNat.p 933406), (SNat.p 933406, SNat.p 1073715)])]),
  (SNat.m 1177500, SNat.m 785000, [(SNat.m 2166667, SNat.m 1733334, [(SNat.m 1559755, SNat.m 1513340), (SNat.m 1513340, SNat.m 1456000), (SNat.m 1456000, SNat.m 1394190), (SNat.m 1394190, SNat.m 1338633)]), (SNat.m 1733334, SNat.m 1300001, [(SNat.m 1816113, SNat.m 1701575), (SNat.m 1701575, SNat.m 1288000), (SNat.m 1288000, SNat.m 700944), (SNat.m 700944, SNat.m 560035)]), (SNat.m 1300001, SNat.m 866668, [(SNat.m 1791971, SNat.m 1670608), (SNat.m 1670608, SNat.m 1064000), (SNat.m 1064000, SNat.m 279344), (SNat.m 279344, SNat.m 112041)]), (SNat.m 866668, SNat.m 433335, [(SNat.m 1679972, SNat.m 1564719), (SNat.m 1564719, SNat.m 784000), (SNat.m 784000, SNat.p 79788), (SNat.p 79788, SNat.p 223964)]), (SNat.m 433335, SNat.m 2, [(SNat.m 1511973, SNat.m 1400028), (SNat.m 1400028, SNat.m 504000), (SNat.m 504000, SNat.p 389852), (SNat.p 389852, SNat.p 552272)]), (SNat.m 2, SNat.p 433331, [(SNat.m 1343968, SNat.m 1209442), (SNat.m 1209442, SNat.m 280000), (SNat.m 280000, SNat.p 649960), (SNat.p 649960, SNat.p 783967)]), (SNat.p 433331, SNat.p 866664, [(SNat.m 1119965, SNat.m 976446), (SNat.m 976446, SNat.p 0), (SNat.p 0, SNat.p 892335), (SNat.p 892335, SNat.p 1007971)]), (SNat.p 866664, SNat.p 1299997, [(SNat.m 893827, SNat.m 698087), (SNat.m 698087, SNat.p 336000), (SNat.p 336000, SNat.p 1117593), (SNat.p 1117593, SNat.p 1231972)]), (SNat.p 1299997, SNat.p 1733330, [(SNat.m 606816, SNat.m 427875), (SNat.m 427875, SNat.p 504000), (SNat.p 504000, SNat.p 1277937), (SNat.p 1277937, SNat.p 1399970)]), (SNat.p 1733330, SNat.p 2166663, [(SNat.m 268932, SNat.m 99368), (SNat.m 99368, SNat.p 728000), (SNat.p 728000, SNat.p 1394476), (SNat.p 1394476, SNat.p 1511971)]), (SNat.p 2166663, SNat.p 2599996, [(SNat.p 168027, SNat.p 278728), (SNat.p 278728, SNat.p 896000), (SNat.p 896000, SNat.p 1411484), (SNat.p 1411484, SNat.p 1567961)])]),
  (SNat.m 785000, SNat.m 392500, [(SNat.m 2600000, SNat.m 2166667, [(SNat.m 2071964, SNat.m 1923250), (SNat.m 1923250, SNat.m 1512000), (SNat.m 1512000, SNat.m 1013607), (SNat.m 1013607, SNat.m 896029)]), (SNat.m 2166667, SNat.m 1733334, [(SNat.m 2169284, SNat.m 2008249), (SNat.m 2008249, SNat.m 1344000), (SNat.m 1344000, SNat.m 531919), (SNat.m 531919, SNat.m 392035)]), (SNat.m 1733334, SNat.m 1300001, [(SNat.m 2127960, SNat.m 1962379), (SNat.m 1962379, SNat.m 1120000), (SNat.m 1120000, SNat.m 140097), (SNat.m 140097, SNat.p 46663)]), (SNat.m 1300001, SNat.m 866668, [(SNat.m 2015969, SNat.m 1886638), (SNat.m 1886638, SNat.m 952000), (SNat.m 952000, SNat.p 181343), (SNat.p 181343, SNat.p 391177)]), (SNat.m 866668, SNat.m 433335, [(SNat.m 1847971, SNat.m 1725692), (SNat.m 1725692, SNat.m 672000), (SNat.m 672000, SNat.p 492187), (SNat.p 492187, SNat.p 671956)]), (SNat.m 433335, SNat.m 2, [(SNat.m 1679968, SNat.m 1547657), (SNat.m 1547657, SNat.m 448000), (SNat.m 448000, SNat.p 758200), (SNat.p 758200, SNat.p 951952)]), (SNat.m 2, SNat.p 433331, [(SNat.m 1511957, SNat.m 1332844), (SNat.m 1332844, SNat.m 168000), (SNat.m 168000, SNat.p 1010296), (SNat.p 1010296, SNat.p 1175959)]), (SNat.p 433331, SNat.p 866664, [(SNat.m 1287950, SNat.m 1080052), (SNat.m 1080052, SNat.p 168000), (SNat.p 168000, SNat.p 1249308), (SNat.p 1249308, SNat.p 1399963)]), (SNat.p 866664, SNat.p 1299997, [(SNat.m 1007953, SNat.m 813560), (SNat.m 813560, SNat.p 448000), (SNat.p 448000, SNat.p 1450694), (SNat.p 1450694, SNat.p 1567971)]), (SNat.p 1299997, SNat.p 1733330, [(SNat.m 727956, SNat.m 545891), (SNat.m 545891, SNat.p 616000), (SNat.p 616000, SNat.p 1604750), (SNat.p 1604750, SNat.p 1735967)]), (SNat.p 1733330, SNat.p 2166663, [(SNat.m 391961, SNat.m 229579), (SNat.m 229579, SNat.p 840000), (SNat.p 840000, SNat.p 1724214), (SNat.p 1724214, SNat.p 1847969)]), (SNat.p 2166663, SNat.p 2599996, [(SNat.m 52293, SNat.p 118562), (SNat.p 118562, SNat.p 1008000), (SNat.p 1008000, SNat.p 1779407), (SNat.p 1779407, SNat.p 1959955)])]),
  (SNat.m 392500, SNat.p 0, [(SNat.m 2600000, SNat.m 2166667, [(SNat.m 2327145, SNat.m 2142083), (SNat.m 2142083, SNat.m 1344000), (SNat.m 1344000, SNat.m 444432), (SNat.m 444432, SNat.m 280041)]), (SNat.m 2166667, SNat.m 1733334, [(SNat.m 2290525, SNat.m 2113618), (SNat.m 2113618, SNat.m 1176000), (SNat.m 1176000, SNat.m 69125), (SNat.m 69125, SNat.p 111955)]), (SNat.m 1733334, SNat.m 1300001, [(SNat.m 2183962, SNat.m 2026692), (SNat.m 2026692, SNat.m 952000), (SNat.m 952000, SNat.p 269239), (SNat.p 269239, SNat.p 447956)]), (SNat.m 1300001, SNat.m 866668, [(SNat.m 2015973, SNat.m 1904411), (SNat.m 1904411, SNat.m 784000), (SNat.m 784000, SNat.p 557375), (SNat.p 557375, SNat.p 783944)]), (SNat.m 866668, SNat.m 433335, [(SNat.m 1901750, SNat.m 1736329), (SNat.m 1736329, SNat.m 560000), (SNat.m 560000, SNat.p 830470), (SNat.p 830470, SNat.p 1061719)]), (SNat.m 433335, SNat.m 2, [(SNat.m 1679965, SNat.m 1533712), (SNat.m 1533712, SNat.m 280000), (SNat.m 280000, SNat.p 1091234), (SNat.p 1091234, SNat.p 1287951)]), (SNat.m 2, SNat.p 433331, [(SNat.m 1506213, SNat.m 1296477), (SNat.m 1296477, SNat.p 56000), (SNat.p 56000, SNat.p 1340308), (SNat.p 1340308, SNat.p 1511958)]), (SNat.p 433331, SNat.p 866664, [(SNat.m 1271369, SNat.m 1048128), (SNat.m 1048128, SNat.p 336000), (SNat.p 336000, SNat.p 1554163), (SNat.p 1554163, SNat.p 1730405)]), (SNat.p 866664, SNat.p 1299997, [(SNat.m 1007944, SNat.m 774868), (SNat.m 774868, SNat.p 616000), (SNat.p 616000, SNat.p 1745515), (SNat.p 1745515, SNat.p 1903108)]), (SNat.p 1299997, SNat.p 1733330, [(SNat.m 720046, SNat.m 501718), (SNat.m 501718, SNat.p 784000), (SNat.p 784000, SNat.p 1890875), (SNat.p 1890875, SNat.p 2015969)]), (SNat.p 1733330, SNat.p 2166663, [(SNat.m 391949, SNat.m 182480), (SNat.m 182480, SNat.p 1008000), (SNat.p 1008000, SNat.p 1999484), (SNat.p 1999484, SNat.p 2127968)]), (SNat.p 2166663, SNat.p 2599996, [(SNat.p 40, SNat.p 164800), (SNat.p 164800, SNat.p 1176000), (SNat.p 1176000, SNat.p 2051669), (SNat.p 2051669, SNat.p 2239954)])]),
  (SNat.p 0, SNat.p 392500, [(SNat.m 2600000, SNat.m 2166667, [(SNat.m 2183964, SNat.m 2033637), (SNat.m 2033637, SNat.m 1176000), (SNat.m 1176000, SNat.m 170257), (SNat.m 170257, SNat.m 42)]), (SNat.m 2166667, SNat.m 1733334, [(SNat.m 2127962, SNat.m 1968368), (SNat.m 1968368, SNat.m 952000), (SNat.m 952000, SNat.p 194140), (SNat.p 194140, SNat.p 391951)]), (SNat.m 1733334, SNat.m 1300001, [(SNat.m 2015967, SNat.m 1877942), (SNat.m 1877942, SNat.m 784000), (SNat.m 784000, SNat.p 501347), (SNat.p 501347, SNat.p 723018)]), (SNat.m 1300001, SNat.m 866668, [(SNat.m 1847970, SNat.m 1722534), (SNat.m 1722534, SNat.m 560000), (SNat.m 560000, SNat.p 789796), (SNat.p 789796, SNat.p 1007946)]), (SNat.m 866668, SNat.m 433335, [(SNat.m 1679967, SNat.m 1544157), (SNat.m 1544157, SNat.m 336000), (SNat.m 336000, SNat.p 1050902), (SNat.p 1050902, SNat.p 1277811)]), (SNat.m 433335, SNat.m 2, [(SNat.m 1511956, SNat.m 1331422), (SNat.m 1331422, SNat.m 56000), (SNat.m 56000, SNat.p 1300687), (SNat.p 1300687, SNat.p 1511948)]), (SNat.m 2, SNat.p 433331, [(SNat.m 1287951, SNat.m 1083579), (SNat.m 1083579, SNat.p 280000), (SNat.p 280000, SNat.p 1539781), (SNat.p 1539781, SNat.p 1726082)]), (SNat.p 433331, SNat.p 866664, [(SNat.m 1051723, SNat.m 824524), (SNat.m 824524, SNat.p 560000), (SNat.p 560000, SNat.p 1743546), (SNat.p 1743546, SNat.p 1903960)]), (SNat.p 866664, SNat.p 1299997, [(SNat.m 777962, SNat.m 552782), (SNat.m 552782, SNat.p 784000), (SNat.p 784000, SNat.p 1912886), (SNat.p 1912886, SNat.p 2071961)]), (SNat.p 1299997, SNat.p 1733330, [(SNat.m 447953, SNat.m 252138), (SNat.m 252138, SNat.p 1008000), (SNat.p 1008000, SNat.p 2052216), (SNat.p 2052216, SNat.p 2183967)]), (SNat.p 1733330, SNat.p 2166663, [(SNat.m 111956, SNat.p 70382), (SNat.p 70382, SNat.p 1176000), (SNat.p 1176000, SNat.p 2125921), (SNat.p 2125921, SNat.p 2295958)]), (SNat.p 2166663, SNat.p 2599996, [(SNat.p 280043, SNat.p 457734), (SNat.p 457734, SNat.p 1400000), (SNat.p 1400000, SNat.p 2172802), (SNat.p 2172802, SNat.p 2349418)])]),
  (SNat.p 392500, SNat.p 785000, [(SNat.m 2600000, SNat.m 2166667, [(SNat.m 1846410, SNat.m 1685169), (SNat.m 1685169, SNat.m 1008000), (SNat.m 1008000, SNat.m 159223), (SNat.m 159223, SNat.m 39)]), (SNat.m 2166667, SNat.m 1733334, [(SNat.m 1783065, SNat.m 1627856), (SNat.m 1627856, SNat.m 784000), (SNat.m 784000, SNat.p 219734), (SNat.p 219734, SNat.p 391957)]), (SNat.m 1733334, SNat.m 1300001, [(SNat.m 1669347, SNat.m 1537390), (SNat.m 1537390, SNat.m 616000), (SNat.m 616000, SNat.p 532109), (SNat.p 532109, SNat.p 727952)]), (SNat.m 1300001, SNat.m 866668, [(SNat.m 1511965, SNat.m 1366723), (SNat.m 1366723, SNat.m 336000), (SNat.m 336000, SNat.p 835734), (SNat.p 835734, SNat.p 1007957)]), (SNat.m 866668, SNat.m 433335, [(SNat.m 1341326, SNat.m 1170109), (SNat.m 1170109, SNat.m 56000), (SNat.m 56000, SNat.p 1108187), (SNat.p 1108187, SNat.p 1287956)]), (SNat.m 433335, SNat.m 2, [(SNat.m 1119959, SNat.m 948063), (SNat.m 948063, SNat.p 224000), (SNat.p 224000, SNat.p 1353200), (SNat.p 1353200, SNat.p 1511961)]), (SNat.m 2, SNat.p 433331, [(SNat.m 895953, SNat.m 700493), (SNat.m 700493, SNat.p 504000), (SNat.p 504000, SNat.p 1572976), (SNat.p 1572976, SNat.p 1735960)]), (SNat.p 433331, SNat.p 866664, [(SNat.m 615954, SNat.m 425278), (SNat.m 425278, SNat.p 784000), (SNat.p 784000, SNat.p 1767554), (SNat.p 1767554, SNat.p 1903966)]), (SNat.p 866664, SNat.p 1299997, [(SNat.m 335951, SNat.m 132891), (SNat.m 132891, SNat.p 1008000), (SNat.p 1008000, SNat.p 1924698), (SNat.p 1924698, SNat.p 2015977)]), (SNat.p 1299997, SNat.p 1733330, [(SNat.p 44, SNat.p 183462), (SNat.p 183462, SNat.p 1176000), (SNat.p 1176000, SNat.p 2009519), (SNat.p 2009519, SNat.p 2170622)]), (SNat.p 1733330, SNat.p 2166663, [(SNat.p 399193, SNat.p 568448), (SNat.p 568448, SNat.p 1400000), (SNat.p 1400000, SNat.p 2063427), (SNat.p 2063427, SNat.p 2225687)]), (SNat.p 2166663, SNat.p 2599996, [(SNat.p 912733, SNat.p 1037914), (SNat.p 1037914, SNat.p 1568000), (SNat.p 1568000, SNat.p 1984431), (SNat.p 1984431, SNat.p 2151208)])]),
  (SNat.p 785000, SNat.p 1177500, [(SNat.m 2600000, SNat.m 2166667, [(SNat.m 1201311, SNat.m 1102802), (SNat.m 1102802, SNat.m 840000), (SNat.m 840000, SNat.m 485379), (SNat.m 485379, SNat.m 361421)]), (SNat.m 2166667, SNat.m 1733334, [(SNat.m 1231974, SNat.m 1121464), (SNat.m 1121464, SNat.m 616000), (SNat.m 616000, SNat.p 16979), (SNat.p 16979, SNat.p 163685)]), (SNat.m 1733334, SNat.m 1300001, [(SNat.m 1170190, SNat.m 1048716), (SNat.m 1048716, SNat.m 392000), (SNat.m 392000, SNat.p 385450), (SNat.p 385450, SNat.p 547683)]), (SNat.m 1300001, SNat.m 866668, [(SNat.m 1007973, SNat.m 897094), (SNat.m 897094, SNat.m 112000), (SNat.m 112000, SNat.p 709610), (SNat.p 709610, SNat.p 839968)]), (SNat.m 866668, SNat.m 433335, [(SNat.m 839965, SNat.m 696528), (SNat.m 696528, SNat.p 168000), (SNat.p 168000, SNat.p 991237), (SNat.p 991237, SNat.p 1119968)]), (SNat.m 433335, SNat.m 2, [(SNat.m 615963, SNat.m 464297), (SNat.m 464297, SNat.p 448000), (SNat.p 448000, SNat.p 1237906), (SNat.p 1237906, SNat.p 1343974)]), (SNat.m 2, SNat.p 433331, [(SNat.m 375861, SNat.m 198681), (SNat.m 198681, SNat.p 728000), (SNat.p 728000, SNat.p 1453156), (SNat.p 1453156, SNat.p 1567971)]), (SNat.p 433331, SNat.p 866664, [(SNat.m 55965, SNat.p 90671), (SNat.p 90671, SNat.p 952000), (SNat.p 952000, SNat.p 1625367), (SNat.p 1625367, SNat.p 1734243)]), (SNat.p 866664, SNat.p 1299997, [(SNat.p 280036, SNat.p 429187), (SNat.p 429187, SNat.p 1176000), (SNat.p 1176000, SNat.p 1734304), (SNat.p 1734304, SNat.p 1847972)]), (SNat.p 1299997, SNat.p 1733330, [(SNat.p 728025, SNat.p 832370), (SNat.p 832370, SNat.p 1344000), (SNat.p 1344000, SNat.p 1737476), (SNat.p 1737476, SNat.p 1877654)])]),
  (SNat.p 1177500, SNat.p 1570000, [(SNat.m 1300001, SNat.m 866668, [(SNat.m 294518, SNat.m 187469), (SNat.m 187469, SNat.p 56000), (SNat.p 56000, SNat.p 261296), (SNat.p 261296, SNat.p 279995)]), (SNat.m 866668, SNat.m 433335, [(SNat.m 153952, SNat.m 75032), (SNat.m 75032, SNat.p 280000), (SNat.p 280000, SNat.p 591034), (SNat.p 591034, SNat.p 663855)]), (SNat.m 433335, SNat.m 2, [(SNat.p 112016, SNat.p 178171), (SNat.p 178171, SNat.p 560000), (SNat.p 560000, SNat.p 862531), (SNat.p 862531, SNat.p 895991)]), (SNat.m 2, SNat.p 433331, [(SNat.p 428692, SNat.p 585183), (SNat.p 585183, SNat.p 896000), (SNat.p 896000, SNat.p 1090687), (SNat.p 1090687, SNat.p 1119992)]), (SNat.p 433331, SNat.p 866664, [(SNat.p 1003128, SNat.p 1032581), (SNat.p 1032581, SNat.p 1064000), (SNat.p 1064000, SNat.p 1094652), (SNat.p 1094652, SNat.p 1122336)])])
]

def cef1CoverStrips : List (SNat × SNat × Nat × Nat × Nat) := [
  (SNat.m 3142000, SNat.m 3092000, 0, 0, 0),
  (SNat.m 3092000, SNat.m 3042000, 0, 0, 0),
  (SNat.m 3042000, SNat.m 2992000, 0, 0, 0),
  (SNat.m 2992000, SNat.m 2942000, 0, 0, 0),
  (SNat.m 2942000, SNat.m 2892000, 0, 0, 0),
  (SNat.m 2892000, SNat.m 2842000, 0, 0, 0),
  (SNat.m 2842000, SNat.m 2792000, 0, 0, 0),
  (SNat.m 2792000, SNat.m 2742000, 0, 0, 0),
  (SNat.m 2742000, SNat.m 2692000, 0, 0, 0),
  (SNat.m 2692000, SNat.m 2642000, 0, 0, 0),
  (SNat.m 2642000, SNat.m 2592000, 0, 0, 0),
  (SNat.m 2592000, SNat.m 2542000, 0, 0, 0),
  (SNat.m 2542000, SNat.m 2492000, 0, 0, 0),
  (SNat.m 2492000, SNat.m 2442000, 0, 0, 0),
  (SNat.m 2442000, SNat.m 2392000, 0, 0, 0),
  (SNat.m 2392000, SNat.m 2342000, 0, 0, 0),
  (SNat.m 2342000, SNat.m 2292000, 0, 0, 0),
  (SNat.m 2292000, SNat.m 2242000, 0, 0, 0),
  (SNat.m 2242000, SNat.m 2192000, 0, 0, 0),
  (SNat.m 2192000, SNat.m 2142000, 0, 0, 0),
  (SNat.m 2142000, SNat.m 2092000, 0, 0, 0),
  (SNat.m 2092000, SNat.m 2042000, 0, 0, 0),
  (SNat.m 2042000, SNat.m 1992000, 0, 0, 0),
  (SNat.m 1992000, SNat.m 1942000, 0, 0, 0),
  (SNat.m 1942000, SNat.m 1892000, 0, 0, 0),
  (SNat.m 1892000, SNat.m 1842000, 0, 0, 0),
  (SNat.m 1842000, SNat.m 1792000, 0, 0, 0),
  (SNat.m 1792000, SNat.m 1742000, 0, 0, 0),
  (SNat.m 1742000, SNat.m 1692000, 0, 0, 0),
  (SNat.m 1692000, SNat.m 1642000, 0, 0, 0),
  (SNat.m 1642000, SNat.m 1592000, 0, 0, 0),
  (SNat.m 1592000, SNat.m 1542000, 0, 0, 0),
  (SNat.m 1542000, SNat.m 1492000, 0, 0, 0),
  (SNat.m 1492000, SNat.m 1442000, 0, 0, 0),
  (SNat.m 1442000, SNat.m 1392000, 0, 0, 0),
  (SNat.m 1392000, SNat.m 1342000, 0, 0, 0),
  (SNat.m 1342000, SNat.m 1292000, 0, 0, 0),
  (SNat.m 1292000, SNat.m 1242000, 0, 0, 0),
  (SNat.m 1242000, SNat.m 1192000, 0, 0, 0),
  (SNat.m 1192000, SNat.m 1142000, 0, 0, 0),
  (SNat.m 1142000, SNat.m 1092000, 0, 0, 0),
  (SNat.m 1092000, SNat.m 1042000, 0, 0, 0),
  (SNat.m 1042000, SNat.m 992000, 2363, 2114, 2989),
  (SNat.m 992000, SNat.m 942000, 3639, 3255, 4603),
  (SNat.m 942000, SNat.m 892000, 4527, 4049, 5726),
  (SNat.m 892000, SNat.m 842000, 5228, 4676, 6613),
  (SNat.m 842000, SNat.m 792000, 5811, 5197, 7350),
  (SNat.m 792000, SNat.m 742000, 6308, 5642, 7979),
  (SNat.m 742000, SNat.m 692000, 6738, 6026, 8523),
  (SNat.m 692000, SNat.m 642000, 7114, 6363, 8999),
  (SNat.m 642000, SNat.m 592000, 7456, 6669, 9431),
  (SNat.m 592000, SNat.m 542000, 7770, 6950, 9829),
  (SNat.m 542000, SNat.m 492000, 8047, 7197, 10178),
  (SNat.m 492000, SNat.m 442000, 8288, 7413, 10484),
  (SNat.m 442000, SNat.m 392000, 8499, 7602, 10751),
  (SNat.m 392000, SNat.m 342000, 8681, 7765, 10981),
  (SNat.m 342000, SNat.m 292000, 8837, 7905, 11178),
  (SNat.m 292000, SNat.m 242000, 8968, 8021, 11344),
  (SNat.m 242000, SNat.m 192000, 9075, 8117, 11479),
  (SNat.m 192000, SNat.m 142000, 9161, 8194, 11587),
  (SNat.m 142000, SNat.m 92000, 9225, 8251, 11669),
  (SNat.m 92000, SNat.m 42000, 9270, 8291, 11725),
  (SNat.m 42000, SNat.p 8000, 9294, 8313, 11756),
  (SNat.p 8000, SNat.p 58000, 9301, 8319, 11764),
  (SNat.p 58000, SNat.p 108000, 9289, 8308, 11750),
  (SNat.p 108000, SNat.p 158000, 9261, 8283, 11714),
  (SNat.p 158000, SNat.p 208000, 9215, 8242, 11656),
  (SNat.p 208000, SNat.p 258000, 9154, 8187, 11579),
  (SNat.p 258000, SNat.p 308000, 9077, 8119, 11481),
  (SNat.p 308000, SNat.p 358000, 8985, 8037, 11366),
  (SNat.p 358000, SNat.p 408000, 8879, 7941, 11230),
  (SNat.p 408000, SNat.p 458000, 8759, 7834, 11079),
  (SNat.p 458000, SNat.p 508000, 8624, 7713, 10908),
  (SNat.p 508000, SNat.p 558000, 8477, 7582, 10722),
  (SNat.p 558000, SNat.p 608000, 8316, 7439, 10519),
  (SNat.p 608000, SNat.p 658000, 8144, 7284, 10301),
  (SNat.p 658000, SNat.p 708000, 7959, 7119, 10067),
  (SNat.p 708000, SNat.p 758000, 7763, 6944, 9820),
  (SNat.p 758000, SNat.p 808000, 7556, 6758, 9558),
  (SNat.p 808000, SNat.p 858000, 7338, 6563, 9282),
  (SNat.p 858000, SNat.p 908000, 7111, 6360, 8994),
  (SNat.p 908000, SNat.p 958000, 6873, 6148, 8694),
  (SNat.p 958000, SNat.p 1008000, 6625, 5926, 8380),
  (SNat.p 1008000, SNat.p 1058000, 6370, 5698, 8058),
  (SNat.p 1058000, SNat.p 1108000, 6107, 5462, 7725),
  (SNat.p 1108000, SNat.p 1158000, 5837, 5221, 7383),
  (SNat.p 1158000, SNat.p 1208000, 5559, 4973, 7032),
  (SNat.p 1208000, SNat.p 1258000, 5277, 4720, 6675),
  (SNat.p 1258000, SNat.p 1308000, 4990, 4463, 6312),
  (SNat.p 1308000, SNat.p 1358000, 4700, 4204, 5944),
  (SNat.p 1358000, SNat.p 1408000, 4408, 3942, 5575),
  (SNat.p 1408000, SNat.p 1458000, 4116, 3682, 5206),
  (SNat.p 1458000, SNat.p 1508000, 3828, 3424, 4842),
  (SNat.p 1508000, SNat.p 1558000, 3546, 3171, 4485),
  (SNat.p 1558000, SNat.p 1608000, 3273, 2928, 4140),
  (SNat.p 1608000, SNat.p 1658000, 3018, 2699, 3817),
  (SNat.p 1658000, SNat.p 1708000, 2785, 2491, 3523),
  (SNat.p 1708000, SNat.p 1758000, 2586, 2313, 3271),
  (SNat.p 1758000, SNat.p 1808000, 2430, 2174, 3074),
  (SNat.p 1808000, SNat.p 1858000, 2332, 2086, 2949)
]

def cef2CoverStrips : List (SNat × SNat × Nat) := [
  (SNat.m 3142000, SNat.m 3097580, 0),
  (SNat.m 3097580, SNat.m 3053160, 0),
  (SNat.m 3053160, SNat.m 3008740, 0),
  (SNat.m 3008740, SNat.m 2964320, 0),
  (SNat.m 2964320, SNat.m 2919900, 0),
  (SNat.m 2919900, SNat.m 2875480, 0),
  (SNat.m 2875480, SNat.m 2831060, 0),
  (SNat.m 2831060, SNat.m 2786640, 0),
  (SNat.m 2786640, SNat.m 2742220, 0),
  (SNat.m 2742220, SNat.m 2697800, 0),
  (SNat.m 2697800, SNat.m 2653380, 0),
  (SNat.m 2653380, SNat.m 2608960, 0),
  (SNat.m 2608960, SNat.m 2564540, 0),
  (SNat.m 2564540, SNat.m 2520120, 0),
  (SNat.m 2520120, SNat.m 2475700, 0),
  (SNat.m 2475700, SNat.m 2431280, 0),
  (SNat.m 2431280, SNat.m 2386860, 0),
  (SNat.m 2386860, SNat.m 2342440, 0),
  (SNat.m 2342440, SNat.m 2298020, 0),
  (SNat.m 2298020, SNat.m 2253600, 0),
  (SNat.m 2253600, SNat.m 2209180, 0),
  (SNat.m 2209180, SNat.m 2164760, 0),
  (SNat.m 2164760, SNat.m 2120340, 0),
  (SNat.m 2120340, SNat.m 2075920, 0),
  (SNat.m 2075920, SNat.m 2031500, 0),
  (SNat.m 2031500, SNat.m 1987080, 0),
  (SNat.m 1987080, SNat.m 1942660, 0),
  (SNat.m 1942660, SNat.m 1898240, 0),
  (SNat.m 1898240, SNat.m 1853820, 0),
  (SNat.m 1853820, SNat.m 1809400, 0),
  (SNat.m 1809400, SNat.m 1764980, 0),
  (SNat.m 1764980, SNat.m 1720560, 0),
  (SNat.m 1720560, SNat.m 1676140, 0),
  (SNat.m 1676140, SNat.m 1631720, 0),
  (SNat.m 1631720, SNat.m 1587300, 0),
  (SNat.m 1587300, SNat.m 1542880, 0),
  (SNat.m 1542880, SNat.m 1498460, 0),
  (SNat.m 1498460, SNat.m 1454040, 0),
  (SNat.m 1454040, SNat.m 1409620, 0),
  (SNat.m 1409620, SNat.m 1365200, 0),
  (SNat.m 1365200, SNat.m 1320780, 0),
  (SNat.m 1320780, SNat.m 1276360, 0),
  (SNat.m 1276360, SNat.m 1231940, 0),
  (SNat.m 1231940, SNat.m 1187520, 0),
  (SNat.m 1187520, SNat.m 1143100, 0),
  (SNat.m 1143100, SNat.m 1098680, 0),
  (SNat.m 1098680, SNat.m 1054260, 0),
  (SNat.m 1054260, SNat.m 1009840, 0),
  (SNat.m 1009840, SNat.m 965420, 0),
  (SNat.m 965420, SNat.m 921000, 0),
  (SNat.m 921000, SNat.m 876580, 0),
  (SNat.m 876580, SNat.m 832160, 0),
  (SNat.m 832160, SNat.m 787740, 0),
  (SNat.m 787740, SNat.m 743320, 0),
  (SNat.m 743320, SNat.m 698900, 0),
  (SNat.m 698900, SNat.m 654480, 0),
  (SNat.m 654480, SNat.m 610060, 1649),
  (SNat.m 610060, SNat.m 565640, 2618),
  (SNat.m 565640, SNat.m 521220, 3293),
  (SNat.m 521220, SNat.m 476800, 3828),
  (SNat.m 476800, SNat.m 432380, 4259),
  (SNat.m 432380, SNat.m 387960, 4615),
  (SNat.m 387960, SNat.m 343540, 4912),
  (SNat.m 343540, SNat.m 299120, 5161),
  (SNat.m 299120, SNat.m 254700, 5369),
  (SNat.m 254700, SNat.m 210280, 5541),
  (SNat.m 210280, SNat.m 165860, 5680),
  (SNat.m 165860, SNat.m 121440, 5789),
  (SNat.m 121440, SNat.m 77020, 5872),
  (SNat.m 77020, SNat.m 32600, 5928),
  (SNat.m 32600, SNat.p 11820, 5960),
  (SNat.p 11820, SNat.p 56240, 5968),
  (SNat.p 56240, SNat.p 100660, 5953),
  (SNat.p 100660, SNat.p 145080, 5916),
  (SNat.p 145080, SNat.p 189500, 5858),
  (SNat.p 189500, SNat.p 233920, 5778),
  (SNat.p 233920, SNat.p 278340, 5676),
  (SNat.p 278340, SNat.p 322760, 5552),
  (SNat.p 322760, SNat.p 367180, 5405),
  (SNat.p 367180, SNat.p 411600, 5236),
  (SNat.p 411600, SNat.p 456020, 5052),
  (SNat.p 456020, SNat.p 500440, 4869),
  (SNat.p 500440, SNat.p 544860, 4686),
  (SNat.p 544860, SNat.p 589280, 4505),
  (SNat.p 589280, SNat.p 633700, 4325),
  (SNat.p 633700, SNat.p 678120, 4148),
  (SNat.p 678120, SNat.p 722540, 3973),
  (SNat.p 722540, SNat.p 766960, 3803),
  (SNat.p 766960, SNat.p 811380, 3636),
  (SNat.p 811380, SNat.p 855800, 3475),
  (SNat.p 855800, SNat.p 900220, 3320),
  (SNat.p 900220, SNat.p 944640, 3173),
  (SNat.p 944640, SNat.p 989060, 3037),
  (SNat.p 989060, SNat.p 1033480, 2911),
  (SNat.p 1033480, SNat.p 1077900, 2798),
  (SNat.p 1077900, SNat.p 1122320, 2701),
  (SNat.p 1122320, SNat.p 1166740, 2621),
  (SNat.p 1166740, SNat.p 1211160, 2561),
  (SNat.p 1211160, SNat.p 1255580, 2522),
  (SNat.p 1255580, SNat.p 1300000, 2506)
]

/-! ### Kernel `rfl` Verification of All Inner Packings & Outer Covers -/

lemma p1Phys_disjoint_ok : checkStrips2Disjoint p1PhysStrips = true := by rfl
lemma p1Phys_poly_ok :
    p1PhysStrips.all (checkStrip2Poly p1_V_int (polyPartialU p1_V_int) (polyPartialV p1_V_int)
      (polyPartialW1 p1_V_int) (polyPartialW2 p1_V_int)
      (SNat.p (Nat.mul 9600 IV_S)) false (some (SNat.p 1570000))) = true := by rfl

lemma p1Full_disjoint_ok : checkStrips2Disjoint p1FullStrips = true := by rfl
lemma p1Full_poly_ok :
    p1FullStrips.all (checkStrip2Poly p1_V_int (polyPartialU p1_V_int) (polyPartialV p1_V_int)
      (polyPartialW1 p1_V_int) (polyPartialW2 p1_V_int)
      (SNat.p (Nat.mul 9600 IV_S)) false none) = true := by rfl

lemma p2Phys_disjoint_ok : checkStrips2Disjoint p2PhysStrips = true := by rfl
lemma p2Phys_poly_ok :
    p2PhysStrips.all (checkStrip2Poly p2_V_int (polyPartialU p2_V_int) (polyPartialV p2_V_int)
      (polyPartialW1 p2_V_int) (polyPartialW2 p2_V_int)
      (SNat.p (Nat.mul 9500 IV_S)) true (some (SNat.p 1570000))) = true := by rfl

lemma p3_disjoint_ok : checkStrips3Disjoint p3Strips = true := by rfl
lemma p3_poly_ok :
    p3Strips.all (checkStrip3Poly p3_V_int (polyPartialU p3_V_int) (polyPartialV p3_V_int)
      (polyPartialW1 p3_V_int) (polyPartialW2 p3_V_int)
      (SNat.p (Nat.mul 9700 IV_S))) = true := by rfl

def checkCEF1Strip (s : SNat × SNat × Nat × Nat × Nat) : Bool :=
  let (a, b, W, W1, W2) := s
  let da := SNat.add a (SNat.p 643000)
  let db := SNat.add b (SNat.p 644000)
  let cosHi := (ivSinCosTight ⟨da, db⟩).2.hi
  let num15 := SNat.add (SNat.add (SNat.mul (SNat.p 20) cosHi) (SNat.mul (SNat.p 12) b)) (SNat.m 6241000)
  SNat.leBool a b &&
    SNat.leBool (SNat.m 4000000) da && SNat.leBool db (SNat.p 4000000) &&
    SNat.leBool (SNat.mul (SNat.p 25) num15) (SNat.p (Nat.mul 3 (Nat.mul W W))) &&
    SNat.leBool (SNat.mul (SNat.p 20) num15) (SNat.p (Nat.mul 3 (Nat.mul W1 W1))) &&
    SNat.leBool (SNat.mul (SNat.p 40) num15) (SNat.p (Nat.mul 3 (Nat.mul W2 W2)))

lemma cef1_cover_ok :
    checkContig1 (SNat.m 3142000) (SNat.p 1858000) cef1CoverStrips = true ∧
    cef1CoverStrips.all checkCEF1Strip = true := ⟨by rfl, by rfl⟩

def checkCEF2Strip (s : SNat × SNat × Nat) : Bool :=
  let (a, b, W) := s
  let hLo := SNat.divFloor (SNat.add a (SNat.p 567000)) 2
  let hHi := SNat.divCeil (SNat.add b (SNat.p 568000)) 2
  let sI := (ivSinCosTight ⟨hLo, hHi⟩).1
  let sLo : Nat :=
    if SNat.leBool (SNat.p 0) sI.lo then sI.lo.absNat
    else if SNat.leBool sI.hi (SNat.p 0) then sI.hi.absNat
    else 0
  let hubScaled : SNat :=
    if Nat.ble sLo 450000 then SNat.p (Nat.mul 5000 (Nat.mul sLo sLo))
    else SNat.add (SNat.p (Nat.mul 4500000000 sLo)) (SNat.m 1012500000000000)
  let lhs := SNat.add (SNat.add (SNat.p 862625000000000) (SNat.mul (SNat.p 1344000000) b)) hubScaled.neg
  let rhs := SNat.p (Nat.mul 15000000 (Nat.mul W W))
  SNat.leBool a b &&
    SNat.leBool (SNat.m 4000000) hLo && SNat.leBool hHi (SNat.p 4000000) &&
    SNat.leBool lhs rhs

lemma cef2_cover_ok :
    checkContig2 (SNat.m 3142000) (SNat.p 1300000) cef2CoverStrips = true ∧
    cef2CoverStrips.all checkCEF2Strip = true := ⟨by rfl, by rfl⟩

/-! ### Soundness of Outer Covers for `CEF_RoA_1`, `NEF_RoA_3`, and `CEF_RoA_2` -/

lemma contig1_find {l : List (SNat × SNat × Nat × Nat × Nat)} {cur stop : SNat} {x : ℝ}
    (hc : checkContig1 cur stop l = true)
    (hlo : cur.toReal / (IV_S : ℝ) ≤ x) (hhi : x < stop.toReal / (IV_S : ℝ)) :
    ∃ a b W W1 W2, (a, b, W, W1, W2) ∈ l ∧
      a.toReal / (IV_S : ℝ) ≤ x ∧ x ≤ b.toReal / (IV_S : ℝ) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  induction l generalizing cur with
  | nil =>
    simp only [checkContig1] at hc
    have hst := div_le_div_of_nonneg_right (SNat.leBool_sound hc) (le_of_lt hS)
    exfalso; linarith
  | cons hd tl ih =>
    rcases hd with ⟨a, b, W, W1, W2⟩
    simp only [checkContig1, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨hac, _⟩, htl⟩
    have ha_le : a.toReal / (IV_S : ℝ) ≤ x :=
      le_trans (div_le_div_of_nonneg_right (SNat.leBool_sound hac) (le_of_lt hS)) hlo
    by_cases hxb : x ≤ b.toReal / (IV_S : ℝ)
    · exact ⟨a, b, W, W1, W2, List.mem_cons_self .., ha_le, hxb⟩
    · push Not at hxb
      rcases ih htl (le_of_lt hxb) with ⟨a', b', W', W1', W2', hm, h1, h2⟩
      exact ⟨a', b', W', W1', W2', List.mem_cons_of_mem _ hm, h1, h2⟩

lemma contig2_find {l : List (SNat × SNat × Nat)} {cur stop : SNat} {x : ℝ}
    (hc : checkContig2 cur stop l = true)
    (hlo : cur.toReal / (IV_S : ℝ) ≤ x) (hhi : x < stop.toReal / (IV_S : ℝ)) :
    ∃ a b W, (a, b, W) ∈ l ∧ a.toReal / (IV_S : ℝ) ≤ x ∧ x ≤ b.toReal / (IV_S : ℝ) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  induction l generalizing cur with
  | nil =>
    simp only [checkContig2] at hc
    have hst := div_le_div_of_nonneg_right (SNat.leBool_sound hc) (le_of_lt hS)
    exfalso; linarith
  | cons hd tl ih =>
    rcases hd with ⟨a, b, W⟩
    simp only [checkContig2, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨hac, _⟩, htl⟩
    have ha_le : a.toReal / (IV_S : ℝ) ≤ x :=
      le_trans (div_le_div_of_nonneg_right (SNat.leBool_sound hac) (le_of_lt hS)) hlo
    by_cases hxb : x ≤ b.toReal / (IV_S : ℝ)
    · exact ⟨a, b, W, List.mem_cons_self .., ha_le, hxb⟩
    · push Not at hxb
      rcases ih htl (le_of_lt hxb) with ⟨a', b', W', hm, h1, h2⟩
      exact ⟨a', b', W', List.mem_cons_of_mem _ hm, h1, h2⟩

lemma mem_unionCover1_of_mem {l : List (SNat × SNat × Nat × Nat × Nat)} {a b : SNat} {W W1 W2 : Nat}
    {p : ℝ × ℝ} (hm : (a, b, W, W1, W2) ∈ l)
    (hx : a.toReal / (IV_S : ℝ) ≤ p.1 ∧ p.1 ≤ b.toReal / (IV_S : ℝ))
    (hy : -((W : ℝ) / 1000) ≤ p.2 ∧ p.2 ≤ (W : ℝ) / 1000) :
    p ∈ unionCover1 l := by
  induction l with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (ih htl)

lemma mem_unionCover2_of_mem {l : List (SNat × SNat × Nat)} {a b : SNat} {W : Nat}
    {p : ℝ × ℝ} (hm : (a, b, W) ∈ l)
    (hx : a.toReal / (IV_S : ℝ) ≤ p.1 ∧ p.1 ≤ b.toReal / (IV_S : ℝ))
    (hy : -((W : ℝ) / 1000) ≤ p.2 ∧ p.2 ≤ (W : ℝ) / 1000) :
    p ∈ unionCover2 l := by
  induction l with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (ih htl)

lemma mem_unionCover3_of_mem {l : List (SNat × SNat × Nat × Nat × Nat)} {a b : SNat} {W W1 W2 : Nat}
    {p : ℝ × ℝ × ℝ} (hm : (a, b, W, W1, W2) ∈ l)
    (hx : a.toReal / (IV_S : ℝ) ≤ p.1 ∧ p.1 ≤ b.toReal / (IV_S : ℝ))
    (hy : -((W1 : ℝ) / 1000) ≤ p.2.1 ∧ p.2.1 ≤ (W1 : ℝ) / 1000)
    (hz : -((W2 : ℝ) / 1000) ≤ p.2.2 ∧ p.2.2 ≤ (W2 : ℝ) / 1000) :
    p ∈ unionCover3 l := by
  induction l with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact Or.inl ⟨hx, hy, hz⟩
    · exact Or.inr (ih htl)

lemma delta0_p1_bounds :
    (6430 / 10000 : ℝ) < delta0_p1 ∧ delta0_p1 < 6440 / 10000 ∧ E1_crit < 6506 / 10000 := by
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
  have hcrit_eq : E1_crit = 32 / 15 - (4 / 5) * (Real.pi - 2 * delta0_p1) := by
    unfold E1_crit E1_cef
    have harg : delta0_p1 + (Real.pi - 2 * delta0_p1) = Real.pi - delta0_p1 := by ring
    rw [harg, Real.cos_pi_sub, cos_delta0_p1]; ring
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  exact ⟨hd0_gt, hd0_lt, by rw [hcrit_eq]; linarith⟩

lemma cef1_strip_energy_bound {a b : SNat} {W W1 W2 : Nat} {θ : ℝ}
    (hchk : checkCEF1Strip (a, b, W, W1, W2) = true)
    (hx : a.toReal / (IV_S : ℝ) ≤ θ ∧ θ ≤ b.toReal / (IV_S : ℝ)) :
    let diff := E1_crit - ((4 / 3) * (4 / 5 - Real.cos (delta0_p1 + θ)) - (4 / 5) * θ)
    125 * diff ≤ ((W : ℝ) / 1000) ^ 2 ∧
    100 * diff ≤ ((W1 : ℝ) / 1000) ^ 2 ∧
    200 * diff ≤ ((W2 : ℝ) / 1000) ^ 2 := by
  intro diff
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  rcases delta0_p1_bounds with ⟨hd0_gt, hd0_lt, hcrit_lt⟩
  unfold checkCEF1Strip at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hda⟩, hdb⟩, hW⟩, hW1⟩, hW2⟩
  have hd_mem : (⟨SNat.add a (SNat.p 643000), SNat.add b (SNat.p 644000)⟩ : IV).mem (delta0_p1 + θ) := by
    unfold IV.mem
    rw [SNat.add_toReal, SNat.add_toReal, add_div, add_div]
    simp only [snat_p_toReal, Nat.cast_ofNat]
    have h1 : (643000 : ℝ) / (IV_S : ℝ) = 6430 / 10000 := by norm_num [IV_S]
    have h2 : (644000 : ℝ) / (IV_S : ℝ) = 6440 / 10000 := by norm_num [IV_S]
    rw [h1, h2]; exact ⟨by linarith, by linarith⟩
  have hd_b : |delta0_p1 + θ| ≤ 4 := by
    have h1 := div_le_div_of_nonneg_right (SNat.leBool_sound hda) (le_of_lt hS)
    have h2 := div_le_div_of_nonneg_right (SNat.leBool_sound hdb) (le_of_lt hS)
    have hlo4 : (SNat.m 4000000).toReal / (IV_S : ℝ) = -4 := by norm_num [SNat.toReal, IV_S]
    have hhi4 : (SNat.p 4000000).toReal / (IV_S : ℝ) = 4 := by norm_num [SNat.toReal, IV_S]
    rw [hlo4] at h1; rw [hhi4] at h2
    rw [abs_le]; exact ⟨le_trans h1 hd_mem.1, le_trans hd_mem.2 h2⟩
  have hcos_hi := (mem_ivSinCosTight hd_mem hd_b).2.2
  set cosHi := (ivSinCosTight ⟨SNat.add a (SNat.p 643000), SNat.add b (SNat.p 644000)⟩).2.hi
  set num15 := SNat.add (SNat.add (SNat.mul (SNat.p 20) cosHi) (SNat.mul (SNat.p 12) b)) (SNat.m 6241000)
  have hnum_eq : num15.toReal = 20 * cosHi.toReal + 12 * b.toReal - 6241000 := by
    simp only [num15, SNat.add_toReal, SNat.mul_toReal, snat_p_toReal, snat_m_toReal, Nat.cast_ofNat]; ring
  have hdiff_le : 15 * (IV_S : ℝ) * diff ≤ num15.toReal := by
    rw [hnum_eq]
    have hcos' : (IV_S : ℝ) * Real.cos (delta0_p1 + θ) ≤ cosHi.toReal :=
      (le_div_iff₀' hS).mp hcos_hi
    have hb' : (IV_S : ℝ) * θ ≤ b.toReal := (le_div_iff₀' hS).mp hx.2
    have hSval : (IV_S : ℝ) = 1000000 := by norm_num [IV_S]
    dsimp only [diff]
    rw [hSval] at hcos' hb' ⊢
    linarith
  have hW_R := SNat.leBool_sound hW
  have hW1_R := SNat.leBool_sound hW1
  have hW2_R := SNat.leBool_sound hW2
  simp only [SNat.mul_toReal, snat_p_toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hW_R hW1_R hW2_R
  have hSval : (IV_S : ℝ) = 1000000 := by norm_num [IV_S]
  rw [hSval] at hdiff_le
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

lemma cef1_subset_cover : CEF_RoA_1 ⊆ unionCover1 cef1CoverStrips := by
  intro p hp
  rcases hp with ⟨habs, hth_le, hE⟩
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  rcases delta0_p1_bounds with ⟨hd0_gt, _, _⟩
  have hpi_lt : Real.pi < 3142 / 1000 := by linarith [Real.pi_lt_d4]
  have hlo : (SNat.m 3142000).toReal / (IV_S : ℝ) ≤ p.1 := by
    rw [abs_lt] at habs; norm_num [SNat.toReal, IV_S]; linarith
  have hhi : p.1 < (SNat.p 1858000).toReal / (IV_S : ℝ) := by
    norm_num [SNat.toReal, IV_S]; linarith
  rcases contig1_find cef1_cover_ok.1 hlo hhi with ⟨a, b, W, W1, W2, hmem, hxa, hxb⟩
  have hchk := List.all_eq_true.mp cef1_cover_ok.2 (a, b, W, W1, W2) hmem
  have hbd := (cef1_strip_energy_bound hchk ⟨hxa, hxb⟩).1
  unfold E1_cef at hE
  have hw2 : p.2 ^ 2 ≤ ((W : ℝ) / 1000) ^ 2 := by linarith
  have hw_abs : |p.2| ≤ (W : ℝ) / 1000 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W : ℝ) / 1000)] at hw2
    exact hw2
  rw [abs_le] at hw_abs
  exact mem_unionCover1_of_mem hmem ⟨hxa, hxb⟩ hw_abs

lemma nef3_subset_cover : NEF_RoA_3 ⊆ unionCover3 cef1CoverStrips := by
  intro p hp
  rcases hp with ⟨habs, hth_le, hE⟩
  rcases delta0_p1_bounds with ⟨hd0_gt, _, _⟩
  have hpi_lt : Real.pi < 3142 / 1000 := by linarith [Real.pi_lt_d4]
  have hlo : (SNat.m 3142000).toReal / (IV_S : ℝ) ≤ p.1 := by
    rw [abs_lt] at habs; norm_num [SNat.toReal, IV_S]; linarith
  have hhi : p.1 < (SNat.p 1858000).toReal / (IV_S : ℝ) := by
    norm_num [SNat.toReal, IV_S]; linarith
  rcases contig1_find cef1_cover_ok.1 hlo hhi with ⟨a, b, W, W1, W2, hmem, hxa, hxb⟩
  have hchk := List.all_eq_true.mp cef1_cover_ok.2 (a, b, W, W1, W2) hmem
  rcases cef1_strip_energy_bound hchk ⟨hxa, hxb⟩ with ⟨_, hbd1, hbd2⟩
  unfold E3_nef at hE
  have hw1_sq : p.2.1 ^ 2 ≤ ((W1 : ℝ) / 1000) ^ 2 := by nlinarith [sq_nonneg p.2.2]
  have hw2_sq : p.2.2 ^ 2 ≤ ((W2 : ℝ) / 1000) ^ 2 := by nlinarith [sq_nonneg p.2.1]
  have hw1_abs : |p.2.1| ≤ (W1 : ℝ) / 1000 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W1 : ℝ) / 1000)] at hw1_sq
    exact hw1_sq
  have hw2_abs : |p.2.2| ≤ (W2 : ℝ) / 1000 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W2 : ℝ) / 1000)] at hw2_sq
    exact hw2_sq
  rw [abs_le] at hw1_abs hw2_abs
  exact mem_unionCover3_of_mem hmem ⟨hxa, hxb⟩ hw1_abs hw2_abs

lemma delta0_p2_and_crit_bounds :
    (567 / 1000 : ℝ) < delta0_p2 ∧ delta0_p2 < 568 / 1000 ∧
    (1859 / 1000 : ℝ) < delta_su ∧ delta_su < 1866 / 1000 ∧
    E2_sat_crit < 251 / 1000 := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hd02_gt : 567 / 1000 < delta0_p2 := by
    unfold delta0_p2
    have h1 : (2835 / 10000 : ℝ) < Real.arcsin (7 / 25) := by
      rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (by norm_num)]
      have hs := Real.sin_bound (x := (2835 / 10000 : ℝ)) (by norm_num)
      rw [abs_le] at hs; norm_num at hs ⊢; linarith
    linarith
  have hd02_lt : delta0_p2 < 568 / 1000 := by
    unfold delta0_p2
    have h1 : Real.arcsin (7 / 25) < (284 / 1000 : ℝ) := by
      rw [Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
      have hs := Real.sin_bound (x := (284 / 1000 : ℝ)) (by norm_num)
      rw [abs_le] at hs; norm_num at hs ⊢; linarith
    linarith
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
  have hsin_dsu_lt : Real.sin (delta_su / 2) < 8020 / 10000 := by
    unfold delta_su
    have harg : 2 * Real.arccos (224 / 375) / 2 = Real.arccos (224 / 375) := by ring
    rw [harg, Real.sin_arccos]
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8020 / 10000)).mpr (by norm_num)
  have hcrit : E2_sat_crit < 251 / 1000 := by
    unfold E2_sat_crit Phi_sat_pos
    linarith
  exact ⟨hd02_gt, hd02_lt, hdsu_gt, hdsu_lt, hcrit⟩

lemma cef2_subset_cover : CEF_RoA_2 ⊆ unionCover2 cef2CoverStrips := by
  intro p hp
  rcases hp with ⟨habs, hth_le, hE⟩
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  rcases delta0_p2_and_crit_bounds with ⟨hd02_gt, hd02_lt, _, hdsu_lt, hcrit_lt⟩
  have hpi_lt : Real.pi < 3142 / 1000 := by linarith [Real.pi_lt_d4]
  have hlo : (SNat.m 3142000).toReal / (IV_S : ℝ) ≤ p.1 := by
    rw [abs_lt] at habs; norm_num [SNat.toReal, IV_S]; linarith
  have hhi : p.1 < (SNat.p 1300000).toReal / (IV_S : ℝ) := by
    norm_num [SNat.toReal, IV_S]; linarith
  rcases contig2_find cef2_cover_ok.1 hlo hhi with ⟨a, b, W, hmem, hxa, hxb⟩
  have hchk := List.all_eq_true.mp cef2_cover_ok.2 (a, b, W) hmem
  unfold checkCEF2Strip at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨_, hhlo⟩, hhhi⟩, hineq⟩
  set hLo := SNat.divFloor (SNat.add a (SNat.p 567000)) 2
  set hHi := SNat.divCeil (SNat.add b (SNat.p 568000)) 2
  have hhalf_mem : (⟨hLo, hHi⟩ : IV).mem ((delta0_p2 + p.1) / 2) := by
    have hfl := SNat.divFloor_le (SNat.add a (SNat.p 567000)) (by norm_num : 0 < 2)
    have hcl := SNat.le_divCeil (SNat.add b (SNat.p 568000)) (by norm_num : 0 < 2)
    rw [SNat.add_toReal, snat_p_toReal] at hfl hcl
    have h567 : (567000 : ℝ) / (IV_S : ℝ) = 567 / 1000 := by norm_num [IV_S]
    have h568 : (568000 : ℝ) / (IV_S : ℝ) = 568 / 1000 := by norm_num [IV_S]
    unfold IV.mem; constructor
    · calc hLo.toReal / IV_S ≤ ((a.toReal + (567000 : Nat)) / (2 : Nat)) / IV_S :=
            div_le_div_of_nonneg_right hfl (le_of_lt hS)
        _ = (a.toReal / IV_S + (567000 : ℝ) / IV_S) / 2 := by push_cast; ring
        _ ≤ (delta0_p2 + p.1) / 2 := by rw [h567]; linarith
    · calc (delta0_p2 + p.1) / 2 ≤ (b.toReal / IV_S + (568000 : ℝ) / IV_S) / 2 := by
            rw [h568]; linarith
        _ = ((b.toReal + (568000 : Nat)) / (2 : Nat)) / IV_S := by push_cast; ring
        _ ≤ hHi.toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
  have hhalf_b : |(delta0_p2 + p.1) / 2| ≤ 4 := by
    have h1 := div_le_div_of_nonneg_right (SNat.leBool_sound hhlo) (le_of_lt hS)
    have h2 := div_le_div_of_nonneg_right (SNat.leBool_sound hhhi) (le_of_lt hS)
    have hlo4 : (SNat.m 4000000).toReal / (IV_S : ℝ) = -4 := by norm_num [SNat.toReal, IV_S]
    have hhi4 : (SNat.p 4000000).toReal / (IV_S : ℝ) = 4 := by norm_num [SNat.toReal, IV_S]
    rw [hlo4] at h1; rw [hhi4] at h2
    rw [abs_le]; exact ⟨le_trans h1 hhalf_mem.1, le_trans hhalf_mem.2 h2⟩
  have hsin_mem := (mem_ivSinCosTight hhalf_mem hhalf_b).1
  set sI := (ivSinCosTight ⟨hLo, hHi⟩).1
  set sLo : Nat :=
    if SNat.leBool (SNat.p 0) sI.lo then sI.lo.absNat
    else if SNat.leBool sI.hi (SNat.p 0) then sI.hi.absNat
    else 0
  have hsLo_le : (sLo : ℝ) / (IV_S : ℝ) ≤ |Real.sin ((delta0_p2 + p.1) / 2)| := by
    dsimp only [sLo]
    split_ifs with hp0 hn0
    · have h0 := SNat.leBool_sound hp0
      simp only [SNat.toReal, Nat.cast_zero] at h0
      have habs_lo : (sI.lo.absNat : ℝ) = sI.lo.toReal := by
        cases h : sI.lo with
        | p n => simp [SNat.absNat, SNat.toReal]
        | m n =>
          rw [h] at h0
          have : n = 0 := by exact_mod_cast le_antisymm (by linarith : (n : ℝ) ≤ 0) (Nat.cast_nonneg n)
          subst this; simp [SNat.absNat, SNat.toReal]
      rw [habs_lo]
      have hge0 : 0 ≤ Real.sin ((delta0_p2 + p.1) / 2) :=
        le_trans (div_nonneg h0 (le_of_lt hS)) hsin_mem.1
      rw [abs_of_nonneg hge0]; exact hsin_mem.1
    · have h0 := SNat.leBool_sound hn0
      simp only [SNat.toReal, Nat.cast_zero] at h0
      have habs_hi : (sI.hi.absNat : ℝ) = -sI.hi.toReal := by
        cases h : sI.hi with
        | m n => simp [SNat.absNat, SNat.toReal]
        | p n =>
          rw [h] at h0
          have : n = 0 := by exact_mod_cast le_antisymm (by linarith : (n : ℝ) ≤ 0) (Nat.cast_nonneg n)
          subst this; simp [SNat.absNat, SNat.toReal]
      rw [habs_hi, neg_div]
      have hle0 : Real.sin ((delta0_p2 + p.1) / 2) ≤ 0 :=
        le_trans hsin_mem.2 (div_nonpos_of_nonpos_of_nonneg h0 (le_of_lt hS))
      rw [abs_of_nonpos hle0]; linarith [hsin_mem.2]
    · simp only [Nat.cast_zero, zero_div]; exact abs_nonneg _
  have hhub_mono := huberSat_mono (by positivity : (0 : ℝ) ≤ (sLo : ℝ) / (IV_S : ℝ)) hsLo_le
  set hubScaled : SNat :=
    if Nat.ble sLo 450000 then SNat.p (Nat.mul 5000 (Nat.mul sLo sLo))
    else SNat.add (SNat.p (Nat.mul 4500000000 sLo)) (SNat.m 1012500000000000)
  have hhub_eq : hubScaled.toReal = 125 * 15 * (1000000000000 : ℝ) * huberSat ((sLo : ℝ) / (IV_S : ℝ)) := by
    dsimp only [hubScaled]; unfold huberSat
    have hSval : (IV_S : ℝ) = 1000000 := by norm_num [IV_S]
    by_cases hble : sLo ≤ 450000
    · have hb1 : Nat.ble sLo 450000 = true := Nat.ble_eq.mpr hble
      have hleR : (sLo : ℝ) / (IV_S : ℝ) ≤ 9 / 20 := by
        rw [hSval]; have : (sLo : ℝ) ≤ 450000 := by exact_mod_cast hble
        linarith
      simp only [hb1, hleR, ↓reduceIte]
      rw [hSval]
      simp only [snat_p_toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · have hb1 : Nat.ble sLo 450000 = false := by
        cases hc : Nat.ble sLo 450000 with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hc) hble
      have hgtR : ¬((sLo : ℝ) / (IV_S : ℝ) ≤ 9 / 20) := by
        rw [hSval]; push Not
        have : (450000 : ℝ) < (sLo : ℝ) := by exact_mod_cast Nat.lt_of_not_le hble
        linarith
      simp only [hb1, Bool.false_eq_true, hgtR, ↓reduceIte]
      rw [hSval]
      simp only [SNat.add_toReal, snat_p_toReal, snat_m_toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hineqR := SNat.leBool_sound hineq
  simp only [SNat.add_toReal, SNat.neg_toReal, SNat.mul_toReal, snat_p_toReal,
    Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hineqR
  rw [hhub_eq] at hineqR
  have hb' : (IV_S : ℝ) * p.1 ≤ b.toReal := (le_div_iff₀' hS).mp hxb
  have hSval : (IV_S : ℝ) = 1000000 := by norm_num [IV_S]
  rw [hSval] at hb'
  unfold E2_sat_cef_global at hE
  have hw2 : p.2 ^ 2 ≤ ((W : ℝ) / 1000) ^ 2 := by nlinarith
  have hw_abs : |p.2| ≤ (W : ℝ) / 1000 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W : ℝ) / 1000)] at hw2
    exact hw2
  rw [abs_le] at hw_abs
  exact mem_unionCover2_of_mem hmem ⟨hxa, hxb⟩ hw_abs

/-! ### Main Kernel-Verified RoA Volume Comparison Theorems -/

lemma p1_sos_phys_vol_ge :
    10 * ((sumArea2 p1PhysStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) ≤
      volume SOS_RoA_1_phys := by
  have hsub : unionStrips2 p1PhysStrips ⊆ SOS_RoA_1_phys := by
    intro q hq
    rcases unionStrips2_subset_poly p1_V_int (SNat.p (Nat.mul 9600 IV_S)) false (some (SNat.p 1570000))
      p1PhysStrips p1Phys_poly_ok q hq with ⟨habs, hy, hv⟩
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    dsimp only [yBoundProp] at hy
    simp only [Bool.false_eq_true, ↓reduceIte, snat_p_toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hy hv
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hy' : |q.2| ≤ 5 * Real.pi := by norm_num [IV_S] at hy; linarith
    have hv' : V1 q.1 q.2 ≤ 96 / 100 := by
      unfold V1 p1_DV
      have hr : ((9600 : ℝ) * (IV_S : ℝ)) / (IV_S : ℝ) = 9600 := by field_simp [ne_of_gt hS]
      rw [hr] at hv; linarith
    exact ⟨habs, hy', hv'⟩
  rw [← volume_unionStrips2 p1Phys_disjoint_ok]
  exact measure_mono hsub

lemma p1_sos_full_vol_ge :
    10 * ((sumArea2 p1FullStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) ≤
      volume SOS_RoA_1 := by
  have hsub : unionStrips2 p1FullStrips ⊆ SOS_RoA_1 := by
    intro q hq
    rcases unionStrips2_subset_poly p1_V_int (SNat.p (Nat.mul 9600 IV_S)) false none
      p1FullStrips p1Full_poly_ok q hq with ⟨habs, _, hv⟩
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    simp only [Bool.false_eq_true, ↓reduceIte, snat_p_toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hv
    have hv' : V1 q.1 q.2 ≤ 96 / 100 := by
      unfold V1 p1_DV
      have hr : ((9600 : ℝ) * (IV_S : ℝ)) / (IV_S : ℝ) = 9600 := by field_simp [ne_of_gt hS]
      rw [hr] at hv; linarith
    exact ⟨habs, hv'⟩
  rw [← volume_unionStrips2 p1Full_disjoint_ok]
  exact measure_mono hsub

lemma p2_sos_phys_vol_ge :
    10 * ((sumArea2 p2PhysStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) ≤
      volume SOS_RoA_2_phys := by
  have hsub : unionStrips2 p2PhysStrips ⊆ SOS_RoA_2_phys := by
    intro q hq
    rcases unionStrips2_subset_poly p2_V_int (SNat.p (Nat.mul 9500 IV_S)) true (some (SNat.p 1570000))
      p2PhysStrips p2Phys_poly_ok q hq with ⟨habs, hy, hv⟩
    have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
    dsimp only [yBoundProp] at hy
    simp only [↓reduceIte, snat_p_toReal, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hy hv
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hy' : |q.2| ≤ 5 * Real.pi := by norm_num [IV_S] at hy; linarith
    have hv' : V2 q.1 q.2 ≤ 19 / 20 := by
      unfold V2 p2_DV
      have hr : ((9500 : ℝ) * (IV_S : ℝ)) / (IV_S : ℝ) = 9500 := by field_simp [ne_of_gt hS]
      rw [hr] at hv; linarith
    exact ⟨habs, hy', hv'⟩
  rw [← volume_unionStrips2 p2Phys_disjoint_ok]
  exact measure_mono hsub

lemma p3_sos_vol_ge :
    100 * ((sumVol3 p3Strips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) ≤
      volume SOS_RoA_3 := by
  rw [← volume_unionStrips3 p3_disjoint_ok]
  exact measure_mono (unionStrips3_subset_V3 p3Strips p3_poly_ok)

lemma cef1_vol_le :
    volume CEF_RoA_1 ≤ ((sumCover1 cef1CoverStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000) := by
  have hle : (cef1CoverStrips.all fun (a, b, _, _, _) => SNat.leBool a b) = true := by rfl
  exact le_trans (measure_mono cef1_subset_cover) (volume_unionCover1_le hle)

lemma cef2_vol_le :
    volume CEF_RoA_2 ≤ ((sumCover2 cef2CoverStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000) := by
  have hle : (cef2CoverStrips.all fun (a, b, _) => SNat.leBool a b) = true := by rfl
  exact le_trans (measure_mono cef2_subset_cover) (volume_unionCover2_le hle)

lemma nef3_vol_le :
    volume NEF_RoA_3 ≤ ((sumCover3 cef1CoverStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000000) := by
  have hle : (cef1CoverStrips.all fun (a, b, _, _, _) => SNat.leBool a b) = true := by rfl
  exact le_trans (measure_mono nef3_subset_cover) (volume_unionCover3_le hle)

lemma ennreal_nat_ratio_lt {k A B : Nat} (hlt : k * B * IV_S < 10000 * A) :
    (k : ℝ≥0∞) * ((B : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)) <
      10 * (A : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) := by
  have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
  have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
  have h1000_0 : (1000 : ℝ≥0∞) ≠ 0 := by norm_num
  have h1000_t : (1000 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hS2_0 : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ 0 := mul_ne_zero hS0 hS0
  have hS2_t : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hSt hSt
  have hden_0 : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * 1000 ≠ 0 := mul_ne_zero hS2_0 h1000_0
  have hden_t : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * 1000 ≠ ⊤ := ENNReal.mul_ne_top hS2_t h1000_t
  have hlt' : ((k * B * IV_S : Nat) : ℝ≥0∞) < ((10000 * A : Nat) : ℝ≥0∞) := Nat.cast_lt.mpr hlt
  have hdiv := ENNReal.div_lt_div_right (c := (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * 1000) hden_0 hden_t hlt'
  have hlhs : ((k * B * IV_S : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * 1000) =
      (k : ℝ≥0∞) * ((B : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)) := by
    push_cast
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hS2_0) (Or.inl hS2_t),
      ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt),
      ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
    calc (IV_S : ℝ≥0∞)⁻¹ * (IV_S : ℝ≥0∞)⁻¹ * (1000 : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * (B : ℝ≥0∞) * (IV_S : ℝ≥0∞))
        = (k : ℝ≥0∞) * ((IV_S : ℝ≥0∞)⁻¹ * (1000 : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞)) * ((IV_S : ℝ≥0∞)⁻¹ * (IV_S : ℝ≥0∞)) := by ring
      _ = (k : ℝ≥0∞) * ((IV_S : ℝ≥0∞)⁻¹ * (1000 : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞)) * 1 := by rw [ENNReal.inv_mul_cancel hS0 hSt]
      _ = (k : ℝ≥0∞) * ((IV_S : ℝ≥0∞)⁻¹ * (1000 : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞)) := mul_one _
  have hrhs : ((10000 * A : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * 1000) =
      10 * (A : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) := by
    push_cast
    have h10k : (10000 : ℝ≥0∞) = 10 * 1000 := by norm_num
    rw [h10k, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hS2_0) (Or.inl hS2_t)]
    calc ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (1000 : ℝ≥0∞)⁻¹ * (10 * 1000 * (A : ℝ≥0∞))
        = ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (10 * (A : ℝ≥0∞)) * ((1000 : ℝ≥0∞)⁻¹ * 1000) := by ring
      _ = ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (10 * (A : ℝ≥0∞)) * 1 := by rw [ENNReal.inv_mul_cancel h1000_0 h1000_t]
      _ = ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (10 * (A : ℝ≥0∞)) := mul_one _
  rw [hlhs, hrhs] at hdiv
  exact hdiv

lemma ennreal_nat_ratio3_lt {k A B : Nat} (hlt : k * B * IV_S < 100 * A) :
    (k : ℝ≥0∞) * ((B : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000000)) <
      100 * (A : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) := by
  have hSval : (IV_S : ℝ≥0∞) = 1000000 := by norm_num [IV_S]
  have hS0 : (IV_S : ℝ≥0∞) ≠ 0 := by norm_num [IV_S]
  have hSt : (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top IV_S
  have hS2_0 : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ 0 := mul_ne_zero hS0 hS0
  have hS2_t : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hSt hSt
  have hS3_0 : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ 0 := mul_ne_zero hS2_0 hS0
  have hS3_t : (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hS2_t hSt
  have hlt' : ((k * B * IV_S : Nat) : ℝ≥0∞) < ((100 * A : Nat) : ℝ≥0∞) := Nat.cast_lt.mpr hlt
  have hdiv := ENNReal.div_lt_div_right (c := (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) hS3_0 hS3_t hlt'
  have hlhs : ((k * B * IV_S : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) =
      (k : ℝ≥0∞) * ((B : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000000)) := by
    push_cast
    rw [← hSval, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hS2_0) (Or.inl hS2_t)]
    calc ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (IV_S : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * (B : ℝ≥0∞) * (IV_S : ℝ≥0∞))
        = (k : ℝ≥0∞) * (((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (B : ℝ≥0∞)) * ((IV_S : ℝ≥0∞)⁻¹ * (IV_S : ℝ≥0∞)) := by ring
      _ = (k : ℝ≥0∞) * (((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (B : ℝ≥0∞)) * 1 := by rw [ENNReal.inv_mul_cancel hS0 hSt]
      _ = (k : ℝ≥0∞) * (((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞))⁻¹ * (B : ℝ≥0∞)) := mul_one _
  rw [hlhs] at hdiv
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hdiv

lemma p1_phys_ratio_nat :
    Nat.blt (Nat.mul (Nat.mul 3 (sumCover1 cef1CoverStrips)) IV_S) (Nat.mul 10000 (sumArea2 p1PhysStrips)) = true := by rfl

lemma p1_full_ratio_nat :
    Nat.blt (Nat.mul (Nat.mul 4 (sumCover1 cef1CoverStrips)) IV_S) (Nat.mul 10000 (sumArea2 p1FullStrips)) = true := by rfl

lemma p2_phys_ratio_nat :
    Nat.blt (Nat.mul (Nat.mul 5 (sumCover2 cef2CoverStrips)) IV_S) (Nat.mul 10000 (sumArea2 p2PhysStrips)) = true := by rfl

lemma p3_3d_ratio_nat :
    Nat.blt (Nat.mul (Nat.mul 4 (sumCover3 cef1CoverStrips)) IV_S) (Nat.mul 100 (sumVol3 p3Strips)) = true := by rfl

/-- **Pillar 1 Physical-Window RoA Expansion (`> 3×` / `+200%+` even inside `|ω| ≤ 5π` rad/s = ±2.5 Hz):**
The SOS-certified RoA clipped to `|ω| ≤ 5π` has strictly more than 3× the Lebesgue area of the entire
Classical Energy Function stability well. -/
theorem p1_roa_phys_gt_3x_cef :
    3 * volume CEF_RoA_1 < volume SOS_RoA_1_phys := by
  calc 3 * volume CEF_RoA_1
      ≤ 3 * (((sumCover1 cef1CoverStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)) :=
        mul_le_mul_of_nonneg_left cef1_vol_le (by positivity)
    _ < 10 * ((sumArea2 p1PhysStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) :=
        ennreal_nat_ratio_lt (Nat.blt_eq.mp p1_phys_ratio_nat)
    _ ≤ volume SOS_RoA_1_phys := p1_sos_phys_vol_ge

/-- **Pillar 1 Full Single-Period RoA Expansion (`> 4×` / `+300%+` on `|θ| < π`):** -/
theorem p1_roa_full_gt_4x_cef :
    4 * volume CEF_RoA_1 < volume SOS_RoA_1 := by
  calc 4 * volume CEF_RoA_1
      ≤ 4 * (((sumCover1 cef1CoverStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)) :=
        mul_le_mul_of_nonneg_left cef1_vol_le (by positivity)
    _ < 10 * ((sumArea2 p1FullStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) :=
        ennreal_nat_ratio_lt (Nat.blt_eq.mp p1_full_ratio_nat)
    _ ≤ volume SOS_RoA_1 := p1_sos_full_vol_ge

/-- **Pillar 2 Hybrid Current-Saturated Physical-Window RoA Expansion (`> 5×` / `+400%+` inside `|ω| ≤ 5π` rad/s):** -/
theorem p2_sat_roa_phys_gt_5x_cef :
    5 * volume CEF_RoA_2 < volume SOS_RoA_2_phys := by
  calc 5 * volume CEF_RoA_2
      ≤ 5 * (((sumCover2 cef2CoverStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000)) :=
        mul_le_mul_of_nonneg_left cef2_vol_le (by positivity)
    _ < 10 * ((sumArea2 p2PhysStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) :=
        ennreal_nat_ratio_lt (Nat.blt_eq.mp p2_phys_ratio_nat)
    _ ≤ volume SOS_RoA_2_phys := p2_sos_phys_vol_ge

/-- **Pillar 3 Irreducible 3D Coupled 2-Bus Network RoA Expansion (`> 4×` / `+300%+` 3D Lebesgue volume):** -/
theorem p3_twobus_3d_roa_gt_4x_nef :
    4 * volume NEF_RoA_3 < volume SOS_RoA_3 := by
  calc 4 * volume NEF_RoA_3
      ≤ 4 * (((sumCover3 cef1CoverStrips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * 1000000)) :=
        mul_le_mul_of_nonneg_left nef3_vol_le (by positivity)
    _ < 100 * ((sumVol3 p3Strips : Nat) : ℝ≥0∞) / ((IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞) * (IV_S : ℝ≥0∞)) :=
        ennreal_nat_ratio3_lt (Nat.blt_eq.mp p3_3d_ratio_nat)
    _ ≤ volume SOS_RoA_3 := p3_sos_vol_ge

end

end GFMGrid
