/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.PolyCircle
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Pure Exact-`Nat` (`SNat`) Outward-Rounded Interval Arithmetic & Transcendental Enclosures

Provides pure GMP-`Nat` (`SNat`) outward-rounded interval arithmetic at fixed integer scale
`S = 10^6`, exact polynomial interval evaluation `evalPolyIV`, and rigorous Mathlib-backed
enclosures for `Real.exp`, `Real.sin`, and `Real.cos` using `Real.exp_bound`, `Real.sin_bound`,
`Real.cos_bound`, and exact double-angle / repeated-squaring identities.

Zero `Float`, zero `native_decide`, pure `Nat` kernel reduction.
-/

@[expose] public section

namespace GFMGrid

/-- Fixed decimal scale `S = 10^6` for interval arithmetic. -/
def IV_S : Nat := 1000000

/-- Signed-Nat closed interval `[lo / IV_S, hi / IV_S]`. -/
structure IV where
  lo : SNat
  hi : SNat
  deriving DecidableEq

/-- Real membership in a scaled interval `I`. -/
def IV.mem (I : IV) (x : ℝ) : Prop :=
  I.lo.toReal / (IV_S : ℝ) ≤ x ∧ x ≤ I.hi.toReal / (IV_S : ℝ)

/-- Exact floor division of `SNat` by positive `d : Nat`: `divFloor x d ≤ x / d`. -/
@[inline] def SNat.divFloor (x : SNat) (d : Nat) : SNat :=
  match x with
  | .p n => .p ((n / d))
  | .m n =>
    if Nat.beq (Nat.mod n d) 0 then .m ((n / d))
    else .m (Nat.add ((n / d)) 1)

/-- Exact ceiling division of `SNat` by positive `d : Nat`: `x / d ≤ divCeil x d`. -/
@[inline] def SNat.divCeil (x : SNat) (d : Nat) : SNat :=
  match x with
  | .p n =>
    if Nat.beq (Nat.mod n d) 0 then .p ((n / d))
    else .p (Nat.add ((n / d)) 1)
  | .m n => .m ((n / d))

lemma SNat.divFloor_le (x : SNat) {d : Nat} (hd : 0 < d) :
    (SNat.divFloor x d).toReal ≤ x.toReal / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdR]
  cases x with
  | p n =>
    simp only [SNat.divFloor, SNat.toReal]
    have hmul : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    exact_mod_cast hmul
  | m n =>
    unfold SNat.divFloor
    by_cases hmod : n % d = 0
    · have hb : Nat.beq (Nat.mod n d) 0 = true := Nat.beq_eq.mpr hmod
      simp only [hb, ↓reduceIte, SNat.toReal]
      have hdiv : (n / d) * d = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have hcast : ((n / d : Nat) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      linarith
    · have hb : Nat.beq (Nat.mod n d) 0 = false := by
        cases h' : Nat.beq (Nat.mod n d) 0
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hmod
      simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.add_eq, Nat.cast_add, Nat.cast_one]
      have hlt : n < (n / d + 1) * d := by
        have hdm := Nat.div_add_mod n d
        have hm := Nat.mod_lt n hd
        nlinarith
      have hcast : (n : ℝ) ≤ (((n / d + 1) * d : Nat) : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
      linarith

lemma SNat.le_divCeil (x : SNat) {d : Nat} (hd : 0 < d) :
    x.toReal / (d : ℝ) ≤ (SNat.divCeil x d).toReal := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  cases x with
  | p n =>
    unfold SNat.divCeil
    by_cases hmod : n % d = 0
    · have hb : Nat.beq (Nat.mod n d) 0 = true := Nat.beq_eq.mpr hmod
      simp only [hb, ↓reduceIte, SNat.toReal]
      have hdiv : (n / d) * d = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have hcast : ((n / d : Nat) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      linarith
    · have hb : Nat.beq (Nat.mod n d) 0 = false := by
        cases h' : Nat.beq (Nat.mod n d) 0
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hmod
      simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.add_eq, Nat.cast_add, Nat.cast_one]
      have hlt : n < (n / d + 1) * d := by
        have hdm := Nat.div_add_mod n d
        have hm := Nat.mod_lt n hd
        nlinarith
      have hcast : (n : ℝ) ≤ (((n / d + 1) * d : Nat) : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
      linarith
  | m n =>
    simp only [SNat.divCeil, SNat.toReal]
    have hmul : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    have hcast : ((n / d : Nat) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
    linarith

/-- Pure `SNat` `≤` comparison. -/
@[inline] def SNat.leBool : SNat → SNat → Bool
  | .p a, .p b => Nat.ble a b
  | .m _, .p _ => true
  | .p a, .m b => Nat.beq a 0 && Nat.beq b 0
  | .m a, .m b => Nat.ble b a

lemma SNat.leBool_sound {x y : SNat} (h : SNat.leBool x y = true) : x.toReal ≤ y.toReal := by
  cases x with
  | p a =>
    cases y with
    | p b =>
      simp only [SNat.leBool, Nat.ble_eq] at h
      simp only [SNat.toReal]
      exact Nat.cast_le.mpr h
    | m b =>
      simp only [SNat.leBool, Bool.and_eq_true, Nat.beq_eq] at h
      simp [SNat.toReal, h.1, h.2]
  | m a =>
    cases y with
    | p b =>
      simp only [SNat.toReal]
      have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    | m b =>
      simp only [SNat.leBool, Nat.ble_eq] at h
      simp only [SNat.toReal]
      have : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h
      linarith

lemma SNat.leBool_false_le {x y : SNat} (h : SNat.leBool x y = false) : y.toReal ≤ x.toReal := by
  cases x with
  | p a =>
    cases y with
    | p b =>
      simp only [SNat.leBool] at h
      have hlt : b < a := by
        by_contra hge
        have : Nat.ble a b = true := Nat.ble_eq.mpr (Nat.le_of_not_lt hge)
        rw [this] at h; contradiction
      simp only [SNat.toReal]; exact Nat.cast_le.mpr (le_of_lt hlt)
    | m b =>
      simp only [SNat.toReal]
      have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
  | m a =>
    cases y with
    | p b => simp [SNat.leBool] at h
    | m b =>
      simp only [SNat.leBool] at h
      have hlt : a < b := by
        by_contra hge
        have : Nat.ble b a = true := Nat.ble_eq.mpr (Nat.le_of_not_lt hge)
        rw [this] at h; contradiction
      simp only [SNat.toReal]
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
      linarith

@[inline] def SNat.minS (x y : SNat) : SNat := if SNat.leBool x y then x else y
@[inline] def SNat.maxS (x y : SNat) : SNat := if SNat.leBool x y then y else x

lemma SNat.minS_le_left (x y : SNat) : (SNat.minS x y).toReal ≤ x.toReal := by
  unfold SNat.minS
  cases h : SNat.leBool x y
  · simpa using SNat.leBool_false_le h
  · simp

lemma SNat.minS_le_right (x y : SNat) : (SNat.minS x y).toReal ≤ y.toReal := by
  unfold SNat.minS
  cases h : SNat.leBool x y
  · simp
  · simpa using SNat.leBool_sound h

lemma SNat.left_le_maxS (x y : SNat) : x.toReal ≤ (SNat.maxS x y).toReal := by
  unfold SNat.maxS
  cases h : SNat.leBool x y
  · simp
  · simpa using SNat.leBool_sound h

lemma SNat.right_le_maxS (x y : SNat) : y.toReal ≤ (SNat.maxS x y).toReal := by
  unfold SNat.maxS
  cases h : SNat.leBool x y
  · simpa using SNat.leBool_false_le h
  · simp

/-- Interval operations (outward-rounded at scale `IV_S`). -/
def IV.const (c : SNat) : IV := ⟨SNat.mul c (SNat.p IV_S), SNat.mul c (SNat.p IV_S)⟩
def IV.add (I J : IV) : IV := ⟨SNat.add I.lo J.lo, SNat.add I.hi J.hi⟩
def IV.neg (I : IV) : IV := ⟨I.hi.neg, I.lo.neg⟩
def IV.sub (I J : IV) : IV := IV.add I (IV.neg J)

def IV.mul (I J : IV) : IV :=
  let p1 := SNat.mul I.lo J.lo
  let p2 := SNat.mul I.lo J.hi
  let p3 := SNat.mul I.hi J.lo
  let p4 := SNat.mul I.hi J.hi
  let loRaw := SNat.minS (SNat.minS p1 p2) (SNat.minS p3 p4)
  let hiRaw := SNat.maxS (SNat.maxS p1 p2) (SNat.maxS p3 p4)
  ⟨SNat.divFloor loRaw IV_S, SNat.divCeil hiRaw IV_S⟩

def IV.scaleSNat (c : SNat) (I : IV) : IV :=
  let p1 := SNat.mul c I.lo
  let p2 := SNat.mul c I.hi
  ⟨SNat.minS p1 p2, SNat.maxS p1 p2⟩

def IV.pow (I : IV) : Nat → IV
  | 0 => IV.const (SNat.p 1)
  | 1 => I
  | k + 1 => IV.mul I (IV.pow I k)

lemma IV.mem_const (c : SNat) : (IV.const c).mem c.toReal := by
  unfold IV.const IV.mem
  have hS : (IV_S : ℝ) ≠ 0 := by norm_num [IV_S]
  rw [SNat.mul_toReal]
  simp only [SNat.toReal]
  constructor <;> (rw [mul_div_cancel_right₀ _ hS])

lemma IV.mem_add {I J : IV} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (IV.add I J).mem (x + y) := by
  unfold IV.add IV.mem at *
  simp only [SNat.add_toReal, add_div]
  exact ⟨by linarith, by linarith⟩

lemma IV.mem_neg {I : IV} {x : ℝ} (hx : I.mem x) : (IV.neg I).mem (-x) := by
  unfold IV.neg IV.mem at *
  simp only [SNat.neg_toReal, neg_div]
  exact ⟨by linarith, by linarith⟩

lemma IV.mem_sub {I J : IV} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (IV.sub I J).mem (x - y) := by
  simpa [IV.sub, sub_eq_add_neg] using IV.mem_add hx (IV.mem_neg hy)

lemma IV.mem_scaleSNat (c : SNat) {I : IV} {x : ℝ} (hx : I.mem x) :
    (IV.scaleSNat c I).mem (c.toReal * x) := by
  unfold IV.scaleSNat IV.mem at *
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hmin1 := SNat.minS_le_left (SNat.mul c I.lo) (SNat.mul c I.hi)
  have hmin2 := SNat.minS_le_right (SNat.mul c I.lo) (SNat.mul c I.hi)
  have hmax1 := SNat.left_le_maxS (SNat.mul c I.lo) (SNat.mul c I.hi)
  have hmax2 := SNat.right_le_maxS (SNat.mul c I.lo) (SNat.mul c I.hi)
  simp only [SNat.mul_toReal] at hmin1 hmin2 hmax1 hmax2
  rcases le_total 0 c.toReal with hc | hc
  · constructor
    · rw [div_le_iff₀ hS]
      have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mp hx.1) hc
      linarith
    · rw [le_div_iff₀ hS]
      have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hS).mp hx.2) hc
      linarith
  · constructor
    · rw [div_le_iff₀ hS]
      have := mul_le_mul_of_nonpos_left ((le_div_iff₀ hS).mp hx.2) hc
      linarith
    · rw [le_div_iff₀ hS]
      have := mul_le_mul_of_nonpos_left ((div_le_iff₀ hS).mp hx.1) hc
      linarith

private lemma prod_in_corners {a b c d x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hx_between : ∀ z : ℝ, min (a * z) (b * z) ≤ x * z ∧ x * z ≤ max (a * z) (b * z) := by
    intro z
    rcases le_total 0 z with hz | hz
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hax hz),
             le_trans (mul_le_mul_of_nonneg_right hxb hz) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hxb hz),
             le_trans (mul_le_mul_of_nonpos_right hax hz) (le_max_left _ _)⟩
  have hy_between : ∀ w : ℝ, min (w * c) (w * d) ≤ w * y ∧ w * y ≤ max (w * c) (w * d) := by
    intro w
    rcases le_total 0 w with hw | hw
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy hw),
             le_trans (mul_le_mul_of_nonneg_left hyd hw) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd hw),
             le_trans (mul_le_mul_of_nonpos_left hcy hw) (le_max_left _ _)⟩
  have h1 := hx_between y
  have ha := hy_between a
  have hb := hy_between b
  constructor
  · exact le_trans (min_le_min ha.1 hb.1) h1.1
  · exact le_trans h1.2 (max_le_max ha.2 hb.2)

lemma IV.mem_mul {I J : IV} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (IV.mul I J).mem (x * y) := by
  unfold IV.mul IV.mem at *
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hS_nat : 0 < IV_S := by norm_num [IV_S]
  have hx1 : I.lo.toReal ≤ x * IV_S := (div_le_iff₀ hS).mp hx.1
  have hx2 : x * IV_S ≤ I.hi.toReal := (le_div_iff₀ hS).mp hx.2
  have hy1 : J.lo.toReal ≤ y * IV_S := (div_le_iff₀ hS).mp hy.1
  have hy2 : y * IV_S ≤ J.hi.toReal := (le_div_iff₀ hS).mp hy.2
  have hc := prod_in_corners hx1 hx2 hy1 hy2
  set p1 := SNat.mul I.lo J.lo
  set p2 := SNat.mul I.lo J.hi
  set p3 := SNat.mul I.hi J.lo
  set p4 := SNat.mul I.hi J.hi
  set loRaw := SNat.minS (SNat.minS p1 p2) (SNat.minS p3 p4)
  set hiRaw := SNat.maxS (SNat.maxS p1 p2) (SNat.maxS p3 p4)
  have hlo_le : loRaw.toReal ≤ (x * IV_S) * (y * IV_S) := by
    have hm1 : loRaw.toReal ≤ min (I.lo.toReal * J.lo.toReal) (I.lo.toReal * J.hi.toReal) := by
      refine le_min ?_ ?_
      · exact le_trans (SNat.minS_le_left _ _) (by simpa [p1, SNat.mul_toReal] using SNat.minS_le_left p1 p2)
      · exact le_trans (SNat.minS_le_left _ _) (by simpa [p2, SNat.mul_toReal] using SNat.minS_le_right p1 p2)
    have hm2 : loRaw.toReal ≤ min (I.hi.toReal * J.lo.toReal) (I.hi.toReal * J.hi.toReal) := by
      refine le_min ?_ ?_
      · exact le_trans (SNat.minS_le_right _ _) (by simpa [p3, SNat.mul_toReal] using SNat.minS_le_left p3 p4)
      · exact le_trans (SNat.minS_le_right _ _) (by simpa [p4, SNat.mul_toReal] using SNat.minS_le_right p3 p4)
    exact le_trans (le_min hm1 hm2) hc.1
  have hhi_ge : (x * IV_S) * (y * IV_S) ≤ hiRaw.toReal := by
    have hm1 : max (I.lo.toReal * J.lo.toReal) (I.lo.toReal * J.hi.toReal) ≤ hiRaw.toReal := by
      refine max_le ?_ ?_
      · exact le_trans (by simpa [p1, SNat.mul_toReal] using SNat.left_le_maxS p1 p2) (SNat.left_le_maxS _ _)
      · exact le_trans (by simpa [p2, SNat.mul_toReal] using SNat.right_le_maxS p1 p2) (SNat.left_le_maxS _ _)
    have hm2 : max (I.hi.toReal * J.lo.toReal) (I.hi.toReal * J.hi.toReal) ≤ hiRaw.toReal := by
      refine max_le ?_ ?_
      · exact le_trans (by simpa [p3, SNat.mul_toReal] using SNat.left_le_maxS p3 p4) (SNat.right_le_maxS _ _)
      · exact le_trans (by simpa [p4, SNat.mul_toReal] using SNat.right_le_maxS p3 p4) (SNat.right_le_maxS _ _)
    exact le_trans hc.2 (max_le hm1 hm2)
  have hfl := SNat.divFloor_le loRaw hS_nat
  have hcl := SNat.le_divCeil hiRaw hS_nat
  have hS2 : (0 : ℝ) < (IV_S : ℝ) * (IV_S : ℝ) := by positivity
  constructor
  · rw [div_le_iff₀ hS]
    have h1 : loRaw.toReal / (IV_S : ℝ) ≤ x * y * (IV_S : ℝ) := by
      rw [div_le_iff₀ hS]
      linarith
    linarith
  · rw [le_div_iff₀ hS]
    have h1 : x * y * (IV_S : ℝ) ≤ hiRaw.toReal / (IV_S : ℝ) := by
      rw [le_div_iff₀ hS]
      linarith
    linarith

lemma IV.mem_pow (I : IV) {x : ℝ} (hx : I.mem x) (k : Nat) : (IV.pow I k).mem (x ^ k) := by
  induction k with
  | zero => simpa [IV.pow, SNat.toReal] using IV.mem_const (SNat.p 1)
  | succ n ih =>
    cases n with
    | zero => simpa [IV.pow] using hx
    | succ m =>
      have hmul := IV.mem_mul hx ih
      simpa [IV.pow, pow_succ'] using hmul

/-- Interval evaluation of a `Mono` and `Poly`. -/
def evalMonoIV (m : Mono) (Iu Iv Iw1 Iw2 : IV) : IV :=
  IV.mul (IV.mul (IV.mul (IV.pow Iu m.1) (IV.pow Iv m.2.1)) (IV.pow Iw1 m.2.2.1)) (IV.pow Iw2 m.2.2.2)

def evalPolyIV : Poly → IV → IV → IV → IV → IV
  | [], _, _, _, _ => ⟨SNat.p 0, SNat.p 0⟩
  | (m, c) :: rest, Iu, Iv, Iw1, Iw2 =>
      IV.add (IV.scaleSNat c (evalMonoIV m Iu Iv Iw1 Iw2)) (evalPolyIV rest Iu Iv Iw1 Iw2)

lemma mem_evalMonoIV (m : Mono) {Iu Iv Iw1 Iw2 : IV} {u v w1 w2 : ℝ}
    (hu : Iu.mem u) (hv : Iv.mem v) (hw1 : Iw1.mem w1) (hw2 : Iw2.mem w2) :
    (evalMonoIV m Iu Iv Iw1 Iw2).mem (evalMono m u v w1 w2) :=
  IV.mem_mul (IV.mem_mul (IV.mem_mul (IV.mem_pow Iu hu m.1) (IV.mem_pow Iv hv m.2.1))
    (IV.mem_pow Iw1 hw1 m.2.2.1)) (IV.mem_pow Iw2 hw2 m.2.2.2)

lemma mem_evalPolyIV (p : Poly) {Iu Iv Iw1 Iw2 : IV} {u v w1 w2 : ℝ}
    (hu : Iu.mem u) (hv : Iv.mem v) (hw1 : Iw1.mem w1) (hw2 : Iw2.mem w2) :
    (evalPolyIV p Iu Iv Iw1 Iw2).mem (evalPoly p u v w1 w2) := by
  induction p with
  | nil => simp [evalPolyIV, evalPoly, IV.mem, SNat.toReal]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    exact IV.mem_add (IV.mem_scaleSNat c (mem_evalMonoIV m hu hv hw1 hw2)) ih

/-! ### Rigorous Transcendental Enclosures for `Real.sin`, `Real.cos`, `Real.exp` -/

/-- Exact rational upper/lower bounds on `Real.sin y` and `Real.cos y` for `|y| ≤ 1/2`
using Mathlib's `Real.sin_bound` and `Real.cos_bound`. -/
lemma sin_cos_small_bounds {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.sin y - (y - y ^ 3 / 6)| ≤ 1 / 3200 ∧
    |Real.cos y - (1 - y ^ 2 / 2)| ≤ 5 / 1536 := by
  have hy1 : |y| ≤ 1 := by linarith
  have hsin := Real.sin_bound hy1
  have hcos := Real.cos_bound hy1
  have hy5 : |y| ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg y) hy 5
  have hy4 : |y| ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg y) hy 4
  constructor <;> linarith

/-- Exact rational upper/lower bounds on `Real.exp y` for `|y| ≤ 1/2` via `Real.exp_bound` (`n = 5`). -/
lemma exp_small_bound {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24)| ≤ 1 / 3200 := by
  have hy1 : |y| ≤ 1 := by linarith
  have hexp := Real.exp_bound hy1 (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, y ^ m / (m.factorial : ℝ)) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hexp
  have hy5 : |y| ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg y) hy 5
  have hcoef : ((Nat.succ 5 : Nat) : ℝ) / (((Nat.factorial 5 : Nat) : ℝ) * ((5 : Nat) : ℝ)) = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hcoef] at hexp
  linarith

/-- Double-angle interval step: given enclosures of `sin y` and `cos y`, produces exact enclosures
of `sin (2y) = 2 sin y cos y` and `cos (2y) = 2 cos² y - 1`. -/
def ivDoubleSinCos (Is Ic : IV) : IV × IV :=
  (IV.scaleSNat (SNat.p 2) (IV.mul Is Ic),
   IV.sub (IV.scaleSNat (SNat.p 2) (IV.mul Ic Ic)) (IV.const (SNat.p 1)))

lemma mem_ivDoubleSinCos {Is Ic : IV} {y : ℝ} (hs : Is.mem (Real.sin y)) (hc : Ic.mem (Real.cos y)) :
    (ivDoubleSinCos Is Ic).1.mem (Real.sin (2 * y)) ∧
    (ivDoubleSinCos Is Ic).2.mem (Real.cos (2 * y)) := by
  unfold ivDoubleSinCos
  constructor
  · rw [Real.sin_two_mul]
    simpa [SNat.toReal, mul_assoc] using IV.mem_scaleSNat (SNat.p 2) (IV.mem_mul hs hc)
  · rw [Real.cos_two_mul]
    simpa [SNat.toReal, sq] using
      IV.mem_sub (IV.mem_scaleSNat (SNat.p 2) (IV.mem_mul hc hc)) (IV.mem_const (SNat.p 1))

/-- Enclosure of `sin y` and `cos y` on any interval `Iy ⊆ [-1/2, 1/2]` using `sin_cos_small_bounds`. -/
def ivSmallSinCos (Iy : IV) : IV × IV :=
  let y2 := IV.mul Iy Iy
  let y3 := IV.mul y2 Iy
  -- y - y^3 / 6 ± 313/10^6 (since 1/3200 = 312.5/10^6 < 313/10^6)
  let s_base := IV.sub Iy ⟨SNat.divFloor y3.lo 6, SNat.divCeil y3.hi 6⟩
  let s_iv : IV := ⟨SNat.add s_base.lo (SNat.m 313), SNat.add s_base.hi (SNat.p 313)⟩
  -- 1 - y^2 / 2 ± 3256/10^6 (since 5/1536 = 3255.2/10^6 < 3256/10^6)
  let c_base := IV.sub (IV.const (SNat.p 1)) ⟨SNat.divFloor y2.lo 2, SNat.divCeil y2.hi 2⟩
  let c_iv : IV := ⟨SNat.add c_base.lo (SNat.m 3256), SNat.add c_base.hi (SNat.p 3256)⟩
  (s_iv, c_iv)

lemma mem_ivSmallSinCos {Iy : IV} {y : ℝ} (hy : Iy.mem y) (hb : |y| ≤ 1 / 2) :
    (ivSmallSinCos Iy).1.mem (Real.sin y) ∧ (ivSmallSinCos Iy).2.mem (Real.cos y) := by
  rcases sin_cos_small_bounds hb with ⟨hsin, hcos⟩
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hy2 : (IV.mul Iy Iy).mem (y ^ 2) := by simpa [sq] using IV.mem_mul hy hy
  have hy3 : (IV.mul (IV.mul Iy Iy) Iy).mem (y ^ 3) := by
    have := IV.mem_mul hy2 hy; simpa [pow_succ] using this
  have hdiv6 : (⟨SNat.divFloor (IV.mul (IV.mul Iy Iy) Iy).lo 6,
      SNat.divCeil (IV.mul (IV.mul Iy Iy) Iy).hi 6⟩ : IV).mem (y ^ 3 / 6) := by
    unfold IV.mem at hy3 ⊢
    have hfl := SNat.divFloor_le (IV.mul (IV.mul Iy Iy) Iy).lo (by norm_num : 0 < 6)
    have hcl := SNat.le_divCeil (IV.mul (IV.mul Iy Iy) Iy).hi (by norm_num : 0 < 6)
    constructor
    · calc (SNat.divFloor _ 6).toReal / IV_S ≤ ((IV.mul (IV.mul Iy Iy) Iy).lo.toReal / 6) / IV_S :=
            div_le_div_of_nonneg_right hfl (le_of_lt hS)
        _ = ((IV.mul (IV.mul Iy Iy) Iy).lo.toReal / IV_S) / 6 := by ring
        _ ≤ y ^ 3 / 6 := div_le_div_of_nonneg_right hy3.1 (by norm_num)
    · calc y ^ 3 / 6 ≤ ((IV.mul (IV.mul Iy Iy) Iy).hi.toReal / IV_S) / 6 :=
            div_le_div_of_nonneg_right hy3.2 (by norm_num)
        _ = ((IV.mul (IV.mul Iy Iy) Iy).hi.toReal / 6) / IV_S := by ring
        _ ≤ (SNat.divCeil _ 6).toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
  have hdiv2 : (⟨SNat.divFloor (IV.mul Iy Iy).lo 2,
      SNat.divCeil (IV.mul Iy Iy).hi 2⟩ : IV).mem (y ^ 2 / 2) := by
    unfold IV.mem at hy2 ⊢
    have hfl := SNat.divFloor_le (IV.mul Iy Iy).lo (by norm_num : 0 < 2)
    have hcl := SNat.le_divCeil (IV.mul Iy Iy).hi (by norm_num : 0 < 2)
    constructor
    · calc (SNat.divFloor _ 2).toReal / IV_S ≤ ((IV.mul Iy Iy).lo.toReal / 2) / IV_S :=
            div_le_div_of_nonneg_right hfl (le_of_lt hS)
        _ = ((IV.mul Iy Iy).lo.toReal / IV_S) / 2 := by ring
        _ ≤ y ^ 2 / 2 := div_le_div_of_nonneg_right hy2.1 (by norm_num)
    · calc y ^ 2 / 2 ≤ ((IV.mul Iy Iy).hi.toReal / IV_S) / 2 :=
            div_le_div_of_nonneg_right hy2.2 (by norm_num)
        _ = ((IV.mul Iy Iy).hi.toReal / 2) / IV_S := by ring
        _ ≤ (SNat.divCeil _ 2).toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
  have hs_base := IV.mem_sub hy hdiv6
  have hc_base := IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hdiv2
  rw [abs_le] at hsin hcos
  unfold IV.mem at hs_base hc_base; unfold ivSmallSinCos IV.mem
  dsimp only
  rw [SNat.add_toReal, SNat.add_toReal, SNat.add_toReal, SNat.add_toReal]
  have hm313 : (SNat.m 313).toReal = -313 := by norm_num [SNat.toReal]
  have hp313 : (SNat.p 313).toReal = 313 := by norm_num [SNat.toReal]
  have hm3256 : (SNat.m 3256).toReal = -3256 := by norm_num [SNat.toReal]
  have hp3256 : (SNat.p 3256).toReal = 3256 := by norm_num [SNat.toReal]
  rw [hm313, hp313, hm3256, hp3256]
  simp only [add_div, neg_div]
  have h313 : (1 / 3200 : ℝ) ≤ (313 : ℝ) / (IV_S : ℝ) := by norm_num [IV_S]
  have h3256 : (5 / 1536 : ℝ) ≤ (3256 : ℝ) / (IV_S : ℝ) := by norm_num [IV_S]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Enclosure of `sin θ` and `cos θ` on ANY `Iθ ⊆ [-4, 4]` via dividing by 8 (`|θ/8| ≤ 1/2`)
and applying 3 exact double-angle steps! -/
def ivSinCos (Iθ : IV) : IV × IV :=
  let Iy : IV := ⟨SNat.divFloor Iθ.lo 8, SNat.divCeil Iθ.hi 8⟩
  let sc1 := ivSmallSinCos Iy
  let sc2 := ivDoubleSinCos sc1.1 sc1.2
  let sc4 := ivDoubleSinCos sc2.1 sc2.2
  ivDoubleSinCos sc4.1 sc4.2

lemma mem_ivSinCos {Iθ : IV} {θ : ℝ} (hθ : Iθ.mem θ) (hb : |θ| ≤ 4) :
    (ivSinCos Iθ).1.mem (Real.sin θ) ∧ (ivSinCos Iθ).2.mem (Real.cos θ) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hy_mem : (⟨SNat.divFloor Iθ.lo 8, SNat.divCeil Iθ.hi 8⟩ : IV).mem (θ / 8) := by
    unfold IV.mem at hθ ⊢
    have hfl := SNat.divFloor_le Iθ.lo (by norm_num : 0 < 8)
    have hcl := SNat.le_divCeil Iθ.hi (by norm_num : 0 < 8)
    constructor
    · calc (SNat.divFloor Iθ.lo 8).toReal / IV_S ≤ (Iθ.lo.toReal / 8) / IV_S :=
            div_le_div_of_nonneg_right hfl (le_of_lt hS)
        _ = (Iθ.lo.toReal / IV_S) / 8 := by ring
        _ ≤ θ / 8 := div_le_div_of_nonneg_right hθ.1 (by norm_num)
    · calc θ / 8 ≤ (Iθ.hi.toReal / IV_S) / 8 := div_le_div_of_nonneg_right hθ.2 (by norm_num)
        _ = (Iθ.hi.toReal / 8) / IV_S := by ring
        _ ≤ (SNat.divCeil Iθ.hi 8).toReal / IV_S := div_le_div_of_nonneg_right hcl (le_of_lt hS)
  have hyb : |θ / 8| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have h1 := mem_ivSmallSinCos hy_mem hyb
  have h2 := mem_ivDoubleSinCos h1.1 h1.2
  have h4 := mem_ivDoubleSinCos h2.1 h2.2
  have h8 := mem_ivDoubleSinCos h4.1 h4.2
  have heq : 2 * (2 * (2 * (θ / 8))) = θ := by ring
  simpa [ivSinCos, heq] using h8

/-- Enclosure of `Real.exp x` on ANY `Ix ⊆ [-8, 8]` via dividing by 16 (`|x/16| ≤ 1/2`),
evaluating `exp_small_bound`, and squaring 4 times! -/
def ivExp (Ix : IV) : IV :=
  let Iy : IV := ⟨SNat.divFloor Ix.lo 16, SNat.divCeil Ix.hi 16⟩
  let y2 := IV.mul Iy Iy
  let y3 := IV.mul y2 Iy
  let y4 := IV.mul y2 y2
  let t2 : IV := ⟨SNat.divFloor y2.lo 2, SNat.divCeil y2.hi 2⟩
  let t3 : IV := ⟨SNat.divFloor y3.lo 6, SNat.divCeil y3.hi 6⟩
  let t4 : IV := ⟨SNat.divFloor y4.lo 24, SNat.divCeil y4.hi 24⟩
  let base := IV.add (IV.add (IV.add (IV.add (IV.const (SNat.p 1)) Iy) t2) t3) t4
  let e1 : IV := ⟨SNat.add base.lo (SNat.m 313), SNat.add base.hi (SNat.p 313)⟩
  let e2 := IV.mul e1 e1
  let e4 := IV.mul e2 e2
  let e8 := IV.mul e4 e4
  IV.mul e8 e8

private lemma mem_div_nat {I : IV} {x : ℝ} (hx : I.mem x) {d : Nat} (hd : 0 < d) :
    (⟨SNat.divFloor I.lo d, SNat.divCeil I.hi d⟩ : IV).mem (x / (d : ℝ)) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold IV.mem at hx ⊢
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

lemma mem_ivExp {Ix : IV} {x : ℝ} (hx : Ix.mem x) (hb : |x| ≤ 8) :
    (ivExp Ix).mem (Real.exp x) := by
  set Iy : IV := ⟨SNat.divFloor Ix.lo 16, SNat.divCeil Ix.hi 16⟩
  have hy_mem : Iy.mem (x / 16) := by
    simpa [Iy] using mem_div_nat hx (by norm_num : 0 < 16)
  have hyb : |x / 16| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  set y := x / 16
  have hy2 : (IV.mul Iy Iy).mem (y ^ 2) := by simpa [sq] using IV.mem_mul hy_mem hy_mem
  have hy3 : (IV.mul (IV.mul Iy Iy) Iy).mem (y ^ 3) := by
    have := IV.mem_mul hy2 hy_mem; simpa [pow_succ] using this
  have hy4 : (IV.mul (IV.mul Iy Iy) (IV.mul Iy Iy)).mem (y ^ 4) := by
    have := IV.mem_mul hy2 hy2; convert this using 1; ring
  have ht2 := mem_div_nat hy2 (by norm_num : 0 < 2)
  have ht3 := mem_div_nat hy3 (by norm_num : 0 < 6)
  have ht4 := mem_div_nat hy4 (by norm_num : 0 < 24)
  simp only [Nat.cast_ofNat] at ht2 ht3 ht4
  set base := IV.add (IV.add (IV.add (IV.add (IV.const (SNat.p 1)) Iy)
    ⟨SNat.divFloor (IV.mul Iy Iy).lo 2, SNat.divCeil (IV.mul Iy Iy).hi 2⟩)
    ⟨SNat.divFloor (IV.mul (IV.mul Iy Iy) Iy).lo 6, SNat.divCeil (IV.mul (IV.mul Iy Iy) Iy).hi 6⟩)
    ⟨SNat.divFloor (IV.mul (IV.mul Iy Iy) (IV.mul Iy Iy)).lo 24, SNat.divCeil (IV.mul (IV.mul Iy Iy) (IV.mul Iy Iy)).hi 24⟩
  have hbase : base.mem (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) :=
    IV.mem_add (IV.mem_add (IV.mem_add (IV.mem_add
      (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hy_mem) ht2) ht3) ht4
  have hexp := exp_small_bound hyb
  rw [abs_le] at hexp
  have he1 : (⟨SNat.add base.lo (SNat.m 313), SNat.add base.hi (SNat.p 313)⟩ : IV).mem (Real.exp y) := by
    unfold IV.mem at hbase ⊢
    dsimp only
    rw [SNat.add_toReal, SNat.add_toReal]
    have hm313 : (SNat.m 313).toReal = -313 := by norm_num [SNat.toReal]
    have hp313 : (SNat.p 313).toReal = 313 := by norm_num [SNat.toReal]
    rw [hm313, hp313]
    simp only [add_div, neg_div]
    have h313 : (1 / 3200 : ℝ) ≤ (313 : ℝ) / (IV_S : ℝ) := by norm_num [IV_S]
    exact ⟨by linarith, by linarith⟩
  have he2 := IV.mem_mul he1 he1
  have he4 := IV.mem_mul he2 he2
  have he8 := IV.mem_mul he4 he4
  have he16 := IV.mem_mul he8 he8
  have hexp_eq : Real.exp x = (((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
      ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y))) *
      (((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
      ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y))) := by
    simp only [← Real.exp_add, y]
    congr 1; ring
  rw [hexp_eq]
  exact he16


/-! ### Tight Transcendental Enclosures & Centered-Form Polynomial Upper Bounds -/

/-- Pure `Nat` upper bound on `|x|` for `x ∈ I` (scaled by `IV_S`). -/
@[inline] def IV.maxAbsNat (I : IV) : Nat := Nat.max I.lo.absNat I.hi.absNat

lemma IV.abs_le_maxAbsNat {I : IV} {x : ℝ} (hx : I.mem x) :
    |x| ≤ (I.maxAbsNat : ℝ) / (IV_S : ℝ) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hlo : -((I.maxAbsNat : ℝ)) ≤ I.lo.toReal := by
    have h1 : |I.lo.toReal| ≤ (I.lo.absNat : ℝ) := SNat.abs_toReal_le I.lo
    have h2 : (I.lo.absNat : ℝ) ≤ (I.maxAbsNat : ℝ) := Nat.cast_le.mpr (Nat.le_max_left _ _)
    rw [abs_le] at h1; linarith
  have hhi : I.hi.toReal ≤ (I.maxAbsNat : ℝ) := by
    have h1 : |I.hi.toReal| ≤ (I.hi.absNat : ℝ) := SNat.abs_toReal_le I.hi
    have h2 : (I.hi.absNat : ℝ) ≤ (I.maxAbsNat : ℝ) := Nat.cast_le.mpr (Nat.le_max_right _ _)
    rw [abs_le] at h1; linarith
  rw [abs_le]
  constructor
  · have := div_le_div_of_nonneg_right hlo (le_of_lt hS)
    rw [neg_div] at this; linarith [hx.1]
  · have := div_le_div_of_nonneg_right hhi (le_of_lt hS)
    linarith [hx.2]

/-- Tight `sin θ` and `cos θ` enclosure on `|θ| ≤ 4` using `|θ/16| ≤ 1/4`, `|θ/32| ≤ 1/8`,
`Real.sin_bound`, `cos(θ/16) = 1 - 2 sin(θ/32)²`, and 4 exact double-angle steps! -/
def ivSinCosTight (Iθ : IV) : IV × IV :=
  let Iz16 : IV := ⟨SNat.divFloor Iθ.lo 16, SNat.divCeil Iθ.hi 16⟩
  let z16_3 := IV.mul (IV.mul Iz16 Iz16) Iz16
  let s16_b := IV.sub Iz16 ⟨SNat.divFloor z16_3.lo 6, SNat.divCeil z16_3.hi 6⟩
  let s16 : IV := ⟨SNat.add s16_b.lo (SNat.m 10), SNat.add s16_b.hi (SNat.p 10)⟩
  let Iz32 : IV := ⟨SNat.divFloor Iθ.lo 32, SNat.divCeil Iθ.hi 32⟩
  let z32_3 := IV.mul (IV.mul Iz32 Iz32) Iz32
  let s32_b := IV.sub Iz32 ⟨SNat.divFloor z32_3.lo 6, SNat.divCeil z32_3.hi 6⟩
  let s32 : IV := ⟨SNat.add s32_b.lo (SNat.m 1), SNat.add s32_b.hi (SNat.p 1)⟩
  let c16 := IV.sub (IV.const (SNat.p 1)) (IV.scaleSNat (SNat.p 2) (IV.mul s32 s32))
  let sc8 := ivDoubleSinCos s16 c16
  let sc4 := ivDoubleSinCos sc8.1 sc8.2
  let sc2 := ivDoubleSinCos sc4.1 sc4.2
  ivDoubleSinCos sc2.1 sc2.2

private lemma sin_tight_bound {z : ℝ} {B : ℝ} (_hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hz : |z| ≤ B) :
    |Real.sin z - (z - z ^ 3 / 6)| ≤ B ^ 5 / 100 := by
  have hz1 : |z| ≤ 1 := le_trans hz hB1
  have h1 := Real.sin_bound hz1
  have hpow : |z| ^ 5 ≤ B ^ 5 := pow_le_pow_left₀ (abs_nonneg z) hz 5
  linarith

lemma mem_ivSinCosTight {Iθ : IV} {θ : ℝ} (hθ : Iθ.mem θ) (hb : |θ| ≤ 4) :
    (ivSinCosTight Iθ).1.mem (Real.sin θ) ∧ (ivSinCosTight Iθ).2.mem (Real.cos θ) := by
  set Iz16 : IV := ⟨SNat.divFloor Iθ.lo 16, SNat.divCeil Iθ.hi 16⟩
  have h16 : Iz16.mem (θ / 16) := by simpa [Iz16] using mem_div_nat hθ (by norm_num : 0 < 16)
  have h16b : |θ / 16| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have hs16_err := sin_tight_bound (by norm_num) (by norm_num) h16b
  rw [abs_le] at hs16_err
  have hz16_3 : (IV.mul (IV.mul Iz16 Iz16) Iz16).mem ((θ / 16) ^ 3) := by
    have h2 : (IV.mul Iz16 Iz16).mem ((θ / 16) ^ 2) := by simpa [sq] using IV.mem_mul h16 h16
    have := IV.mem_mul h2 h16; simpa [pow_succ] using this
  have hd16 := mem_div_nat hz16_3 (by norm_num : 0 < 6)
  simp only [Nat.cast_ofNat] at hd16
  set s16_b := IV.sub Iz16 ⟨SNat.divFloor (IV.mul (IV.mul Iz16 Iz16) Iz16).lo 6,
    SNat.divCeil (IV.mul (IV.mul Iz16 Iz16) Iz16).hi 6⟩
  have hs16_b : s16_b.mem (θ / 16 - (θ / 16) ^ 3 / 6) := IV.mem_sub h16 hd16
  have hs16 : (⟨SNat.add s16_b.lo (SNat.m 10), SNat.add s16_b.hi (SNat.p 10)⟩ : IV).mem (Real.sin (θ / 16)) := by
    unfold IV.mem at hs16_b ⊢; dsimp only
    rw [SNat.add_toReal, SNat.add_toReal]
    have hm : (SNat.m 10).toReal = -10 := by norm_num [SNat.toReal]
    have hp : (SNat.p 10).toReal = 10 := by norm_num [SNat.toReal]
    rw [hm, hp]; simp only [add_div, neg_div]
    have h10 : (1 / 4 : ℝ) ^ 5 / 100 ≤ (10 : ℝ) / (IV_S : ℝ) := by norm_num [IV_S]
    exact ⟨by linarith, by linarith⟩
  set Iz32 : IV := ⟨SNat.divFloor Iθ.lo 32, SNat.divCeil Iθ.hi 32⟩
  have h32 : Iz32.mem (θ / 32) := by simpa [Iz32] using mem_div_nat hθ (by norm_num : 0 < 32)
  have h32b : |θ / 32| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith
  have hs32_err := sin_tight_bound (by norm_num) (by norm_num) h32b
  rw [abs_le] at hs32_err
  have hz32_3 : (IV.mul (IV.mul Iz32 Iz32) Iz32).mem ((θ / 32) ^ 3) := by
    have h2 : (IV.mul Iz32 Iz32).mem ((θ / 32) ^ 2) := by simpa [sq] using IV.mem_mul h32 h32
    have := IV.mem_mul h2 h32; simpa [pow_succ] using this
  have hd32 := mem_div_nat hz32_3 (by norm_num : 0 < 6)
  simp only [Nat.cast_ofNat] at hd32
  set s32_b := IV.sub Iz32 ⟨SNat.divFloor (IV.mul (IV.mul Iz32 Iz32) Iz32).lo 6,
    SNat.divCeil (IV.mul (IV.mul Iz32 Iz32) Iz32).hi 6⟩
  have hs32_b : s32_b.mem (θ / 32 - (θ / 32) ^ 3 / 6) := IV.mem_sub h32 hd32
  set s32 : IV := ⟨SNat.add s32_b.lo (SNat.m 1), SNat.add s32_b.hi (SNat.p 1)⟩
  have hs32 : s32.mem (Real.sin (θ / 32)) := by
    unfold s32 IV.mem at hs32_b ⊢; dsimp only
    rw [SNat.add_toReal, SNat.add_toReal]
    have hm : (SNat.m 1).toReal = -1 := by norm_num [SNat.toReal]
    have hp : (SNat.p 1).toReal = 1 := by norm_num [SNat.toReal]
    rw [hm, hp]; simp only [add_div, neg_div]
    have h1 : (1 / 8 : ℝ) ^ 5 / 100 ≤ (1 : ℝ) / (IV_S : ℝ) := by norm_num [IV_S]
    exact ⟨by linarith, by linarith⟩
  have hc16 : (IV.sub (IV.const (SNat.p 1)) (IV.scaleSNat (SNat.p 2) (IV.mul s32 s32))).mem (Real.cos (θ / 16)) := by
    have hcos_eq : Real.cos (θ / 16) = 1 - 2 * (Real.sin (θ / 32) * Real.sin (θ / 32)) := by
      have h := Real.cos_two_mul (θ / 32)
      have h2 : 2 * (θ / 32) = θ / 16 := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 32)
      nlinarith
    rw [hcos_eq]
    exact IV.mem_sub (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1))
      (by simpa [SNat.toReal] using IV.mem_scaleSNat (SNat.p 2) (IV.mem_mul hs32 hs32))
  have h8 := mem_ivDoubleSinCos hs16 hc16
  have h4 := mem_ivDoubleSinCos h8.1 h8.2
  have h2 := mem_ivDoubleSinCos h4.1 h4.2
  have h1 := mem_ivDoubleSinCos h2.1 h2.2
  have heq : 2 * (2 * (2 * (2 * (θ / 16)))) = θ := by ring
  simpa [ivSinCosTight, heq] using h1

/-- Tight `Real.exp x` enclosure on `|x| ≤ 8` via dividing by 32 (`|x/32| ≤ 1/4`, error ≤ `10/10^6`)
and squaring 5 times! -/
def ivExpTight (Ix : IV) : IV :=
  let Iy : IV := ⟨SNat.divFloor Ix.lo 32, SNat.divCeil Ix.hi 32⟩
  let y2 := IV.mul Iy Iy
  let y3 := IV.mul y2 Iy
  let y4 := IV.mul y2 y2
  let t2 : IV := ⟨SNat.divFloor y2.lo 2, SNat.divCeil y2.hi 2⟩
  let t3 : IV := ⟨SNat.divFloor y3.lo 6, SNat.divCeil y3.hi 6⟩
  let t4 : IV := ⟨SNat.divFloor y4.lo 24, SNat.divCeil y4.hi 24⟩
  let base := IV.add (IV.add (IV.add (IV.add (IV.const (SNat.p 1)) Iy) t2) t3) t4
  let e1 : IV := ⟨SNat.add base.lo (SNat.m 10), SNat.add base.hi (SNat.p 10)⟩
  let e2 := IV.mul e1 e1
  let e4 := IV.mul e2 e2
  let e8 := IV.mul e4 e4
  let e16 := IV.mul e8 e8
  IV.mul e16 e16

lemma mem_ivExpTight {Ix : IV} {x : ℝ} (hx : Ix.mem x) (hb : |x| ≤ 8) :
    (ivExpTight Ix).mem (Real.exp x) := by
  set Iy : IV := ⟨SNat.divFloor Ix.lo 32, SNat.divCeil Ix.hi 32⟩
  have hy_mem : Iy.mem (x / 32) := by simpa [Iy] using mem_div_nat hx (by norm_num : 0 < 32)
  have hyb : |x / 32| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith
  set y := x / 32
  have hy2 : (IV.mul Iy Iy).mem (y ^ 2) := by simpa [sq] using IV.mem_mul hy_mem hy_mem
  have hy3 : (IV.mul (IV.mul Iy Iy) Iy).mem (y ^ 3) := by
    have := IV.mem_mul hy2 hy_mem; simpa [pow_succ] using this
  have hy4 : (IV.mul (IV.mul Iy Iy) (IV.mul Iy Iy)).mem (y ^ 4) := by
    have := IV.mem_mul hy2 hy2; convert this using 1; ring
  have ht2 := mem_div_nat hy2 (by norm_num : 0 < 2)
  have ht3 := mem_div_nat hy3 (by norm_num : 0 < 6)
  have ht4 := mem_div_nat hy4 (by norm_num : 0 < 24)
  simp only [Nat.cast_ofNat] at ht2 ht3 ht4
  set base := IV.add (IV.add (IV.add (IV.add (IV.const (SNat.p 1)) Iy)
    ⟨SNat.divFloor (IV.mul Iy Iy).lo 2, SNat.divCeil (IV.mul Iy Iy).hi 2⟩)
    ⟨SNat.divFloor (IV.mul (IV.mul Iy Iy) Iy).lo 6, SNat.divCeil (IV.mul (IV.mul Iy Iy) Iy).hi 6⟩)
    ⟨SNat.divFloor (IV.mul (IV.mul Iy Iy) (IV.mul Iy Iy)).lo 24, SNat.divCeil (IV.mul (IV.mul Iy Iy) (IV.mul Iy Iy)).hi 24⟩
  have hbase : base.mem (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) :=
    IV.mem_add (IV.mem_add (IV.mem_add (IV.mem_add
      (by simpa [SNat.toReal] using IV.mem_const (SNat.p 1)) hy_mem) ht2) ht3) ht4
  have hexp_raw := Real.exp_bound (by linarith : |y| ≤ 1) (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, y ^ m / (m.factorial : ℝ)) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hexp_raw
  have hy5 : |y| ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg y) hyb 5
  have hcoef : ((Nat.succ 5 : Nat) : ℝ) / (((Nat.factorial 5 : Nat) : ℝ) * ((5 : Nat) : ℝ)) = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hcoef] at hexp_raw
  rw [abs_le] at hexp_raw
  have he1 : (⟨SNat.add base.lo (SNat.m 10), SNat.add base.hi (SNat.p 10)⟩ : IV).mem (Real.exp y) := by
    unfold IV.mem at hbase ⊢; dsimp only
    rw [SNat.add_toReal, SNat.add_toReal]
    have hm : (SNat.m 10).toReal = -10 := by norm_num [SNat.toReal]
    have hp : (SNat.p 10).toReal = 10 := by norm_num [SNat.toReal]
    rw [hm, hp]; simp only [add_div, neg_div]
    have h10 : (1 / 4 : ℝ) ^ 5 / 100 ≤ (10 : ℝ) / (IV_S : ℝ) := by norm_num [IV_S]
    exact ⟨by linarith, by linarith⟩
  have he2 := IV.mem_mul he1 he1
  have he4 := IV.mem_mul he2 he2
  have he8 := IV.mem_mul he4 he4
  have he16 := IV.mem_mul he8 he8
  have he32 := IV.mem_mul he16 he16
  have hexp_eq : Real.exp x =
      ((((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
        ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y))) *
       (((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
        ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)))) *
      ((((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
        ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y))) *
       (((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
        ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)))) := by
    simp only [← Real.exp_add, y]; congr 1; ring
  rw [hexp_eq]; exact he32

/-- Centered-form upper bound on `evalPoly p u v w1 w2` over a box `(Iu, Iv, Iw1, Iw2)`,
eliminating interval dependency wrapping via the Mean Value Theorem! -/
@[inline] def ivMid (I : IV) : SNat := SNat.divFloor (SNat.add I.lo I.hi) 2

@[inline] def ivRad (I : IV) (m : SNat) : Nat :=
  Nat.max (SNat.add m I.lo.neg).absNat (SNat.add I.hi m.neg).absNat

def evalPolyCenteredHi (p dU dV dW1 dW2 : Poly) (Iu Iv Iw1 Iw2 : IV) : SNat :=
  let mu := ivMid Iu; let mv := ivMid Iv; let mw1 := ivMid Iw1; let mw2 := ivMid Iw2
  let ru := ivRad Iu mu; let rv := ivRad Iv mv; let rw1 := ivRad Iw1 mw1; let rw2 := ivRad Iw2 mw2
  let pmid := evalPolyIV p ⟨mu, mu⟩ ⟨mv, mv⟩ ⟨mw1, mw1⟩ ⟨mw2, mw2⟩
  let gU := evalPolyIV dU Iu Iv Iw1 Iw2
  let gV := evalPolyIV dV Iu Iv Iw1 Iw2
  let gW1 := evalPolyIV dW1 Iu Iv Iw1 Iw2
  let gW2 := evalPolyIV dW2 Iu Iv Iw1 Iw2
  let eU := SNat.divCeil (SNat.p (Nat.mul gU.maxAbsNat ru)) IV_S
  let eV := SNat.divCeil (SNat.p (Nat.mul gV.maxAbsNat rv)) IV_S
  let eW1 := SNat.divCeil (SNat.p (Nat.mul gW1.maxAbsNat rw1)) IV_S
  let eW2 := SNat.divCeil (SNat.p (Nat.mul gW2.maxAbsNat rw2)) IV_S
  SNat.add pmid.hi (SNat.add (SNat.add eU eV) (SNat.add eW1 eW2))

private lemma ivMid_mem_and_rad {I : IV} {x : ℝ} (hx : I.mem x) :
    let m := ivMid I
    I.mem (m.toReal / (IV_S : ℝ)) ∧
    |x - m.toReal / (IV_S : ℝ)| ≤ (ivRad I m : ℝ) / (IV_S : ℝ) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hlo_hi : I.lo.toReal ≤ I.hi.toReal := by
    have := le_trans hx.1 hx.2
    exact (div_le_div_iff_of_pos_right hS).mp this
  set m := ivMid I
  have hm_le : m.toReal ≤ (I.lo.toReal + I.hi.toReal) / 2 := by
    have := SNat.divFloor_le (SNat.add I.lo I.hi) (by norm_num : 0 < 2)
    simpa [m, ivMid, SNat.add_toReal] using this
  -- Also I.lo.toReal ≤ m.toReal! Wait: for integers a ≤ b, floor((a + b)/2) ≥ a!
  have hlo_le_m : I.lo.toReal ≤ m.toReal := by
    -- Notice: for any integer z, 2 * divFloor z 2 ≥ z - 1; since I.lo, I.hi are integers and I.lo ≤ I.hi,
    -- I.lo + I.hi ≥ 2 * I.lo, so floor((I.lo + I.hi)/2) ≥ I.lo!
    -- Even simpler: prove directly from `SNat.toInt`!
    have hfl_int : ∀ (z : SNat), z.toReal - 1 ≤ 2 * (SNat.divFloor z 2).toReal := by
      intro z
      cases z with
      | p n =>
        simp only [SNat.divFloor, SNat.toReal]
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have hcast : (n : ℝ) ≤ (2 * (n / 2) + 1 : Nat) := Nat.cast_le.mpr this
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
        linarith
      | m n =>
        unfold SNat.divFloor
        by_cases hmod : n % 2 = 0
        · have hb : Nat.beq (Nat.mod n 2) 0 = true := Nat.beq_eq.mpr hmod
          simp only [hb, ↓reduceIte, SNat.toReal]
          have : 2 * (n / 2) = n := by omega
          have hcast : (2 * (n / 2) : Nat) = (n : ℝ) := by exact_mod_cast this
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
        · have hb : Nat.beq (Nat.mod n 2) 0 = false := by
            cases h' : Nat.beq (Nat.mod n 2) 0
            · rfl
            · exact absurd (Nat.beq_eq.mp h') hmod
          simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.add_eq, Nat.cast_add, Nat.cast_one]
          have : 2 * (n / 2) + 1 = n := by omega
          have hcast : (2 * (n / 2) + 1 : Nat) = (n : ℝ) := by exact_mod_cast this
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast; linarith
    have hz := hfl_int (SNat.add I.lo I.hi)
    rw [SNat.add_toReal] at hz
    -- Enclose midpoint and gradient remainder bounds
    -- For general integers a ≤ b, 2 * floor((a+b)/2) ≥ 2*a (because a+b ≥ 2a => floor((a+b)/2) ≥ a)!
    -- Let's prove `∀ (a b : SNat), a.toReal ≤ b.toReal → a.toReal ≤ (SNat.divFloor (SNat.add a b) 2).toReal`!
    have heven : 2 * I.lo.toReal ≤ 2 * m.toReal := by
      -- Express via Int: 2 * a ≤ a + b, so if 2*m < 2*a, then 2*m ≤ 2*a - 2 < a + b - 1, contradicting hz!
      have hmi : ∃ k : ℤ, m.toReal = (k : ℝ) := ⟨m.toInt, m.toReal_eq_intCast⟩
      have hai : ∃ a : ℤ, I.lo.toReal = (a : ℝ) := ⟨I.lo.toInt, I.lo.toReal_eq_intCast⟩
      rcases hmi with ⟨k, hk⟩; rcases hai with ⟨a, ha⟩
      change I.lo.toReal + I.hi.toReal - 1 ≤ 2 * m.toReal at hz
      rw [hk, ha] at hz ⊢
      by_contra hlt
      push Not at hlt
      have hka : k < a := by exact_mod_cast (by linarith : (k : ℝ) < (a : ℝ))
      have hle1 : k + 1 ≤ a := by omega
      have hle1R : (k : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hle1
      linarith
    linarith
  have hm_mem : I.mem (m.toReal / (IV_S : ℝ)) := by
    unfold IV.mem
    exact ⟨div_le_div_of_nonneg_right hlo_le_m (le_of_lt hS),
           div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)⟩
  refine ⟨hm_mem, ?_⟩
  have h1 : m.toReal - I.lo.toReal ≤ (ivRad I m : ℝ) := by
    have ha := SNat.abs_toReal_le (SNat.add m I.lo.neg)
    rw [SNat.add_toReal, SNat.neg_toReal] at ha
    have hmax : ((SNat.add m I.lo.neg).absNat : ℝ) ≤ (ivRad I m : ℝ) :=
      Nat.cast_le.mpr (Nat.le_max_left _ _)
    rw [abs_le] at ha; linarith
  have h2 : I.hi.toReal - m.toReal ≤ (ivRad I m : ℝ) := by
    have ha := SNat.abs_toReal_le (SNat.add I.hi m.neg)
    rw [SNat.add_toReal, SNat.neg_toReal] at ha
    have hmax : ((SNat.add I.hi m.neg).absNat : ℝ) ≤ (ivRad I m : ℝ) :=
      Nat.cast_le.mpr (Nat.le_max_right _ _)
    rw [abs_le] at ha; linarith
  rw [abs_le]
  constructor
  · have := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [sub_div] at this; linarith [hx.1]
  · have := div_le_div_of_nonneg_right h2 (le_of_lt hS)
    rw [sub_div] at this; linarith [hx.2]

/-- Soundness of centered-form polynomial upper bound via the Mean Value Theorem! -/
theorem evalPoly_le_centeredHi (p : Poly) {Iu Iv Iw1 Iw2 : IV} {u v w1 w2 : ℝ}
    (hu : Iu.mem u) (hv : Iv.mem v) (hw1 : Iw1.mem w1) (hw2 : Iw2.mem w2) :
    evalPoly p u v w1 w2 ≤
      (evalPolyCenteredHi p (polyPartialU p) (polyPartialV p) (polyPartialW1 p) (polyPartialW2 p)
        Iu Iv Iw1 Iw2).toReal / (IV_S : ℝ) := by
  have hS : (0 : ℝ) < (IV_S : ℝ) := by norm_num [IV_S]
  have hS_nat : 0 < IV_S := by norm_num [IV_S]
  set mu := ivMid Iu; set mv := ivMid Iv; set mw1 := ivMid Iw1; set mw2 := ivMid Iw2
  set ru := ivRad Iu mu; set rv := ivRad Iv mv; set rw1 := ivRad Iw1 mw1; set rw2 := ivRad Iw2 mw2
  rcases ivMid_mem_and_rad hu with ⟨hmu_mem, hdu_le⟩
  rcases ivMid_mem_and_rad hv with ⟨hmv_mem, hdv_le⟩
  rcases ivMid_mem_and_rad hw1 with ⟨hmw1_mem, hdw1_le⟩
  rcases ivMid_mem_and_rad hw2 with ⟨hmw2_mem, hdw2_le⟩
  set u0 := mu.toReal / (IV_S : ℝ); set v0 := mv.toReal / (IV_S : ℝ)
  set w10 := mw1.toReal / (IV_S : ℝ); set w20 := mw2.toReal / (IV_S : ℝ)
  let fu : ℝ → ℝ := fun s => u0 + s * (u - u0)
  let fv : ℝ → ℝ := fun s => v0 + s * (v - v0)
  let fw1 : ℝ → ℝ := fun s => w10 + s * (w1 - w10)
  let fw2 : ℝ → ℝ := fun s => w20 + s * (w2 - w20)
  let φ : ℝ → ℝ := fun s => evalPoly p (fu s) (fv s) (fw1 s) (fw2 s)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
      (evalPoly (polyPartialU p) (fu s) (fv s) (fw1 s) (fw2 s) * (u - u0) +
       evalPoly (polyPartialV p) (fu s) (fv s) (fw1 s) (fw2 s) * (v - v0) +
       evalPoly (polyPartialW1 p) (fu s) (fv s) (fw1 s) (fw2 s) * (w1 - w10) +
       evalPoly (polyPartialW2 p) (fu s) (fv s) (fw1 s) (fw2 s) * (w2 - w20)) s := by
    intro s
    have haff : ∀ (a b : ℝ), HasDerivAt (fun t => a + t * b) b s := fun a b => by
      have h1 : HasDerivAt (fun t => a + t * b) (0 + 1 * b) s :=
        (hasDerivAt_const s a).add ((hasDerivAt_id s).mul_const b)
      simpa using h1
    have hdu : HasDerivAt fu (u - u0) s := haff u0 (u - u0)
    have hdv : HasDerivAt fv (v - v0) s := haff v0 (v - v0)
    have hdw1 : HasDerivAt fw1 (w1 - w10) s := haff w10 (w1 - w10)
    have hdw2 : HasDerivAt fw2 (w2 - w20) s := haff w20 (w2 - w20)
    exact hasDerivAt_evalPoly p hdu hdv hdw1 hdw2
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope φ _ (by norm_num : (0 : ℝ) < 1) hcont
    (fun s _ => hφ_deriv s) with ⟨ξ, hξ, hslope⟩
  have hconv : ∀ (I : IV) (a b s : ℝ), I.mem a → I.mem b → 0 ≤ s → s ≤ 1 →
      I.mem (a + s * (b - a)) := by
    intro I a b s ha hb hs0 hs1
    unfold IV.mem at ha hb ⊢
    constructor <;> nlinarith
  have hfu_m : Iu.mem (fu ξ) := hconv Iu u0 u ξ hmu_mem hu (le_of_lt hξ.1) (le_of_lt hξ.2)
  have hfv_m : Iv.mem (fv ξ) := hconv Iv v0 v ξ hmv_mem hv (le_of_lt hξ.1) (le_of_lt hξ.2)
  have hfw1_m : Iw1.mem (fw1 ξ) := hconv Iw1 w10 w1 ξ hmw1_mem hw1 (le_of_lt hξ.1) (le_of_lt hξ.2)
  have hfw2_m : Iw2.mem (fw2 ξ) := hconv Iw2 w20 w2 ξ hmw2_mem hw2 (le_of_lt hξ.1) (le_of_lt hξ.2)
  -- Bound each gradient term
  have bterm : ∀ (dp : Poly) (d : ℝ) (r : Nat),
      (evalPolyIV dp Iu Iv Iw1 Iw2).mem (evalPoly dp (fu ξ) (fv ξ) (fw1 ξ) (fw2 ξ)) →
      |d| ≤ (r : ℝ) / (IV_S : ℝ) →
      evalPoly dp (fu ξ) (fv ξ) (fw1 ξ) (fw2 ξ) * d ≤
        (SNat.divCeil (SNat.p (Nat.mul (evalPolyIV dp Iu Iv Iw1 Iw2).maxAbsNat r)) IV_S).toReal / (IV_S : ℝ) := by
    intro dp d r hdp hdr
    have hga := IV.abs_le_maxAbsNat hdp
    have h1 : evalPoly dp (fu ξ) (fv ξ) (fw1 ξ) (fw2 ξ) * d ≤
        |evalPoly dp (fu ξ) (fv ξ) (fw1 ξ) (fw2 ξ)| * |d| := by
      simpa [abs_mul] using le_abs_self (evalPoly dp (fu ξ) (fv ξ) (fw1 ξ) (fw2 ξ) * d)
    have h2 : |evalPoly dp (fu ξ) (fv ξ) (fw1 ξ) (fw2 ξ)| * |d| ≤
        ((evalPolyIV dp Iu Iv Iw1 Iw2).maxAbsNat : ℝ) / IV_S * ((r : ℝ) / IV_S) :=
      mul_le_mul hga hdr (abs_nonneg d) (by positivity)
    have hcl := SNat.le_divCeil (SNat.p (Nat.mul (evalPolyIV dp Iu Iv Iw1 Iw2).maxAbsNat r)) hS_nat
    have hcl_lhs : (SNat.p (Nat.mul (evalPolyIV dp Iu Iv Iw1 Iw2).maxAbsNat r)).toReal =
        ((evalPolyIV dp Iu Iv Iw1 Iw2).maxAbsNat : ℝ) * (r : ℝ) := by
      simp [SNat.toReal, Nat.mul_eq]
    rw [hcl_lhs] at hcl
    have h3 : ((evalPolyIV dp Iu Iv Iw1 Iw2).maxAbsNat : ℝ) / IV_S * ((r : ℝ) / IV_S) =
        (((evalPolyIV dp Iu Iv Iw1 Iw2).maxAbsNat : ℝ) * (r : ℝ) / IV_S) / IV_S := by ring
    have h4 := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    linarith
  have btU := bterm (polyPartialU p) (u - u0) ru (mem_evalPolyIV _ hfu_m hfv_m hfw1_m hfw2_m) hdu_le
  have btV := bterm (polyPartialV p) (v - v0) rv (mem_evalPolyIV _ hfu_m hfv_m hfw1_m hfw2_m) hdv_le
  have btW1 := bterm (polyPartialW1 p) (w1 - w10) rw1 (mem_evalPolyIV _ hfu_m hfv_m hfw1_m hfw2_m) hdw1_le
  have btW2 := bterm (polyPartialW2 p) (w2 - w20) rw2 (mem_evalPolyIV _ hfu_m hfv_m hfw1_m hfw2_m) hdw2_le
  have hmid := (mem_evalPolyIV p
    (show (⟨mu, mu⟩ : IV).mem u0 from ⟨le_refl _, le_refl _⟩)
    (show (⟨mv, mv⟩ : IV).mem v0 from ⟨le_refl _, le_refl _⟩)
    (show (⟨mw1, mw1⟩ : IV).mem w10 from ⟨le_refl _, le_refl _⟩)
    (show (⟨mw2, mw2⟩ : IV).mem w20 from ⟨le_refl _, le_refl _⟩)).2
  have hφ1 : φ 1 = evalPoly p u v w1 w2 := by simp [φ, fu, fv, fw1, fw2]
  have hφ0 : φ 0 = evalPoly p u0 v0 w10 w20 := by simp [φ, fu, fv, fw1, fw2]
  simp only [sub_zero, div_one, hφ1, hφ0] at hslope
  unfold evalPolyCenteredHi
  dsimp only
  rw [SNat.add_toReal, SNat.add_toReal, SNat.add_toReal, SNat.add_toReal]
  simp only [add_div]
  linarith

end GFMGrid
