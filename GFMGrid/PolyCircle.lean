/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import GFMGrid.CholeskyNat
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Pure Exact-`Nat` (`SNat`) Polynomial Ring Modulo the Unit Circle `u² + v² = 2v`

Provides a unified 4-variable polynomial engine `(u, v, w1, w2)` (setting `w2 = 0` for 3-variable
single-inverter models) with exact `SNat` coefficients, canonical reduction modulo `v² = 2v - u²`,
exact Gram-matrix-to-polynomial expansion `gramToPoly`, exact symbolic partial derivatives, and
`HasDerivAt` soundness for transcendental ODE trajectories on `S¹ × ℝ²`.
-/

@[expose] public section

namespace GFMGrid

open scoped BigOperators

/-- Four-variable monomial exponent `(a, b, c1, c2)` representing `u^a * v^b * w1^c1 * w2^c2`. -/
abbrev Mono := Nat × Nat × Nat × Nat

/-- Pure `SNat` zero test. -/
@[inline] def SNat.isZero : SNat → Bool
  | .p 0 => true
  | .m 0 => true
  | _ => false

lemma SNat.toReal_eq_zero_of_isZero {c : SNat} (h : c.isZero = true) : c.toReal = 0 := by
  cases c with
  | p n =>
    cases n with
    | zero => simp [SNat.toReal]
    | succ k => simp [SNat.isZero] at h
  | m n =>
    cases n with
    | zero => simp [SNat.toReal]
    | succ k => simp [SNat.isZero] at h

/-- Pure `SNat` negation. -/
@[inline] def SNat.neg : SNat → SNat
  | .p n => .m n
  | .m n => .p n

lemma SNat.neg_toReal (c : SNat) : c.neg.toReal = -c.toReal := by
  cases c <;> simp [SNat.neg, SNat.toReal]

/-- Pure `SNat` addition using only `Nat.add`, `Nat.sub`, `Nat.ble`. -/
@[inline] def SNat.add : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.add a b)
  | .m a, .m b => .m (Nat.add a b)
  | .p a, .m b => if Nat.ble b a then .p (Nat.sub a b) else .m (Nat.sub b a)
  | .m a, .p b => if Nat.ble a b then .p (Nat.sub b a) else .m (Nat.sub a b)

lemma SNat.add_toReal (x y : SNat) : (SNat.add x y).toReal = x.toReal + y.toReal := by
  cases x with
  | p a =>
    cases y with
    | p b => simp [SNat.add, SNat.toReal, Nat.add_eq]
    | m b =>
      unfold SNat.add
      by_cases h : b ≤ a
      · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
        simp only [hb, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub h]
        ring
      · have hlt : a < b := Nat.lt_of_not_ge h
        have hb : Nat.ble b a = false := by
          cases h' : Nat.ble b a
          · rfl
          · exact absurd (Nat.ble_eq.mp h') h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hlt.le]
        ring
  | m a =>
    cases y with
    | p b =>
      unfold SNat.add
      by_cases h : a ≤ b
      · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
        simp only [hb, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub h]
        ring
      · have hlt : b < a := Nat.lt_of_not_ge h
        have hb : Nat.ble a b = false := by
          cases h' : Nat.ble a b
          · rfl
          · exact absurd (Nat.ble_eq.mp h') h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hlt.le]
        ring
    | m b =>
      simp [SNat.add, SNat.toReal, Nat.add_eq]
      ring

/-- Pure `SNat` multiplication using only `Nat.mul`. -/
@[inline] def SNat.mul : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.mul a b)
  | .m a, .m b => .p (Nat.mul a b)
  | .p a, .m b => .m (Nat.mul a b)
  | .m a, .p b => .m (Nat.mul a b)

lemma SNat.mul_toReal (x y : SNat) : (SNat.mul x y).toReal = x.toReal * y.toReal := by
  cases x <;> cases y <;> simp [SNat.mul, SNat.toReal, Nat.mul_eq]

/-- Pure `Nat` scalar multiplication on `SNat`. -/
@[inline] def SNat.scaleNat (k : Nat) : SNat → SNat
  | .p a => .p (Nat.mul k a)
  | .m a => .m (Nat.mul k a)

lemma SNat.scaleNat_toReal (k : Nat) (x : SNat) :
    (SNat.scaleNat k x).toReal = (k : ℝ) * x.toReal := by
  cases x <;> simp [SNat.scaleNat, SNat.toReal, Nat.mul_eq]

/-- Monomial lexicographic comparison in pure `Nat`. -/
@[inline] def monoEq (m1 m2 : Mono) : Bool :=
  Nat.beq m1.1 m2.1 && Nat.beq m1.2.1 m2.2.1 &&
  Nat.beq m1.2.2.1 m2.2.2.1 && Nat.beq m1.2.2.2 m2.2.2.2

@[inline] def monoLt (m1 m2 : Mono) : Bool :=
  if Nat.blt m1.1 m2.1 then true
  else if Nat.beq m1.1 m2.1 then
    if Nat.blt m1.2.1 m2.2.1 then true
    else if Nat.beq m1.2.1 m2.2.1 then
      if Nat.blt m1.2.2.1 m2.2.2.1 then true
      else if Nat.beq m1.2.2.1 m2.2.2.1 then Nat.blt m1.2.2.2 m2.2.2.2
      else false
    else false
  else false

lemma monoEq_sound {m1 m2 : Mono} (h : monoEq m1 m2 = true) : m1 = m2 := by
  rcases m1 with ⟨a1, b1, c1, d1⟩
  rcases m2 with ⟨a2, b2, c2, d2⟩
  simp only [monoEq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  subst h1; subst h2; subst h3; subst h4; rfl

/-- Monomial multiplication (exponent addition). -/
@[inline] def monoMul (m1 m2 : Mono) : Mono :=
  (Nat.add m1.1 m2.1, Nat.add m1.2.1 m2.2.1, Nat.add m1.2.2.1 m2.2.2.1, Nat.add m1.2.2.2 m2.2.2.2)

/-- Real evaluation of a monomial `u^a * v^b * w1^c1 * w2^c2`. -/
def evalMono (m : Mono) (u v w1 w2 : ℝ) : ℝ :=
  u ^ m.1 * v ^ m.2.1 * w1 ^ m.2.2.1 * w2 ^ m.2.2.2

lemma evalMono_mul (m1 m2 : Mono) (u v w1 w2 : ℝ) :
    evalMono (monoMul m1 m2) u v w1 w2 =
    evalMono m1 u v w1 w2 * evalMono m2 u v w1 w2 := by
  simp only [evalMono, monoMul, Nat.add_eq, pow_add]
  ring

/-- Polynomial represented as a list of `(Mono, SNat)` terms. -/
abbrev Poly := List (Mono × SNat)

/-- Real evaluation of a polynomial. -/
def evalPoly : Poly → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | (m, c) :: rest, u, v, w1, w2 =>
      c.toReal * evalMono m u v w1 w2 + evalPoly rest u v w1 w2

/-- Insert a term into a sorted `Poly`, combining equal monomials. -/
def insertTerm (m : Mono) (c : SNat) : Poly → Poly
  | [] => if c.isZero then [] else [(m, c)]
  | (m', c') :: rest =>
    if monoEq m m' then
      let s := SNat.add c c'
      if s.isZero then rest else (m', s) :: rest
    else if monoLt m m' then
      if c.isZero then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: insertTerm m c rest

lemma evalPoly_insertTerm (m : Mono) (c : SNat) (p : Poly) (u v w1 w2 : ℝ) :
    evalPoly (insertTerm m c p) u v w1 w2 =
    c.toReal * evalMono m u v w1 w2 + evalPoly p u v w1 w2 := by
  induction p with
  | nil =>
    unfold insertTerm
    by_cases hz : c.isZero = true
    · simp [hz, evalPoly, SNat.toReal_eq_zero_of_isZero hz]
    · simp [hz, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    unfold insertTerm
    by_cases heq : monoEq m m' = true
    · have hm : m = m' := monoEq_sound heq
      subst hm
      simp only [heq, ↓reduceIte]
      by_cases hz : (SNat.add c c').isZero = true
      · simp only [hz, ↓reduceIte, evalPoly]
        have h0 := SNat.toReal_eq_zero_of_isZero hz
        rw [SNat.add_toReal] at h0
        have h1 : c.toReal * evalMono m u v w1 w2 + c'.toReal * evalMono m u v w1 w2 = 0 := by
          calc c.toReal * evalMono m u v w1 w2 + c'.toReal * evalMono m u v w1 w2
              = (c.toReal + c'.toReal) * evalMono m u v w1 w2 := by ring
            _ = 0 := by rw [h0, zero_mul]
        linarith
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, evalPoly, SNat.add_toReal]
        ring
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : monoLt m m' = true
      · simp only [hlt, ↓reduceIte]
        by_cases hz : c.isZero = true
        · simp [hz, evalPoly, SNat.toReal_eq_zero_of_isZero hz]
        · simp [hz, evalPoly]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalPoly, ih]
        ring

/-- Reduce a term `(a, b, c1, c2, c)` modulo `v² = 2v - u²` and accumulate into `acc`. -/
def reduceInsert : Nat → Nat → Nat → Nat → SNat → Poly → Poly
  | a, 0, c1, c2, c, acc => insertTerm (a, 0, c1, c2) c acc
  | a, 1, c1, c2, c, acc => insertTerm (a, 1, c1, c2) c acc
  | a, b + 2, c1, c2, c, acc =>
      let acc1 := reduceInsert a (b + 1) c1 c2 (SNat.scaleNat 2 c) acc
      reduceInsert (Nat.add a 2) b c1 c2 c.neg acc1

lemma evalPoly_reduceInsert (a b c1 c2 : Nat) (c : SNat) (acc : Poly) (u v w1 w2 : ℝ)
    (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (reduceInsert a b c1 c2 c acc) u v w1 w2 =
    c.toReal * evalMono (a, b, c1, c2) u v w1 w2 + evalPoly acc u v w1 w2 := by
  induction b using Nat.strong_induction_on generalizing a c acc with
  | ind b ih =>
    match b with
    | 0 =>
      simp only [reduceInsert]
      exact evalPoly_insertTerm _ _ _ _ _ _ _
    | 1 =>
      simp only [reduceInsert]
      exact evalPoly_insertTerm _ _ _ _ _ _ _
    | b' + 2 =>
      simp only [reduceInsert]
      rw [ih b' (by omega), ih (b' + 1) (by omega)]
      simp only [SNat.neg_toReal, SNat.scaleNat_toReal, evalMono, Nat.add_eq, Nat.cast_ofNat]
      have hv2 : v ^ 2 = 2 * v - u ^ 2 := by linarith
      have hp : v ^ (b' + 2) = v ^ b' * v ^ 2 := by ring
      have hp1 : v ^ (b' + 1) = v ^ b' * v := by ring
      have ha2 : u ^ (a + 2) = u ^ a * u ^ 2 := by ring
      rw [hp, hv2, hp1, ha2]
      ring

/-- Reduce an entire polynomial modulo `v² = 2v - u²` into canonical sorted form. -/
def polyReduceAux : Poly → Poly → Poly
  | [], acc => acc
  | (m, c) :: rest, acc =>
      polyReduceAux rest (reduceInsert m.1 m.2.1 m.2.2.1 m.2.2.2 c acc)

def polyReduce (p : Poly) : Poly := polyReduceAux p []

lemma evalPoly_polyReduceAux (p acc : Poly) (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyReduceAux p acc) u v w1 w2 =
    evalPoly p u v w1 w2 + evalPoly acc u v w1 w2 := by
  induction p generalizing acc with
  | nil => simp [polyReduceAux, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨⟨a, b, c1, c2⟩, c⟩
    simp only [polyReduceAux, evalPoly]
    rw [ih, evalPoly_reduceInsert _ _ _ _ _ _ _ _ _ _ hcirc]
    ring

lemma evalPoly_polyReduce (p : Poly) (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyReduce p) u v w1 w2 = evalPoly p u v w1 w2 := by
  unfold polyReduce
  rw [evalPoly_polyReduceAux p [] u v w1 w2 hcirc]
  simp [evalPoly]

/-- Canonical polynomial addition (reduced modulo `v² = 2v - u²`). -/
def polyAdd (p q : Poly) : Poly := polyReduceAux q (polyReduce p)

lemma evalPoly_polyAdd (p q : Poly) (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyAdd p q) u v w1 w2 = evalPoly p u v w1 w2 + evalPoly q u v w1 w2 := by
  unfold polyAdd
  rw [evalPoly_polyReduceAux _ _ _ _ _ _ hcirc, evalPoly_polyReduce _ _ _ _ _ hcirc]
  ring

/-- Canonical polynomial scaling by an `SNat`. -/
def polyScaleAux (s : SNat) : Poly → Poly → Poly
  | [], acc => acc
  | (m, c) :: rest, acc =>
      polyScaleAux s rest (reduceInsert m.1 m.2.1 m.2.2.1 m.2.2.2 (SNat.mul s c) acc)

def polyScale (s : SNat) (p : Poly) : Poly := polyScaleAux s p []

lemma evalPoly_polyScaleAux (s : SNat) (p acc : Poly) (u v w1 w2 : ℝ)
    (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyScaleAux s p acc) u v w1 w2 =
    s.toReal * evalPoly p u v w1 w2 + evalPoly acc u v w1 w2 := by
  induction p generalizing acc with
  | nil => simp [polyScaleAux, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨⟨a, b, c1, c2⟩, c⟩
    simp only [polyScaleAux, evalPoly]
    rw [ih, evalPoly_reduceInsert _ _ _ _ _ _ _ _ _ _ hcirc, SNat.mul_toReal]
    ring

lemma evalPoly_polyScale (s : SNat) (p : Poly) (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyScale s p) u v w1 w2 = s.toReal * evalPoly p u v w1 w2 := by
  unfold polyScale
  rw [evalPoly_polyScaleAux _ _ _ _ _ _ _ hcirc]
  simp [evalPoly]

/-- Canonical polynomial multiplication modulo `v² = 2v - u²`. -/
def polyMulTerm (m : Mono) (c : SNat) : Poly → Poly → Poly
  | [], acc => acc
  | (m2, c2) :: rest, acc =>
      let mp := monoMul m m2
      polyMulTerm m c rest (reduceInsert mp.1 mp.2.1 mp.2.2.1 mp.2.2.2 (SNat.mul c c2) acc)

def polyMulAux : Poly → Poly → Poly → Poly
  | [], _, acc => acc
  | (m, c) :: rest, q, acc => polyMulAux rest q (polyMulTerm m c q acc)

def polyMul (p q : Poly) : Poly := polyMulAux p q []

lemma evalPoly_polyMulTerm (m : Mono) (c : SNat) (q acc : Poly) (u v w1 w2 : ℝ)
    (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyMulTerm m c q acc) u v w1 w2 =
    c.toReal * evalMono m u v w1 w2 * evalPoly q u v w1 w2 + evalPoly acc u v w1 w2 := by
  induction q generalizing acc with
  | nil => simp [polyMulTerm, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [polyMulTerm, evalPoly]
    rw [ih, evalPoly_reduceInsert _ _ _ _ _ _ _ _ _ _ hcirc, SNat.mul_toReal]
    have hm : evalMono ((monoMul m m2).1, (monoMul m m2).2.1, (monoMul m m2).2.2.1, (monoMul m m2).2.2.2) u v w1 w2 =
        evalMono m u v w1 w2 * evalMono m2 u v w1 w2 := by
      simpa using evalMono_mul m m2 u v w1 w2
    rw [hm]
    ring

lemma evalPoly_polyMulAux (p q acc : Poly) (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyMulAux p q acc) u v w1 w2 =
    evalPoly p u v w1 w2 * evalPoly q u v w1 w2 + evalPoly acc u v w1 w2 := by
  induction p generalizing acc with
  | nil => simp [polyMulAux, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyMulAux, evalPoly]
    rw [ih, evalPoly_polyMulTerm _ _ _ _ _ _ _ _ hcirc]
    ring

lemma evalPoly_polyMul (p q : Poly) (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly (polyMul p q) u v w1 w2 = evalPoly p u v w1 w2 * evalPoly q u v w1 w2 := by
  unfold polyMul
  rw [evalPoly_polyMulAux _ _ _ _ _ _ _ hcirc]
  simp [evalPoly]

/-- Expand a Gram matrix `W` over `basis` into a canonical `Poly` modulo `v² = 2v - u²`. -/
def gramRowToPoly (mi : Mono) : List SNat → List Mono → Poly → Poly
  | [], _, acc => acc
  | _, [], acc => acc
  | w :: ws, mj :: ms, acc =>
      let mp := monoMul mi mj
      gramRowToPoly mi ws ms (reduceInsert mp.1 mp.2.1 mp.2.2.1 mp.2.2.2 w acc)

def gramToPolyAux : List (List SNat) → List Mono → List Mono → Poly → Poly
  | [], _, _, acc => acc
  | _, [], _, acc => acc
  | row :: rows, mi :: ms, basis, acc =>
      gramToPolyAux rows ms basis (gramRowToPoly mi row basis acc)

def gramToPoly (W : List (List SNat)) (basis : List Mono) : Poly :=
  gramToPolyAux W basis basis []

lemma evalPoly_gramRowToPoly (mi : Mono) (row : List SNat) (ms : List Mono) (acc : Poly)
    (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v)
    (hlen : row.length = ms.length) :
    evalPoly (gramRowToPoly mi row ms acc) u v w1 w2 =
    (∑ j : Fin ms.length,
      (row.getD j.val (SNat.p 0)).toReal * evalMono mi u v w1 w2 * evalMono (ms.getD j.val (0,0,0,0)) u v w1 w2) +
    evalPoly acc u v w1 w2 := by
  induction row generalizing ms acc with
  | nil =>
    cases ms with
    | nil => simp [gramRowToPoly]
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases ms with
    | nil => simp at hlen
    | cons mj mrest =>
      have hlen' : ws.length = mrest.length := by simpa using hlen
      simp only [gramRowToPoly]
      rw [ih mrest _ hlen', evalPoly_reduceInsert _ _ _ _ _ _ _ _ _ _ hcirc]
      have hm : evalMono ((monoMul mi mj).1, (monoMul mi mj).2.1, (monoMul mi mj).2.2.1, (monoMul mi mj).2.2.2) u v w1 w2 =
          evalMono mi u v w1 w2 * evalMono mj u v w1 w2 := by
        simpa using evalMono_mul mi mj u v w1 w2
      rw [hm]
      have hsum :
          ∑ j : Fin (mj :: mrest).length,
            ((w :: ws).getD j.val (SNat.p 0)).toReal * evalMono mi u v w1 w2 *
              evalMono ((mj :: mrest).getD j.val (0, 0, 0, 0)) u v w1 w2 =
          w.toReal * evalMono mi u v w1 w2 * evalMono mj u v w1 w2 +
          ∑ j : Fin mrest.length,
            (ws.getD j.val (SNat.p 0)).toReal * evalMono mi u v w1 w2 *
              evalMono (mrest.getD j.val (0, 0, 0, 0)) u v w1 w2 := by
        simp [Fin.sum_univ_succ]
      rw [hsum]
      ring

lemma evalPoly_gramToPolyAux (W : List (List SNat)) (ms basis : List Mono) (acc : Poly)
    (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v)
    (hW : W.length = ms.length)
    (hrows : ∀ i : Fin ms.length, (W.getD i.val []).length = basis.length) :
    evalPoly (gramToPolyAux W ms basis acc) u v w1 w2 =
    (∑ i : Fin ms.length, ∑ j : Fin basis.length,
      ((W.getD i.val []).getD j.val (SNat.p 0)).toReal *
        evalMono (ms.getD i.val (0,0,0,0)) u v w1 w2 *
        evalMono (basis.getD j.val (0,0,0,0)) u v w1 w2) +
    evalPoly acc u v w1 w2 := by
  induction W generalizing ms acc with
  | nil =>
    cases ms with
    | nil => simp [gramToPolyAux]
    | cons _ _ => simp at hW
  | cons row rows ih =>
    cases ms with
    | nil => simp at hW
    | cons mi mrest =>
      have hW' : rows.length = mrest.length := by simpa using hW
      have hrow0 : row.length = basis.length := by
        have h := hrows ⟨0, by simp⟩
        simpa using h
      have hrows' : ∀ i : Fin mrest.length, (rows.getD i.val []).length = basis.length := fun i => by
        have h := hrows ⟨i.val + 1, by simp [i.isLt]⟩
        simpa using h
      simp only [gramToPolyAux]
      rw [ih mrest _ hW' hrows', evalPoly_gramRowToPoly mi row basis acc u v w1 w2 hcirc hrow0]
      have hsum :
          ∑ i : Fin (mi :: mrest).length, ∑ j : Fin basis.length,
            (((row :: rows).getD i.val []).getD j.val (SNat.p 0)).toReal *
              evalMono ((mi :: mrest).getD i.val (0, 0, 0, 0)) u v w1 w2 *
              evalMono (basis.getD j.val (0, 0, 0, 0)) u v w1 w2 =
          (∑ j : Fin basis.length,
            (row.getD j.val (SNat.p 0)).toReal * evalMono mi u v w1 w2 *
              evalMono (basis.getD j.val (0, 0, 0, 0)) u v w1 w2) +
          ∑ i : Fin mrest.length, ∑ j : Fin basis.length,
            ((rows.getD i.val []).getD j.val (SNat.p 0)).toReal *
              evalMono (mrest.getD i.val (0, 0, 0, 0)) u v w1 w2 *
              evalMono (basis.getD j.val (0, 0, 0, 0)) u v w1 w2 := by
        simp [Fin.sum_univ_succ]
      rw [hsum]
      ring

/-- Connect `gramToPoly W basis` directly to `choleskyNat_psd_of_checks`! -/
theorem evalPoly_gramToPoly_nonneg {S2 DEN n : Nat} (hS2 : 0 < S2)
    (W R : List (List SNat)) (basis : List Mono)
    (hbn : basis.length = n)
    (hmeta : checkMatMeta n W R = true)
    (hrows : ∀ i : Fin n, checkRowNat S2 DEN (W.getD i.val []) (R.getD i.val []) R i.val = true)
    (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    0 ≤ evalPoly (gramToPoly W basis) u v w1 w2 := by
  subst hbn
  have hm := checkMatMeta_sound basis.length W R hmeta
  unfold gramToPoly
  rw [evalPoly_gramToPolyAux W basis basis [] u v w1 w2 hcirc hm.1 hm.2.2.1]
  simp only [evalPoly, add_zero]
  have hpsd := choleskyNat_psd_of_checks hS2 W R hmeta hrows
    (fun i => evalMono (basis.getD i.val (0, 0, 0, 0)) u v w1 w2)
  refine le_trans hpsd (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : i.val < W.length := by rw [hm.1]; exact i.isLt
  have hj : j.val < (W.getD i.val []).length := by rw [hm.2.2.1 i]; exact j.isLt
  have hri : j.val < W[i.val].length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hj
    exact hj
  simp only [matEntry, getSNatR, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hri]

/-- Pure Bool zero check on canonical `Poly`. -/
def polyIsZero (p : Poly) : Bool := p.all (fun tc => tc.2.isZero)

lemma evalPoly_eq_zero_of_isZero {p : Poly} (h : polyIsZero p = true) (u v w1 w2 : ℝ) :
    evalPoly p u v w1 w2 = 0 := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyIsZero, List.all_cons, Bool.and_eq_true] at h
    simp only [evalPoly, SNat.toReal_eq_zero_of_isZero h.1, zero_mul, zero_add]
    exact ih h.2

/-- Pure Bool polynomial equality modulo `v² = 2v - u²`. -/
def checkPolyEq (p q : Poly) : Bool :=
  polyIsZero (polyAdd p (polyScale (SNat.m 1) q))

lemma evalPoly_eq_of_check {p q : Poly} (h : checkPolyEq p q = true)
    (u v w1 w2 : ℝ) (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    evalPoly p u v w1 w2 = evalPoly q u v w1 w2 := by
  have h0 := evalPoly_eq_zero_of_isZero h u v w1 w2
  rw [evalPoly_polyAdd _ _ _ _ _ _ hcirc, evalPoly_polyScale _ _ _ _ _ _ hcirc] at h0
  simp only [SNat.toReal, Nat.cast_one] at h0
  linarith

/-! ### Exact Symbolic Partial Derivatives with `HasDerivAt` Soundness -/

def polyPartialU : Poly → Poly
  | [] => []
  | ((0, _, _, _), _) :: rest => polyPartialU rest
  | ((a + 1, b, c1, c2), c) :: rest =>
      ((a, b, c1, c2), SNat.scaleNat (a + 1) c) :: polyPartialU rest

def polyPartialV : Poly → Poly
  | [] => []
  | ((_, 0, _, _), _) :: rest => polyPartialV rest
  | ((a, b + 1, c1, c2), c) :: rest =>
      ((a, b, c1, c2), SNat.scaleNat (b + 1) c) :: polyPartialV rest

def polyPartialW1 : Poly → Poly
  | [] => []
  | ((_, _, 0, _), _) :: rest => polyPartialW1 rest
  | ((a, b, c1 + 1, c2), c) :: rest =>
      ((a, b, c1, c2), SNat.scaleNat (c1 + 1) c) :: polyPartialW1 rest

def polyPartialW2 : Poly → Poly
  | [] => []
  | ((_, _, _, 0), _) :: rest => polyPartialW2 rest
  | ((a, b, c1, c2 + 1), c) :: rest =>
      ((a, b, c1, c2), SNat.scaleNat (c2 + 1) c) :: polyPartialW2 rest

/-- Derivative factor `k * x^(k-1)` as a clean helper without nested `match`es. -/
def powDeriv (x : ℝ) : Nat → ℝ
  | 0 => 0
  | k + 1 => ((k + 1 : Nat) : ℝ) * x ^ k

lemma powDeriv_eq (x : ℝ) (k : Nat) :
    (k : ℝ) * x ^ (k - 1) = powDeriv x k := by
  cases k <;> simp [powDeriv]

private lemma evalPoly_partialU_cons (a b c1 c2 : Nat) (c : SNat) (rest : Poly) (u v w1 w2 : ℝ) :
    evalPoly (polyPartialU (((a, b, c1, c2), c) :: rest)) u v w1 w2 =
    c.toReal * (powDeriv u a * v ^ b * w1 ^ c1 * w2 ^ c2) +
    evalPoly (polyPartialU rest) u v w1 w2 := by
  cases a with
  | zero => simp [polyPartialU, powDeriv]
  | succ k => simp only [polyPartialU, evalPoly, evalMono, SNat.scaleNat_toReal, powDeriv]; ring

private lemma evalPoly_partialV_cons (a b c1 c2 : Nat) (c : SNat) (rest : Poly) (u v w1 w2 : ℝ) :
    evalPoly (polyPartialV (((a, b, c1, c2), c) :: rest)) u v w1 w2 =
    c.toReal * (u ^ a * powDeriv v b * w1 ^ c1 * w2 ^ c2) +
    evalPoly (polyPartialV rest) u v w1 w2 := by
  cases b with
  | zero => simp [polyPartialV, powDeriv]
  | succ k => simp only [polyPartialV, evalPoly, evalMono, SNat.scaleNat_toReal, powDeriv]; ring

private lemma evalPoly_partialW1_cons (a b c1 c2 : Nat) (c : SNat) (rest : Poly) (u v w1 w2 : ℝ) :
    evalPoly (polyPartialW1 (((a, b, c1, c2), c) :: rest)) u v w1 w2 =
    c.toReal * (u ^ a * v ^ b * powDeriv w1 c1 * w2 ^ c2) +
    evalPoly (polyPartialW1 rest) u v w1 w2 := by
  cases c1 with
  | zero => simp [polyPartialW1, powDeriv]
  | succ k => simp only [polyPartialW1, evalPoly, evalMono, SNat.scaleNat_toReal, powDeriv]; ring

private lemma evalPoly_partialW2_cons (a b c1 c2 : Nat) (c : SNat) (rest : Poly) (u v w1 w2 : ℝ) :
    evalPoly (polyPartialW2 (((a, b, c1, c2), c) :: rest)) u v w1 w2 =
    c.toReal * (u ^ a * v ^ b * w1 ^ c1 * powDeriv w2 c2) +
    evalPoly (polyPartialW2 rest) u v w1 w2 := by
  cases c2 with
  | zero => simp [polyPartialW2, powDeriv]
  | succ k => simp only [polyPartialW2, evalPoly, evalMono, SNat.scaleNat_toReal, powDeriv]; ring

lemma hasDerivAt_evalMono (m : Mono) {u v w1 w2 : ℝ → ℝ} {du dv dw1 dw2 t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hw1 : HasDerivAt w1 dw1 t) (hw2 : HasDerivAt w2 dw2 t) :
    HasDerivAt (fun s => evalMono m (u s) (v s) (w1 s) (w2 s))
      ((powDeriv (u t) m.1 * v t ^ m.2.1 * w1 t ^ m.2.2.1 * w2 t ^ m.2.2.2) * du +
       (u t ^ m.1 * powDeriv (v t) m.2.1 * w1 t ^ m.2.2.1 * w2 t ^ m.2.2.2) * dv +
       (u t ^ m.1 * v t ^ m.2.1 * powDeriv (w1 t) m.2.2.1 * w2 t ^ m.2.2.2) * dw1 +
       (u t ^ m.1 * v t ^ m.2.1 * w1 t ^ m.2.2.1 * powDeriv (w2 t) m.2.2.2) * dw2) t := by
  rcases m with ⟨a, b, c, d⟩
  have h1 : HasDerivAt (fun s => u s ^ a) (powDeriv (u t) a * du) t := by
    rw [← powDeriv_eq]; exact hu.pow a
  have h2 : HasDerivAt (fun s => v s ^ b) (powDeriv (v t) b * dv) t := by
    rw [← powDeriv_eq]; exact hv.pow b
  have h3 : HasDerivAt (fun s => w1 s ^ c) (powDeriv (w1 t) c * dw1) t := by
    rw [← powDeriv_eq]; exact hw1.pow c
  have h4 : HasDerivAt (fun s => w2 s ^ d) (powDeriv (w2 t) d * dw2) t := by
    rw [← powDeriv_eq]; exact hw2.pow d
  have h1234 : HasDerivAt (fun s => evalMono (a, b, c, d) (u s) (v s) (w1 s) (w2 s)) _ t :=
    ((h1.mul h2).mul h3).mul h4
  convert h1234 using 1
  simp only [Pi.mul_apply]
  ring

lemma hasDerivAt_evalPoly (p : Poly) {u v w1 w2 : ℝ → ℝ} {du dv dw1 dw2 t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hw1 : HasDerivAt w1 dw1 t) (hw2 : HasDerivAt w2 dw2 t) :
    HasDerivAt (fun s => evalPoly p (u s) (v s) (w1 s) (w2 s))
      (evalPoly (polyPartialU p) (u t) (v t) (w1 t) (w2 t) * du +
       evalPoly (polyPartialV p) (u t) (v t) (w1 t) (w2 t) * dv +
       evalPoly (polyPartialW1 p) (u t) (v t) (w1 t) (w2 t) * dw1 +
       evalPoly (polyPartialW2 p) (u t) (v t) (w1 t) (w2 t) * dw2) t := by
  induction p with
  | nil =>
    simp only [evalPoly, polyPartialU, polyPartialV, polyPartialW1, polyPartialW2, zero_mul, add_zero]
    exact hasDerivAt_const t 0
  | cons hd rest ih =>
    rcases hd with ⟨⟨a, b, c1, c2⟩, c⟩
    have hm := (hasDerivAt_evalMono (a, b, c1, c2) hu hv hw1 hw2).const_mul c.toReal
    have hsum : HasDerivAt (fun s => evalPoly (((a, b, c1, c2), c) :: rest) (u s) (v s) (w1 s) (w2 s)) _ t :=
      hm.add ih
    convert hsum using 1
    rw [evalPoly_partialU_cons, evalPoly_partialV_cons, evalPoly_partialW1_cons, evalPoly_partialW2_cons]
    ring


/-! ### Automatic Quantitative Upper Bound `evalPoly p ≤ K * (2v + w1² + w2²)` on Bounded Sets -/

/-- Check that every nonzero monomial in `p` has vanishing order ≥ 2 at `(0,0,0,0)` on the circle
(counting `v` as order 2 since `2v = u² + v²`, and `u, w1, w2` as order 1). -/
def monoOrderGe2 (m : Mono) : Bool :=
  Nat.ble 1 m.2.1 || Nat.ble 2 (Nat.add m.1 (Nat.add m.2.2.1 m.2.2.2))

def polyOrderGe2 (p : Poly) : Bool :=
  p.all (fun tc => tc.2.isZero || monoOrderGe2 tc.1)

/-- Pure `Nat` magnitude of `SNat`. -/
@[inline] def SNat.absNat : SNat → Nat
  | .p n => n
  | .m n => n

lemma SNat.abs_toReal_le (c : SNat) : |c.toReal| ≤ (c.absNat : ℝ) := by
  cases c <;> simp [SNat.toReal, SNat.absNat]

/-- Pure `Nat` upper bound `K` such that `|evalMono m u v w1 w2| ≤ K * (2v + w1² + w2²)` whenever
`u² + v² = 2v`, `|w1| ≤ BW`, `|w2| ≤ BW`, and `monoOrderGe2 m = true`. -/
def monoUpperCoeff (m : Mono) (BW : Nat) : Nat :=
  Nat.mul (Nat.pow 2 m.2.1) (Nat.pow (Nat.max 1 BW) (Nat.add m.2.2.1 m.2.2.2))

def polyUpperBoundRho (p : Poly) (BW : Nat) : Nat :=
  p.foldl (fun acc tc => Nat.add acc (Nat.mul tc.2.absNat (monoUpperCoeff tc.1 BW))) 0

private lemma circle_bounds {u v : ℝ} (hcirc : u ^ 2 + v ^ 2 = 2 * v) :
    0 ≤ v ∧ v ≤ 2 ∧ |u| ≤ 1 ∧ u ^ 2 ≤ 2 * v := by
  have hv0 : 0 ≤ v := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hv2 : v ≤ 2 := by nlinarith [sq_nonneg u, sq_nonneg (v - 1)]
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v - 1)]
  have hu1 : |u| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hu2v : u ^ 2 ≤ 2 * v := by nlinarith [sq_nonneg v]
  exact ⟨hv0, hv2, hu1, hu2v⟩

private lemma evalMono_abs_le_rho (m : Mono) (BW : Nat) {u v w1 w2 : ℝ}
    (hcirc : u ^ 2 + v ^ 2 = 2 * v) (hw1 : |w1| ≤ (BW : ℝ)) (hw2 : |w2| ≤ (BW : ℝ))
    (hord : monoOrderGe2 m = true) :
    |evalMono m u v w1 w2| ≤ (monoUpperCoeff m BW : ℝ) * (2 * v + w1 ^ 2 + w2 ^ 2) := by
  rcases m with ⟨a, b, c1, c2⟩
  rcases circle_bounds hcirc with ⟨hv0, hv2, hu1, hu2v⟩
  set B : ℝ := ((Nat.max 1 BW : Nat) : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by
    have h1 : (1 : Nat) ≤ Nat.max 1 BW := Nat.le_max_left 1 BW
    have h2 : ((1 : Nat) : ℝ) ≤ ((Nat.max 1 BW : Nat) : ℝ) := Nat.cast_le.mpr h1
    rwa [Nat.cast_one] at h2
  have hB0 : 0 ≤ B := by linarith
  have hBW_le_B : (BW : ℝ) ≤ B := Nat.cast_le.mpr (Nat.le_max_right 1 BW)
  have hw1B : |w1| ≤ B := le_trans hw1 hBW_le_B
  have hw2B : |w2| ≤ B := le_trans hw2 hBW_le_B
  have hpow_u : ∀ k, |u| ^ k ≤ 1 := fun k => pow_le_one₀ (abs_nonneg u) hu1
  have hpow_v : ∀ k, |v| ^ k ≤ 2 ^ k := fun k => by
    rw [abs_of_nonneg hv0]
    exact pow_le_pow_left₀ hv0 hv2 k
  have hpow_w1 : ∀ k, |w1| ^ k ≤ B ^ k := fun k => pow_le_pow_left₀ (abs_nonneg w1) hw1B k
  have hpow_w2 : ∀ k, |w2| ^ k ≤ B ^ k := fun k => pow_le_pow_left₀ (abs_nonneg w2) hw2B k
  have hcoeff : (monoUpperCoeff (a, b, c1, c2) BW : ℝ) = (2 : ℝ) ^ b * B ^ (c1 + c2) := by
    simp [monoUpperCoeff, B, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
  rw [hcoeff]
  have habs_m : |evalMono (a, b, c1, c2) u v w1 w2| =
      |u| ^ a * |v| ^ b * |w1| ^ c1 * |w2| ^ c2 := by
    simp [evalMono, abs_mul, abs_pow]
  rw [habs_m]
  have hrho0 : 0 ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
  -- Case 1: b ≥ 1 (factor out one v ≤ (1/2) * (2v + w1^2 + w2^2) ≤ 2 * (2v + w1^2 + w2^2))
  cases b with
  | succ b' =>
    have hv_le : |v| ≤ 2 * (2 * v + w1 ^ 2 + w2 ^ 2) := by
      rw [abs_of_nonneg hv0]; nlinarith [sq_nonneg w1, sq_nonneg w2]
    have hrest : |u| ^ a * |v| ^ b' * |w1| ^ c1 * |w2| ^ c2 ≤ (2 : ℝ) ^ b' * B ^ (c1 + c2) := by
      rw [pow_add]
      have h1 := hpow_u a
      have h2 := hpow_v b'
      have h3 := hpow_w1 c1
      have h4 := hpow_w2 c2
      have h12 : |u| ^ a * |v| ^ b' ≤ 1 * (2 : ℝ) ^ b' :=
        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg v) _) zero_le_one
      have h34 : |w1| ^ c1 * |w2| ^ c2 ≤ B ^ c1 * B ^ c2 :=
        mul_le_mul h3 h4 (pow_nonneg (abs_nonneg w2) _) (pow_nonneg hB0 _)
      have := mul_le_mul h12 h34 (mul_nonneg (pow_nonneg (abs_nonneg w1) _) (pow_nonneg (abs_nonneg w2) _))
        (by positivity)
      linarith
    have hmul : (|u| ^ a * |v| ^ b' * |w1| ^ c1 * |w2| ^ c2) * |v| ≤
        ((2 : ℝ) ^ b' * B ^ (c1 + c2)) * (2 * (2 * v + w1 ^ 2 + w2 ^ 2)) :=
      mul_le_mul hrest hv_le (abs_nonneg v) (by positivity)
    calc |u| ^ a * |v| ^ (b' + 1) * |w1| ^ c1 * |w2| ^ c2
        = (|u| ^ a * |v| ^ b' * |w1| ^ c1 * |w2| ^ c2) * |v| := by ring
      _ ≤ ((2 : ℝ) ^ b' * B ^ (c1 + c2)) * (2 * (2 * v + w1 ^ 2 + w2 ^ 2)) := hmul
      _ = (2 : ℝ) ^ (b' + 1) * B ^ (c1 + c2) * (2 * v + w1 ^ 2 + w2 ^ 2) := by ring
  | zero =>
    -- b = 0, so a + c1 + c2 ≥ 2!
    simp only [monoOrderGe2, Nat.ble_eq, Bool.or_eq_true, Nat.add_eq] at hord
    have hdeg2 : 2 ≤ a + (c1 + c2) := by omega
    simp only [pow_zero, mul_one, one_mul]
    -- Show |u|^a * |w1|^c1 * |w2|^c2 ≤ B^(c1+c2) * (2v + w1^2 + w2^2)
    -- Every pair of factors from {|u|, |w1|, |w2|} has product ≤ (2v + w1^2 + w2^2) (and ≤ B^k * (2v+w1^2+w2^2) since B ≥ 1)!
    have hpair_uu : |u| ^ 2 ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg w1, sq_nonneg w2]
    have hpair_w1w1 : |w1| ^ 2 ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg w2]
    have hpair_w2w2 : |w2| ^ 2 ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg w1]
    have hpair_uw1 : |u| * |w1| ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by
      have : 2 * |u| * |w1| ≤ |u| ^ 2 + |w1| ^ 2 := by nlinarith [sq_nonneg (|u| - |w1|)]
      rw [sq_abs, sq_abs] at this; nlinarith [sq_nonneg w2]
    have hpair_uw2 : |u| * |w2| ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by
      have : 2 * |u| * |w2| ≤ |u| ^ 2 + |w2| ^ 2 := by nlinarith [sq_nonneg (|u| - |w2|)]
      rw [sq_abs, sq_abs] at this; nlinarith [sq_nonneg w1]
    have hpair_w1w2 : |w1| * |w2| ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by
      have : 2 * |w1| * |w2| ≤ |w1| ^ 2 + |w2| ^ 2 := by nlinarith [sq_nonneg (|w1| - |w2|)]
      rw [sq_abs, sq_abs] at this; nlinarith
    have hB_pow_mono : ∀ k m : Nat, k ≤ m → B ^ k ≤ B ^ m := fun k m hkm =>
      pow_le_pow_right₀ hB1 hkm
    -- Split by which 2 factors are present
    by_cases ha2 : 2 ≤ a
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha2
      have hrem : |u| ^ a' * |w1| ^ c1 * |w2| ^ c2 ≤ B ^ (c1 + c2) := by
        rw [pow_add]
        have h12 : |u| ^ a' * |w1| ^ c1 ≤ 1 * B ^ c1 :=
          mul_le_mul (hpow_u a') (hpow_w1 c1) (pow_nonneg (abs_nonneg w1) _) zero_le_one
        have := mul_le_mul h12 (hpow_w2 c2) (pow_nonneg (abs_nonneg w2) _) (by positivity)
        linarith
      calc |u| ^ (2 + a') * |w1| ^ c1 * |w2| ^ c2
          = (|u| ^ a' * |w1| ^ c1 * |w2| ^ c2) * |u| ^ 2 := by ring
        _ ≤ B ^ (c1 + c2) * (2 * v + w1 ^ 2 + w2 ^ 2) :=
            mul_le_mul hrem hpair_uu (pow_nonneg (abs_nonneg u) _) (by positivity)
    · by_cases hc1_2 : 2 ≤ c1
      · obtain ⟨c1', rfl⟩ := Nat.exists_eq_add_of_le hc1_2
        have hrem : |u| ^ a * |w1| ^ c1' * |w2| ^ c2 ≤ B ^ (2 + c1' + c2) := by
          have h12 : |u| ^ a * |w1| ^ c1' ≤ 1 * B ^ c1' :=
            mul_le_mul (hpow_u a) (hpow_w1 c1') (pow_nonneg (abs_nonneg w1) _) zero_le_one
          have h123 : |u| ^ a * |w1| ^ c1' * |w2| ^ c2 ≤ B ^ (c1' + c2) := by
            rw [pow_add]
            have := mul_le_mul h12 (hpow_w2 c2) (pow_nonneg (abs_nonneg w2) _) (by positivity)
            linarith
          exact le_trans h123 (hB_pow_mono (c1' + c2) (2 + c1' + c2) (by omega))
        calc |u| ^ a * |w1| ^ (2 + c1') * |w2| ^ c2
            = (|u| ^ a * |w1| ^ c1' * |w2| ^ c2) * |w1| ^ 2 := by ring
          _ ≤ B ^ (2 + c1' + c2) * (2 * v + w1 ^ 2 + w2 ^ 2) :=
              mul_le_mul hrem hpair_w1w1 (pow_nonneg (abs_nonneg w1) _) (by positivity)
      · by_cases hc2_2 : 2 ≤ c2
        · obtain ⟨c2', rfl⟩ := Nat.exists_eq_add_of_le hc2_2
          have hrem : |u| ^ a * |w1| ^ c1 * |w2| ^ c2' ≤ B ^ (c1 + (2 + c2')) := by
            have h12 : |u| ^ a * |w1| ^ c1 ≤ 1 * B ^ c1 :=
              mul_le_mul (hpow_u a) (hpow_w1 c1) (pow_nonneg (abs_nonneg w1) _) zero_le_one
            have h123 : |u| ^ a * |w1| ^ c1 * |w2| ^ c2' ≤ B ^ (c1 + c2') := by
              rw [pow_add]
              have := mul_le_mul h12 (hpow_w2 c2') (pow_nonneg (abs_nonneg w2) _) (by positivity)
              linarith
            exact le_trans h123 (hB_pow_mono (c1 + c2') (c1 + (2 + c2')) (by omega))
          calc |u| ^ a * |w1| ^ c1 * |w2| ^ (2 + c2')
              = (|u| ^ a * |w1| ^ c1 * |w2| ^ c2') * |w2| ^ 2 := by ring
            _ ≤ B ^ (c1 + (2 + c2')) * (2 * v + w1 ^ 2 + w2 ^ 2) :=
                mul_le_mul hrem hpair_w2w2 (pow_nonneg (abs_nonneg w2) _) (by positivity)
        · -- Now a ≤ 1, c1 ≤ 1, c2 ≤ 1, and a + c1 + c2 ≥ 2!
          have ha_le : a ≤ 1 := by omega
          have hc1_le : c1 ≤ 1 := by omega
          have hc2_le : c2 ≤ 1 := by omega
          have hB2 : (1 : ℝ) ≤ B ^ (1 + 1) := one_le_pow₀ hB1
          have hBleB2 : B ≤ B ^ (1 + 1) := by
            have := hB_pow_mono 1 (1 + 1) (by omega)
            simpa using this
          interval_cases a <;> interval_cases c1 <;> interval_cases c2
          all_goals try omega
          · simp only [pow_zero, pow_one, one_mul]
            exact le_trans hpair_w1w2 (le_mul_of_one_le_left hrho0 hB2)
          · simp only [pow_zero, pow_one, mul_one, zero_add]
            exact le_trans hpair_uw2 (le_mul_of_one_le_left hrho0 hB1)
          · simp only [pow_zero, pow_one, mul_one, add_zero]
            exact le_trans hpair_uw1 (le_mul_of_one_le_left hrho0 hB1)
          · simp only [pow_one]
            have h1 : |u| * |w1| * |w2| ≤ (2 * v + w1 ^ 2 + w2 ^ 2) * B :=
              mul_le_mul hpair_uw1 hw2B (abs_nonneg w2) hrho0
            have h2 : (2 * v + w1 ^ 2 + w2 ^ 2) * B ≤ (2 * v + w1 ^ 2 + w2 ^ 2) * B ^ (1 + 1) :=
              mul_le_mul_of_nonneg_left hBleB2 hrho0
            linarith

private lemma polyUpperBoundRho_foldl_aux (p : Poly) (BW acc : Nat) {u v w1 w2 : ℝ}
    (hcirc : u ^ 2 + v ^ 2 = 2 * v) (hw1 : |w1| ≤ (BW : ℝ)) (hw2 : |w2| ≤ (BW : ℝ))
    (hord : polyOrderGe2 p = true) :
    evalPoly p u v w1 w2 + (acc : ℝ) * (2 * v + w1 ^ 2 + w2 ^ 2) ≤
    ((p.foldl (fun a tc => Nat.add a (Nat.mul tc.2.absNat (monoUpperCoeff tc.1 BW))) acc : Nat) : ℝ) *
      (2 * v + w1 ^ 2 + w2 ^ 2) := by
  induction p generalizing acc with
  | nil => simp [evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyOrderGe2, List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hord
    simp only [List.foldl_cons, evalPoly]
    have hstep : c.toReal * evalMono m u v w1 w2 ≤
        ((Nat.mul c.absNat (monoUpperCoeff m BW) : Nat) : ℝ) * (2 * v + w1 ^ 2 + w2 ^ 2) := by
      rcases hord.1 with hz | hm
      · rw [SNat.toReal_eq_zero_of_isZero hz, zero_mul]
        have hrho0 : 0 ≤ 2 * v + w1 ^ 2 + w2 ^ 2 := by
          rcases circle_bounds hcirc with ⟨hv0, _, _, _⟩
          nlinarith [sq_nonneg w1, sq_nonneg w2]
        positivity
      · have hc := SNat.abs_toReal_le c
        have hmon := evalMono_abs_le_rho m BW hcirc hw1 hw2 hm
        have h1 : c.toReal * evalMono m u v w1 w2 ≤ |c.toReal * evalMono m u v w1 w2| := le_abs_self _
        rw [abs_mul] at h1
        have h2 : |c.toReal| * |evalMono m u v w1 w2| ≤
            (c.absNat : ℝ) * ((monoUpperCoeff m BW : ℝ) * (2 * v + w1 ^ 2 + w2 ^ 2)) :=
          mul_le_mul hc hmon (abs_nonneg _) (Nat.cast_nonneg _)
        simp only [Nat.mul_eq, Nat.cast_mul]
        linarith
    have hih := ih (Nat.add acc (Nat.mul c.absNat (monoUpperCoeff m BW))) hord.2
    have hcast : ((Nat.add acc (Nat.mul c.absNat (monoUpperCoeff m BW)) : Nat) : ℝ) =
        (acc : ℝ) + ((Nat.mul c.absNat (monoUpperCoeff m BW) : Nat) : ℝ) := by
      simp [Nat.add_eq]
    rw [hcast] at hih
    linarith

/-- Quantitative upper bound `evalPoly p u v w1 w2 ≤ K * (2v + w1² + w2²)` on `{|w1|, |w2| ≤ BW}`. -/
theorem evalPoly_le_upperBoundRho (p : Poly) (BW : Nat) {u v w1 w2 : ℝ}
    (hcirc : u ^ 2 + v ^ 2 = 2 * v) (hw1 : |w1| ≤ (BW : ℝ)) (hw2 : |w2| ≤ (BW : ℝ))
    (hord : polyOrderGe2 p = true) :
    evalPoly p u v w1 w2 ≤ (polyUpperBoundRho p BW : ℝ) * (2 * v + w1 ^ 2 + w2 ^ 2) := by
  have h := polyUpperBoundRho_foldl_aux p BW 0 hcirc hw1 hw2 hord
  simpa [polyUpperBoundRho] using h

end GFMGrid
