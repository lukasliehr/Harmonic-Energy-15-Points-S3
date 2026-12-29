module

public import HE.FourPointCore

/-!
# The order of the monomials: the checker

A polynomial in the six inner products is evaluated at `t_p = X ^ e_p` for one large number `X`. The exponent `m` then belongs to the
slot `∑ m_p e_p`, and several exponents share a slot. A list of lines, one for every orbit of exponents under the permutations of
the four points, says in which order the coefficients can be bounded: the line names a slot that no line before it uses, and
a number `a`; the sum of the absolute values of the coefficients of the orbit is at most `a` times the largest slot sum.

This is a file without Mathlib. `run1` and `run2` check the list, `cover` checks that no orbit is missing.
-/

@[expose] public section

namespace HE.FP

/-- Six numbers, one for every pair of the four points, in the order `01, 02, 03, 12, 13, 23`. -/
structure E6 where
  /-- pair `01` -/
  x0 : Nat
  /-- pair `02` -/
  x1 : Nat
  /-- pair `03` -/
  x2 : Nat
  /-- pair `12` -/
  x3 : Nat
  /-- pair `13` -/
  x4 : Nat
  /-- pair `23` -/
  x5 : Nat

/-- The number of a pair; `0` for equal points. -/
def E6.at (e : E6) (i j : Fin 4) : Nat :=
  match i, j with
  | 0, 1 => e.x0
  | 1, 0 => e.x0
  | 0, 2 => e.x1
  | 2, 0 => e.x1
  | 0, 3 => e.x2
  | 3, 0 => e.x2
  | 1, 2 => e.x3
  | 2, 1 => e.x3
  | 1, 3 => e.x4
  | 3, 1 => e.x4
  | 2, 3 => e.x5
  | 3, 2 => e.x5
  | _, _ => 0

/-- The six numbers after a permutation of the points. -/
def E6.perm (e : E6) (σ : Fin 4 → Fin 4) : E6 :=
  ⟨e.at (σ 0) (σ 1), e.at (σ 0) (σ 2), e.at (σ 0) (σ 3), e.at (σ 1) (σ 2), e.at (σ 1) (σ 3), e.at (σ 2) (σ 3)⟩

/-- The slot of the exponent `m`. -/
def E6.dot (m e : E6) : Nat :=
  match m, e with
  | ⟨a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, b2, b3, b4, b5⟩ =>
    Nat.add (Nat.mul a0 b0) (Nat.add (Nat.mul a1 b1) (Nat.add (Nat.mul a2 b2)
      (Nat.add (Nat.mul a3 b3) (Nat.add (Nat.mul a4 b4) (Nat.mul a5 b5)))))

/-- A line of the list. -/
structure Ln where
  /-- the exponent -/
  m : E6
  /-- the slot -/
  w : Nat
  /-- the bound -/
  a : Nat

/-- The images of the weights. -/
def imgs (e : E6) : List E6 := S4.map e.perm

/-- The slots of the orbit as the ones of a binary number. -/
def bits (m : E6) : List E6 → Nat → Nat
  | [], u => u
  | e :: E, u => bits m E (Nat.lor u (Nat.pow 2 (m.dot e)))

/-- No line uses the slot of a later line. -/
def run1 (E : List E6) : List Ln → Nat → Option Nat
  | [], u => some u
  | l :: L, u => bif Nat.testBit u l.w then none else run1 E L (bits l.m E u)

/-- The sum of `2 ^ (h * slot)` over the orbit. -/
def orb (h : Nat) (m : E6) : List E6 → Nat → Nat
  | [], u => u
  | e :: E, u => orb h m E (Nat.add u (Nat.pow 2 (Nat.mul h (m.dot e))))

/-- The bounds; the list is read backwards, `S` contains the sums of the bounds of the lines that were read. -/
def run2 (h : Nat) (E : List E6) : List Ln → Nat → Option Nat
  | [], S => some S
  | l :: L, S => bif Nat.ble (Nat.add 24 (Nat.mod (Nat.shiftRight S (Nat.mul h l.w)) (Nat.pow 2 h)))
        (Nat.mul l.a (Nat.mod (Nat.shiftRight (orb h l.m E 0) (Nat.mul h l.w)) (Nat.pow 2 h))) then
      run2 h E L (Nat.add S (Nat.mul l.a (orb h l.m E 0))) else none

/-- The sum of the bounds. -/
def suma : List Ln → Nat → Nat
  | [], s => s
  | l :: L, s => suma L (s + l.a)

/-- The number of an exponent. -/
def code (r : Nat) (m : E6) : Nat :=
  match m with
  | ⟨a0, a1, a2, a3, a4, a5⟩ =>
    Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul a0 r) a1) r) a2) r) a3) r) a4) r) a5

/-- All entries after the first are below `r`. -/
def small (r : Nat) (m : E6) : Bool :=
  match m with
  | ⟨_, a1, a2, a3, a4, a5⟩ => Nat.blt a1 r && (Nat.blt a2 r && (Nat.blt a3 r && (Nat.blt a4 r && Nat.blt a5 r)))

/-- The numbers of the exponents of all lines as the ones of a binary number, provided that all exponents are small. -/
def codes (r : Nat) : List Ln → Nat → Option Nat
  | [], u => some u
  | l :: L, u => bif small r l.m then codes r L (Nat.lor u (Nat.pow 2 (code r l.m))) else none

/-- The exponent `m` is small and its number is in `u`. -/
def look (r u : Nat) (m : E6) : Bool := small r m && Nat.testBit u (code r m)

/-- `p i` for all `i ≤ n`. -/
def allLe : Nat → (Nat → Bool) → Bool
  | 0, p => p 0
  | n + 1, p => p (n + 1) && allLe n p

/-- Every exponent of degree at most `D` whose first entry is the largest and whose second entry is the largest of the next four
is found in `u`, or another exponent of its orbit is found. -/
def cover (D r u : Nat) : Bool :=
  allLe D fun a0 => allLe (min a0 (D - a0)) fun a1 => allLe (min a1 (D - a0 - a1)) fun a2 =>
    allLe (min a1 (D - a0 - a1 - a2)) fun a3 => allLe (min a1 (D - a0 - a1 - a2 - a3)) fun a4 =>
      allLe (min a0 (D - a0 - a1 - a2 - a3 - a4)) fun a5 => look r u ⟨a0, a1, a2, a3, a4, a5⟩ || S4.any fun σ => look r u (E6.perm ⟨a0, a1, a2, a3, a4, a5⟩ σ)

/-- The complete check of a list for the degree `D`; `A` is the sum of the bounds. -/
def orderOk (D r h : Nat) (e : E6) (L : List Ln) (A : Nat) : Bool :=
  (run1 (imgs e) L 0).isSome && (run2 h (imgs e) L.reverse 0).isSome && Nat.beq (suma L 0) A && Nat.blt (24 * A) (2 ^ h) &&
    (match codes r L 0 with
      | some u => cover D r u
      | none => false)

end HE.FP
