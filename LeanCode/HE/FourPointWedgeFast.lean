module

public import HE.FourPointWedge

/-!
# The kernels of the wedge blocks: the fast evaluation

`gTab M` is the list of the levels `0, …, M`; a level contains the values `V_β` with `|β| = k` as nested lists with the indices `β₀, β₁, β₂`.
Every value is computed once from the two levels before, and the lists are read from the left to the right. `wTab` is the table of the pairs,
`wTab0` the table of the first components for the case `Δ = 0`. `wTm n m a b` is the list of the terms of `wK n m a b`, for all four orders of
the points and one table; `wKf` is its value.

This is a file without Mathlib.
-/

@[expose] public section

namespace HE.FP

/-! ## The table -/

section table

variable {P : Type}

/-- A level: nested lists. -/
abbrev Lv (P : Type) := List (List (List P))

/-- The first element. -/
def hdz (z : P) : List P → P
  | [] => z
  | x :: _ => x

/-- The step from the values of the shifts, see `wst`. -/
abbrev Stp (P : Type) := P → P → P → P → P → P → P → P → P → P → P → P → P → P → P

/-- A row. The lists are the rows of the shifts, `p, q₂, q₁, a, b` are the values before the first elements of `P2`, `Q`, `Q`, `Q0`, `Q1`. -/
def gRow (z : P) (st : Stp P) : Nat → List P → List P → List P → List P → List P → List P → List P → List P → List P → P → P → P → P → P → List P
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => []
  | n + 1, P0, P1, P2, Q00, Q11, Q, Q01, Q0, Q1, p, q2, q1, a, b =>
    st (hdz z P0) (hdz z P1) p (hdz z P2) (hdz z Q00) (hdz z Q11) q2 (hdz z Q) (hdz z Q01) q1 a (hdz z Q1) (hdz z Q0) b ::
      gRow z st n P0.tail P1.tail P2.tail Q00.tail Q11.tail Q.tail Q01.tail Q0.tail Q1.tail (hdz z P2) q1 (hdz z Q) (hdz z Q0) (hdz z Q1)

/-- An element of a list, `[]` outside. -/
def nth {α : Type} : List (List α) → Nat → List α
  | [], _ => []
  | x :: _, 0 => x
  | _ :: l, n + 1 => nth l n

/-- A row of a level. -/
def gr (L : Lv P) (i j : Nat) : List P := nth (nth L i) j

/-- The rows of the shifts. -/
def grs (L : Lv P) : Nat → Nat → List P
  | 0, _ => []
  | i + 1, j => gr L i j
def grt (L : Lv P) : Nat → Nat → List P
  | _, 0 => []
  | i, j + 1 => gr L i j
def grss (L : Lv P) : Nat → Nat → List P
  | 0, _ => []
  | i + 1, j => grs L i j
def grst (L : Lv P) : Nat → Nat → List P
  | 0, _ => []
  | i + 1, j => grt L i j
def grtt (L : Lv P) : Nat → Nat → List P
  | _, 0 => []
  | i, j + 1 => grt L i j

/-- The level `k` from the level `k - 1` and the level `k - 2`. -/
def gLv (z : P) (st : Stp P) (k : Nat) (L K : Lv P) : Lv P :=
  (List.range (k + 1)).map fun i => (List.range (k + 1 - i)).map fun j =>
    gRow z st (k + 1 - i - j) (grs L i j) (grt L i j) (gr L i j) (grss K i j) (grtt K i j) (gr K i j) (grst K i j) (grs K i j) (grt K i j) z z z z z

/-- The levels from `k`, for the levels `k` and `k + 1`. -/
def gGo (z : P) (st : Stp P) : Nat → Nat → Lv P → Lv P → List (Lv P)
  | 0, _, _, _ => []
  | n + 1, k, K, L => K :: gGo z st n (k + 1) L (gLv z st (k + 2) L K)

/-- The levels `0, …, M`. -/
def gTab (z o : P) (st : Stp P) (M : Nat) : List (Lv P) := gGo z st (M + 1) 0 [[[o]]] (gLv z st 1 [[[o]]] [])

/-- An element of a level. -/
def g3 (z : P) (L : Lv P) (i j l : Nat) : P := (gr L i j).getD l z

end table

/-! ## The kernels -/

section generic

variable {A : Type} [Add A] [Mul A] [Sub A] [IntCast A]

/-- The levels of the pairs. -/
def wTab (M : Nat) (w : Wd A) : List (Lv (A × A)) := gTab zP (((1 : Int) : A), ((0 : Int) : A)) (wst w) M

/-- One step for the first components, if `Δ = 0`. -/
def wst0 (w : Wd A) : Stp A := fun p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 =>
  ((2 : Int) : A) * (w.l0 * p0 + w.l1 * p1 + w.l2 * p2 + w.l3 * p3) - (q00 + q11 + q22 + q33)
      - ((2 : Int) : A) * (w.T * (q01 + q23) + w.S * (q02 + q13) + w.F * q03 + w.G * q12)

/-- The levels of the first components, if `Δ = 0`. -/
def wTab0 (M : Nat) (w : Wd A) : List (Lv A) := gTab ((0 : Int) : A) ((1 : Int) : A) (wst0 w) M

/-- A term: the coefficient and `β₀, β₁, β₂`. -/
abbrev Tm := Int × Nat × Nat × Nat

/-- The sum of the terms, from a level of pairs. -/
def wKf (T : List Tm) (L : Lv (A × A)) : A := sumA (T.map fun x => (x.1 : A) * (g3 zP L x.2.1 x.2.2.1 x.2.2.2).1)

/-- The sum of the terms, from a level of first components. -/
def wKf0 (T : List Tm) (L : Lv A) : A := sumA (T.map fun x => (x.1 : A) * g3 ((0 : Int) : A) L x.2.1 x.2.2.1 x.2.2.2)

end generic

/-- Adds a term to a list of terms. -/
def insT (x : Tm) : List Tm → List Tm
  | [] => [x]
  | y :: l => if x.2 = y.2 then (x.1 + y.1, y.2) :: l else y :: insT x l

/-- The terms of `wX`. -/
def tmX (c : Int) (n m a b : Nat) : List Tm :=
  (List.range (n + 1)).flatMap fun i => (List.range (m + 1)).map fun j =>
    (c * wcf n m a b i j, n + i - (a + b) + (m - j), b - i + j, a - i + j)

/-- The terms of `wK`. -/
def wTm (n m a b : Nat) : List Tm :=
  ((((tmX 1 n m a b ++ tmX ((-1) ^ m) n m (n - a) b ++ tmX ((-1) ^ m) n m a (n - b) ++ tmX 1 n m (n - a) (n - b)).filter
    fun x => x.1 ≠ 0).foldr insT []).filter fun x => x.1 ≠ 0)

end HE.FP
