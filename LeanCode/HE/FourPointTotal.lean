module

public import HE.FourPointCore
public import HE.FourPointWedgeFast

/-!
# The four-point identity

`Cert` contains the numbers of a certificate, `total` is the difference of the two sides of the identity, read with an arbitrary type.
`bound` reads it with bounds for the coefficients and for the degree. This is a file without Mathlib.
-/

@[expose] public section

namespace HE.FP

/-- A wedge block of the second level: the kernels `wK n m a b / g`, given by their terms. -/
structure WB where
  /-- the degree of the symmetric part -/
  n : Nat
  /-- the power of the wedge product -/
  m : Nat
  /-- the common factor of the terms, which is left out -/
  g : Nat
  /-- the number of bits of a digit -/
  w : Nat
  /-- the number of powers of the inner product -/
  top : Nat
  /-- the terms for the indices `a, b` -/
  tm : List (List (List Tm))
  /-- the columns; a column has one packed polynomial for every index `a` -/
  cols : List (List Nat)

/-- The terms are the terms of the kernels, and the columns have the right length. -/
def WB.ok (B : WB) : Bool :=
  Nat.blt 0 B.g && (Nat.ble B.tm.length (B.n + 1) && (B.cols.all (fun c => Nat.beq c.length B.tm.length) &&
    decide ((B.tm.map fun row => row.map fun T => T.map fun x => (x.1 * (B.g : Int), x.2))
      = (List.range B.tm.length).map fun a => (List.range B.tm.length).map fun b => wTm B.n B.m a b)))

/-- A certificate for `N` points: the identity `tgt (t₀₁) - lam = pairs + second level + squares + determinant * squares + wedge blocks`. -/
structure Cert where
  /-- the number of points -/
  N : Nat
  /-- the coefficients of the target, the constant term first -/
  tgt : List Int
  /-- the constant -/
  lam : Int
  /-- the kernels around a pair -/
  pair : List PB
  /-- the kernels of the second level -/
  lev : List LB
  /-- the squares -/
  sq : List SB
  /-- the squares that are multiplied by the determinant of the inner products -/
  dsq : List SB
  /-- the wedge blocks -/
  wed : List WB

section generic

variable {A : Type} [Add A] [Mul A] [Sub A] [IntCast A]

/-- The sum of the terms, for the numbers `V_β` of degree `M`. -/
def kv (M : Nat) (T : List Tm) (t : Tb A) : A :=
  sumA (T.map fun x => (x.1 : A) * (bif Nat.ble (x.2.1 + x.2.2.1 + x.2.2.2) M then
    (wV (wd t) M).1 x.2.1 x.2.2.1 x.2.2.2 (M - (x.2.1 + x.2.2.1 + x.2.2.2)) else zP).1)

/-- The kernel of a wedge block for the pairs `0, 1` and `2, 3`. -/
def wedQ (B : WB) (t : Tb A) : A :=
  sumA (B.cols.map fun c =>
    ip (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 0 1)))))
      (B.tm.map fun row => ip (row.map fun T => kv (B.n + 2 * B.m) T t)
        (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 2 3)))))))

/-- The kernel with the shares of the pairs with a common point. -/
def wedP (N : Nat) (B : WB) (t : Tb A) : A :=
  ((((N - 3) * (N - 2) : Nat) : Int) : A) * wedQ B t
    + (((4 * (N - 2) : Nat) : Int) : A) * wedQ B (act t (mk4 0 1 0 2)) + ((2 : Int) : A) * wedQ B (act t (mk4 0 1 0 1))

/-- The determinant of the inner products. -/
def gd (t : Tb A) : A := gdet (t 0 1) (t 0 2) (t 0 3) (t 1 2) (t 1 3) (t 2 3)

/-- The difference of the two sides of the identity. -/
def total (C : Cert) (t : Tb A) : A :=
  pev C.tgt (t 0 1) - (C.lam : A) - sumA (C.pair.map fun B => pairP C.N B t) - sumA (C.lev.map fun B => levP C.N B t)
    - sumA (C.sq.map fun B => sqP B t) - gd t * sumA (C.dsq.map fun B => sqP B t) - sumA (C.wed.map fun B => wedP C.N B t)

end generic

/-! ## Bounds for the size and the degree -/

/-- A bound `n` for the sum of the absolute values of the coefficients of a polynomial and a bound `d` for its degree. -/
structure Bd where
  /-- the bound for the coefficients -/
  n : Nat
  /-- the bound for the degree -/
  d : Nat

instance : Add Bd := ⟨fun x y => ⟨x.n + y.n, max x.d y.d⟩⟩
instance : Sub Bd := ⟨fun x y => ⟨x.n + y.n, max x.d y.d⟩⟩
instance : Mul Bd := ⟨fun x y => ⟨x.n * y.n, bif Nat.beq (x.n * y.n) 0 then 0 else x.d + y.d⟩⟩
instance : IntCast Bd := ⟨fun z => ⟨z.natAbs, 0⟩⟩

/-- The bounds for the inner products. -/
def tbB : Tb Bd := fun i j => if i = j then ⟨1, 0⟩ else ⟨1, 1⟩

/-- The bounds for the difference of the two sides of the identity. -/
def bound (C : Cert) : Bd := total C tbB

end HE.FP
