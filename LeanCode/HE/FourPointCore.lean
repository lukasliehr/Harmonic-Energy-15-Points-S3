module

/-!
# The four-point identity: the polynomials

The bound for the energy of `N` points on the unit sphere of `ℝ⁴` comes from one polynomial identity in the six inner products
of four points. This file defines the parts of the identity for every type `A` with addition, multiplication, subtraction and
the integers: the same definitions are read with real numbers, with polynomials, with integers (this is what the kernel
computes) and with bounds for the size and the degree.

The four points are the numbers `0, 1, 2, 3`, and `t i j` is the inner product of the points `i` and `j`; `t i i = 1`. The
matrices of the certificate are stored by columns, a column is one natural number with digits of `w` bits, and a digit stands
for the integer `digit - 2 ^ (w - 1)`.

This is a file without Mathlib.
-/

@[expose] public section

namespace HE.FP

/-- A table with the inner products of four points. -/
abbrev Tb (A : Type) := Fin 4 → Fin 4 → A

/-- The table after the choice `σ 0, …, σ 3` of four points. -/
def act {A : Type} (t : Tb A) (σ : Fin 4 → Fin 4) : Tb A := fun i j => t (σ i) (σ j)

/-- The map `0 ↦ a, 1 ↦ b, 2 ↦ c, 3 ↦ d`. -/
def mk4 (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-! ## The data -/

/-- A block of the kernels around a pair: functions `(a^p h^q ± a^q h^p) s^r`, the exponent `m`, the weight. -/
structure PB where
  /-- the exponent of the Chebyshev kernel -/
  m : Nat
  /-- the sign `+` -/
  eps : Bool
  /-- the weight `1`, `1 - s²`, `1 + s`, `1 - s` -/
  wt : Nat
  /-- the number of bits of a digit -/
  w : Nat
  /-- the exponents `(p, q, r)` -/
  fn : List (Nat × Nat × Nat)
  /-- the columns; the column `j` begins with the function `j` -/
  cols : List Nat

/-- A block of the second level: the vectors `x₁ y + x₂ z`, in orbits of the exchange of `y` and `z`. -/
structure LB where
  /-- the degree -/
  n : Nat
  /-- the orbits of coefficients `(x₁, x₂)` -/
  orb : List (List (Int × Int))
  /-- the number of bits of a digit -/
  w : Nat
  /-- the number of powers of the inner product -/
  top : Nat
  /-- the columns; a column has one packed polynomial for every orbit -/
  cols : List (List Nat)

/-- A term `c t₀₁^a₀ t₀₂^a₁ t₀₃^a₂ t₁₂^a₃ t₁₃^a₄ t₂₃^a₅`. -/
structure Mo where
  /-- the coefficient -/
  c : Int
  /-- exponent of `t₀₁` -/
  a0 : Nat
  /-- exponent of `t₀₂` -/
  a1 : Nat
  /-- exponent of `t₀₃` -/
  a2 : Nat
  /-- exponent of `t₁₂` -/
  a3 : Nat
  /-- exponent of `t₁₃` -/
  a4 : Nat
  /-- exponent of `t₂₃` -/
  a5 : Nat

/-- A block of squares; the functions are the sums of a term over a group of permutations with a character. -/
structure SB where
  /-- the number of the group -/
  grp : Nat
  /-- the number of bits of a digit -/
  w : Nat
  /-- the functions -/
  fn : List (List Mo)
  /-- the columns; the column `j` begins with the function `j` -/
  cols : List Nat

/-! ## Groups of permutations -/

/-- The permutations of the four points. -/
def S4 : List (Fin 4 → Fin 4) :=
  [mk4 0 1 2 3, mk4 0 1 3 2, mk4 1 0 2 3, mk4 1 0 3 2, mk4 0 2 1 3, mk4 0 2 3 1, mk4 2 0 1 3, mk4 2 0 3 1,
   mk4 0 3 1 2, mk4 0 3 2 1, mk4 3 0 1 2, mk4 3 0 2 1, mk4 1 2 0 3, mk4 1 2 3 0, mk4 2 1 0 3, mk4 2 1 3 0,
   mk4 1 3 0 2, mk4 1 3 2 0, mk4 3 1 0 2, mk4 3 1 2 0, mk4 2 3 0 1, mk4 2 3 1 0, mk4 3 2 0 1, mk4 3 2 1 0]

/-- The groups with their characters: all permutations (`0`, and `1` with the sign), the symmetries of the square (`2`), and
the permutations of the first three points (`3`, and `4` with the sign). -/
def grp : Nat → List (Int × (Fin 4 → Fin 4))
  | 0 => S4.map fun σ => (1, σ)
  | 1 => [(1, mk4 0 1 2 3), (-1, mk4 0 1 3 2), (-1, mk4 1 0 2 3), (1, mk4 1 0 3 2), (-1, mk4 0 2 1 3), (1, mk4 0 2 3 1),
      (1, mk4 2 0 1 3), (-1, mk4 2 0 3 1), (1, mk4 0 3 1 2), (-1, mk4 0 3 2 1), (-1, mk4 3 0 1 2), (1, mk4 3 0 2 1),
      (1, mk4 1 2 0 3), (-1, mk4 1 2 3 0), (-1, mk4 2 1 0 3), (1, mk4 2 1 3 0), (-1, mk4 1 3 0 2), (1, mk4 1 3 2 0),
      (1, mk4 3 1 0 2), (-1, mk4 3 1 2 0), (1, mk4 2 3 0 1), (-1, mk4 2 3 1 0), (-1, mk4 3 2 0 1), (1, mk4 3 2 1 0)]
  | 2 => [(1, mk4 0 1 2 3), (1, mk4 0 2 1 3), (1, mk4 1 0 3 2), (1, mk4 1 3 0 2), (1, mk4 2 0 3 1), (1, mk4 2 3 0 1),
      (1, mk4 3 1 2 0), (1, mk4 3 2 1 0)]
  | 3 => [(1, mk4 0 1 2 3), (1, mk4 0 2 1 3), (1, mk4 1 0 2 3), (1, mk4 1 2 0 3), (1, mk4 2 0 1 3), (1, mk4 2 1 0 3)]
  | _ => [(1, mk4 0 1 2 3), (-1, mk4 0 2 1 3), (-1, mk4 1 0 2 3), (1, mk4 1 2 0 3), (1, mk4 2 0 1 3), (-1, mk4 2 1 0 3)]

/-- Representatives of the left cosets of these groups. -/
def reps : Nat → List (Fin 4 → Fin 4)
  | 0 => [mk4 0 1 2 3]
  | 1 => [mk4 0 1 2 3]
  | 2 => [mk4 0 1 2 3, mk4 0 1 3 2, mk4 0 2 3 1]
  | _ => [mk4 0 1 2 3, mk4 0 1 3 2, mk4 0 2 3 1, mk4 1 2 3 0]

/-! ## The polynomials -/

section generic

variable {A : Type} [Add A] [Mul A] [Sub A] [IntCast A]

/-- The sum of a list. -/
def sumA : List A → A
  | [] => ((0 : Int) : A)
  | x :: l => x + sumA l

/-- A power. -/
def pw (x : A) : Nat → A
  | 0 => ((1 : Int) : A)
  | n + 1 => x * pw x n

/-- The value of a polynomial with integer coefficients, the constant term first. -/
def pev : List Int → A → A
  | [], _ => ((0 : Int) : A)
  | c :: l, x => (c : A) + x * pev l x

/-- The linear combination of the list with the digits of a column. -/
def lcd (w : Nat) (off : Int) : List A → Nat → A
  | [], _ => ((0 : Int) : A)
  | x :: F, P => ((((P % 2 ^ w : Nat) : Int) - off : Int) : A) * x + lcd w off F (P >>> w)

/-- The sum over the columns of the products of two linear combinations; every column begins one function later. -/
def bil (w : Nat) (off : Int) : List A → List A → List Nat → A
  | _, _, [] => ((0 : Int) : A)
  | F, G, P :: Ps => lcd w off F P * lcd w off G P + bil w off F.tail G.tail Ps

/-- The number that a digit `0` stands for, without the sign. -/
def ofs (w : Nat) : Int := 2 ^ (w - 1)

/-! ### Kernels around a pair -/

/-- A function of a third point, with the inner products `a` and `h` with the two points of the pair. -/
def pfn (eps : Bool) (s a h : A) (f : Nat × Nat × Nat) : A :=
  pw s f.2.2 * (bif eps then pw a f.1 * pw h f.2.1 + pw a f.2.1 * pw h f.1 else pw a f.1 * pw h f.2.1 - pw a f.2.1 * pw h f.1)

/-- Two consecutive terms of `c₀ = 1, c₁ = c, c₍ₘ₊₂₎ = 2 c c₍ₘ₊₁₎ - r cₘ`. -/
def cheb (c r : A) : Nat → A × A
  | 0 => (((1 : Int) : A), c)
  | n + 1 => ((cheb c r n).2, ((2 : Int) : A) * c * (cheb c r n).2 - r * (cheb c r n).1)

/-- The weight. -/
def wt (s : A) : Nat → A
  | 0 => ((1 : Int) : A)
  | 1 => ((1 : Int) : A) - s * s
  | 2 => ((1 : Int) : A) + s
  | _ => ((1 : Int) : A) - s

/-- `1 - s²` times the inner product of the parts of the points `2` and `3` orthogonal to the pair. -/
def cc (s a u h v w : A) : A :=
  (((1 : Int) : A) - s * s) * w - a * u - h * v + s * (a * v + h * u)

/-- The same for the point `2` twice. -/
def rr (s a h : A) : A :=
  ((1 : Int) : A) - s * s - a * a - h * h + ((2 : Int) : A) * (s * (a * h))

/-- The kernels around the pair `0, 1`. -/
def pairP (N : Nat) (B : PB) (t : Tb A) : A :=
  wt (t 0 1) B.wt *
    ((((N - 3 : Nat) : Int) : A) * (cheb (cc (t 0 1) (t 0 2) (t 0 3) (t 1 2) (t 1 3) (t 2 3))
        (rr (t 0 1) (t 0 2) (t 1 2) * rr (t 0 1) (t 0 3) (t 1 3)) B.m).1 *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (t 0 1) (t 0 2) (t 1 2))) (B.fn.map (pfn B.eps (t 0 1) (t 0 3) (t 1 3))) B.cols
      + pw (rr (t 0 1) (t 0 2) (t 1 2)) B.m *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (t 0 1) (t 0 2) (t 1 2))) (B.fn.map (pfn B.eps (t 0 1) (t 0 2) (t 1 2))) B.cols)

/-! ### Kernels of the second level -/

/-- Two consecutive terms of `V₀ = 1, V₁ = l, V₍ₙ₊₂₎ = l V₍ₙ₊₁₎ - g Vₙ`. -/
def sV (l g : A) : Nat → A × A
  | 0 => (((1 : Int) : A), l)
  | n + 1 => ((sV l g n).2, l * (sV l g n).2 - g * (sV l g n).1)

/-- Twice the inner product of `x₁ p₀ + x₂ p₁` and `y₁ p₂ + y₂ p₃`. -/
def vl (x y : Int × Int) (t : Tb A) : A :=
  ((2 * x.1 * y.1 : Int) : A) * t 0 2 + ((2 * x.1 * y.2 : Int) : A) * t 0 3
    + (((2 * x.2 * y.1 : Int) : A) * t 1 2 + ((2 * x.2 * y.2 : Int) : A) * t 1 3)

/-- The squared length of `x₁ y + x₂ z`, if `s` is the inner product of `y` and `z`. -/
def vn (x : Int × Int) (s : A) : A :=
  ((x.1 * x.1 + x.2 * x.2 : Int) : A) + ((2 * x.1 * x.2 : Int) : A) * s

/-- The sum of the kernel over two orbits. -/
def entry (n : Nat) (t : Tb A) (O P : List (Int × Int)) : A :=
  sumA (O.map fun x => sumA (P.map fun y => (sV (vl x y t) (vn x (t 0 1) * vn y (t 2 3)) n).1))

/-- The sum of the products of two lists. -/
def ip : List A → List A → A
  | x :: l, y :: m => x * y + ip l m
  | _, _ => ((0 : Int) : A)

/-- The kernel of the second level for the pairs `0, 1` and `2, 3`. -/
def levQ (B : LB) (t : Tb A) : A :=
  sumA (B.cols.map fun c =>
    ip (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 0 1)))))
      (B.orb.map fun O => ip (B.orb.map (entry B.n t O)) (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 2 3)))))))

/-- The kernel with the shares of the pairs with a common point. -/
def levP (N : Nat) (B : LB) (t : Tb A) : A :=
  ((((N - 3) * (N - 2) : Nat) : Int) : A) * levQ B t
    + (((4 * (N - 2) : Nat) : Int) : A) * levQ B (act t (mk4 0 1 0 2)) + ((2 : Int) : A) * levQ B (act t (mk4 0 1 0 1))

/-! ### Squares -/

/-- The value of a term. -/
def mono (t : Tb A) (m : Mo) : A :=
  (m.c : A) * (pw (t 0 1) m.a0 * (pw (t 0 2) m.a1 * (pw (t 0 3) m.a2 * (pw (t 1 2) m.a3 * (pw (t 1 3) m.a4 * pw (t 2 3) m.a5)))))

/-- The sum of the terms over a group with a character. -/
def sfn (H : List (Int × (Fin 4 → Fin 4))) (t : Tb A) (f : List Mo) : A :=
  sumA (H.map fun h => (h.1 : A) * sumA (f.map (mono (act t h.2))))

/-- A block of squares. -/
def sqP (B : SB) (t : Tb A) : A :=
  bil B.w (ofs B.w) (B.fn.map (sfn (grp B.grp) t)) (B.fn.map (sfn (grp B.grp) t)) B.cols

/-! ### The identity -/

/-- The sum over all permutations of the four points. -/
def symm (F : Tb A → A) (t : Tb A) : A := sumA (S4.map fun σ => F (act t σ))

end generic

end HE.FP
