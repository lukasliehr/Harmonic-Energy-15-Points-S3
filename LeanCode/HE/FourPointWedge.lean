module

public import HE.FourPointCore

/-!
# The kernels of the wedge blocks: the definition

For two pairs of points `(y, z)` and `(u, v)` with the table `t` of the inner products let `ℓ = (yu, yv, zu, zv)`, `S = yz`, `T = uv`,
`F = ℓ₀ ℓ₃ + S T - ℓ₁ ℓ₂`, `G = ℓ₁ ℓ₂ + S T - ℓ₀ ℓ₃`, and let `Δ` be the determinant of the table. The numbers `V_β`, `β ∈ ℕ⁴`, are the
coefficients of the series `1 / (1 - 2 ∑ ℓ_i s_i + ∑ g_ij s_i s_j)` with `g_ii = 1`, `g_01 = g_23 = T`, `g_02 = g_13 = S`, `g_03 = F + E`,
`g_12 = G - E`, `E² = Δ`. They are pairs `(r, s)`, which stand for `r + s E`. The kernel `wK n m a b` is a sum of multiples of the first
components of the `V_β` with `|β| = n + 2 m`.

This is a file without Mathlib. It is read with every type with addition, multiplication, subtraction and the integers.
-/

@[expose] public section

namespace HE.FP

section generic

variable {A : Type} [Add A] [Mul A] [Sub A] [IntCast A]

/-- A family of pairs with four indices. -/
abbrev Fam (A : Type) := Nat → Nat → Nat → Nat → A × A

/-- The pair `0`. -/
def zP : A × A := (((0 : Int) : A), ((0 : Int) : A))

/-- The shifts. -/
def sh0 (f : Fam A) : Fam A := fun a b c d => match a with | 0 => zP | a + 1 => f a b c d
def sh1 (f : Fam A) : Fam A := fun a b c d => match b with | 0 => zP | b + 1 => f a b c d
def sh2 (f : Fam A) : Fam A := fun a b c d => match c with | 0 => zP | c + 1 => f a b c d
def sh3 (f : Fam A) : Fam A := fun a b c d => match d with | 0 => zP | d + 1 => f a b c d

/-- The numbers of a table that enter the recursion. -/
structure Wd (A : Type) where
  /-- `ℓ₀` -/
  l0 : A
  /-- `ℓ₁` -/
  l1 : A
  /-- `ℓ₂` -/
  l2 : A
  /-- `ℓ₃` -/
  l3 : A
  /-- `S` -/
  S : A
  /-- `T` -/
  T : A
  /-- `F` -/
  F : A
  /-- `G` -/
  G : A
  /-- `Δ` -/
  D : A

/-- The determinant of a symmetric table with the diagonal `1`. -/
def gdet (s a b c d t : A) : A :=
  ((1 : Int) : A) - s * s - t * t - a * a - b * b - c * c - d * d + s * s * (t * t) + a * a * (d * d) + b * b * (c * c)
    + ((2 : Int) : A) * (s * (a * c) + s * (b * d) + t * (a * b) + t * (c * d))
    - ((2 : Int) : A) * (s * t * (a * d) + s * t * (b * c) + a * d * (b * c))

/-- The numbers of a table. -/
def wd (t : Tb A) : Wd A where
  l0 := t 0 2
  l1 := t 0 3
  l2 := t 1 2
  l3 := t 1 3
  S := t 0 1
  T := t 2 3
  F := t 0 2 * t 1 3 + t 0 1 * t 2 3 - t 0 3 * t 1 2
  G := t 0 3 * t 1 2 + t 0 1 * t 2 3 - t 0 2 * t 1 3
  D := gdet (t 0 1) (t 0 2) (t 0 3) (t 1 2) (t 1 3) (t 2 3)

/-- One step, from the values `p0, …, p3` of the first shifts and the values of the second shifts. -/
def wst (w : Wd A) (p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 : A × A) : A × A :=
  (((2 : Int) : A) * (w.l0 * p0.1 + w.l1 * p1.1 + w.l2 * p2.1 + w.l3 * p3.1) - (q00.1 + q11.1 + q22.1 + q33.1)
      - ((2 : Int) : A) * (w.T * (q01.1 + q23.1) + w.S * (q02.1 + q13.1) + w.F * q03.1 + w.G * q12.1 + w.D * (q03.2 - q12.2)),
    ((2 : Int) : A) * (w.l0 * p0.2 + w.l1 * p1.2 + w.l2 * p2.2 + w.l3 * p3.2) - (q00.2 + q11.2 + q22.2 + q33.2)
      - ((2 : Int) : A) * (w.T * (q01.2 + q23.2) + w.S * (q02.2 + q13.2) + w.F * q03.2 + w.G * q12.2 + (q03.1 - q12.1)))

/-- One step for the families. -/
def wstep (w : Wd A) (f g : Fam A) : Fam A := fun a b c d =>
  wst w (sh0 f a b c d) (sh1 f a b c d) (sh2 f a b c d) (sh3 f a b c d) (sh0 (sh0 g) a b c d) (sh1 (sh1 g) a b c d) (sh2 (sh2 g) a b c d)
    (sh3 (sh3 g) a b c d) (sh0 (sh1 g) a b c d) (sh2 (sh3 g) a b c d) (sh0 (sh2 g) a b c d) (sh1 (sh3 g) a b c d) (sh0 (sh3 g) a b c d)
    (sh1 (sh2 g) a b c d)

/-- The family for the degree `0`. -/
def wV0 : Fam A := fun a b c d => match a, b, c, d with | 0, 0, 0, 0 => (((1 : Int) : A), ((0 : Int) : A)) | _, _, _, _ => zP

/-- The families `V_β` for two consecutive degrees. -/
def wV (w : Wd A) : Nat → Fam A × Fam A
  | 0 => (wV0, wstep w wV0 fun _ _ _ _ => zP)
  | k + 1 => ((wV w k).2, wstep w (wV w k).2 (wV w k).1)

/-- The factorial and the binomial coefficient. -/
def fct : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fct n

def chs : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chs n k + chs n (k + 1)

/-- The coefficient of `V_β` for `β = (n + i - a - b + m - j, b - i + j, a - i + j, i + m - j)`. -/
def wcf (n m a b i j : Nat) : Int :=
  if i ≤ a ∧ i ≤ b ∧ a + b ≤ n + i then
    (-1) ^ j * ((chs m j * (fct n / (fct i * (fct (a - i) * fct (b - i)) * fct (n + i - (a + b)))) *
      (fct (n + i - (a + b) + (m - j)) * (fct (b - i + j) * fct (a - i + j)) * fct (i + (m - j))) : Nat) : Int)
  else 0

/-- The part of the kernel for one order of the points. -/
def wX (n m a b : Nat) (t : Tb A) : A :=
  sumA ((List.range (n + 1)).map fun i => sumA ((List.range (m + 1)).map fun j =>
    ((wcf n m a b i j : Int) : A) *
      ((wV (wd t) (n + 2 * m)).1 (n + i - (a + b) + (m - j)) (b - i + j) (a - i + j) (i + (m - j))).1))

/-- The kernel of a wedge block for the pairs `0, 1` and `2, 3`. -/
def wK (n m a b : Nat) (t : Tb A) : A :=
  wX n m a b t + wX n m a b (act t (mk4 1 0 2 3)) + (wX n m a b (act t (mk4 0 1 3 2)) + wX n m a b (act t (mk4 1 0 3 2)))

end generic

end HE.FP
