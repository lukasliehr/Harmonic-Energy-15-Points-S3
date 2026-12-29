module

public import CAP.PSD.Kernel
public import HE.FrameKernel

/-!
# The quadratic form of the local theorem: the checker (`Init` only)

The data are integers: approximations of the coordinates `X`, of the dual frame `Xh`, of the matrix `Ω` (by colours, and on the
diagonal by points), and the weights `b` (by colours). `hEnt` is the entry of the matrix of order `4 N` that belongs to the form

`½ ∑ Ω_ij ⟨v_i, v_j⟩ + ∑ b_ij (⟨x_i, v_j⟩ + ⟨x_j, v_i⟩)² + κ ∑_cd (G_cd - G_dc)² - λ |V|²`, `G = Xhᵀ V`.

`formOk` compares the upper triangle of this matrix with the packed data of the test for positive definite matrices.
-/

@[expose] public section

namespace HE.Form

open HE.Frame

/-- The integers of a form. -/
structure Data where
  N : Nat
  /-- the coordinates, scale `2 ^ sx` -/
  X : List (List Int)
  /-- the dual frame, scale `2 ^ sx` -/
  Xh : List (List Int)
  /-- half of the value of `Ω` for a colour, scale `2 ^ (2 sx + sb)` -/
  om : List Int
  /-- half of the diagonal of `Ω`, same scale -/
  omd : List Int
  /-- the weight of a colour, scale `2 ^ sb` -/
  b : List Int
  /-- the weight on the diagonal, scale `2 ^ sb` -/
  mu : Int
  /-- the weight of the antisymmetric part, scale `2 ^ sb` -/
  κ : Int
  /-- the lower bound, scale `2 ^ (2 sx + sb)` -/
  lam : Int

/-- The entry `(i, k)` of a matrix that is given by its rows. -/
def ent : List (List Int) → Nat → Nat → Int
  | [], _, _ => 0
  | r :: _, 0, k => nth r k
  | _ :: l, i + 1, k => ent l i k

/-- Half of the entry `(i, j)` of `Ω`. -/
def omE (D : Data) (P : Par) (i j : Nat) : Int :=
  match Nat.beq i j with | true => nth D.omd i | false => nth D.om (modelCol P i j)

/-- The weight of the pair `(i, j)`. -/
def bE (D : Data) (P : Par) (i j : Nat) : Int := match Nat.beq i j with | true => D.mu | false => nth D.b (modelCol P i j)

/-- `∑_{k < n} f k` -/
def sumBelow (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => Int.add (sumBelow f k) (f k)

/-- The entry for the coordinate `c` of the point `i` and the coordinate `d` of the point `j`. -/
def hEnt (D : Data) (P : Par) (i c j d : Nat) : Int :=
  Int.sub (Int.add (Int.add
    (match Nat.beq c d with
      | true => Int.add (omE D P i j) (Int.mul (Int.mul 2 D.κ) (sumBelow (fun e => Int.mul (ent D.Xh i e) (ent D.Xh j e)) 4))
      | false => 0)
    (Int.mul 2 (Int.mul (bE D P i j) (Int.mul (ent D.X j c) (ent D.X i d)))))
    (match Nat.beq i j with
      | true => Int.sub (Int.mul 2 (sumBelow (fun k => Int.mul (bE D P k i) (Int.mul (ent D.X k c) (ent D.X k d))) D.N))
        (match Nat.beq c d with | true => D.lam | false => 0)
      | false => 0))
    (Int.mul (Int.mul 2 D.κ) (Int.mul (ent D.Xh i d) (ent D.Xh j c)))

/-- The entry of the data of the test for positive definite matrices; the entries on the diagonal are halved there. -/
def dEnt (Q : CAP.PSD.Params) (rows p q : Nat) : Int :=
  Int.sub (Int.ofNat (CAP.slot Q.w rows (Nat.sub (Nat.add (Nat.mul p Q.n) q) (Nat.div (Nat.mul p (Nat.succ p)) 2))))
    (Int.ofNat (Nat.shiftLeft 1 (Nat.sub Q.a 1)))

/-- The comparison of one entry. -/
def entOk (D : Data) (P : Par) (Q : CAP.PSD.Params) (rows i c j d : Nat) : Bool :=
  match Nat.ble (Nat.add c (Nat.mul 4 i)) (Nat.add d (Nat.mul 4 j)) with
  | true => match Nat.beq i j && Nat.beq c d with
    | true => eqI (Int.mul 2 (dEnt Q rows (Nat.add c (Nat.mul 4 i)) (Nat.add d (Nat.mul 4 j)))) (hEnt D P i c j d)
    | false => eqI (dEnt Q rows (Nat.add c (Nat.mul 4 i)) (Nat.add d (Nat.mul 4 j))) (hEnt D P i c j d)
  | false => true

/-- The comparison for the coordinates of the point `i`. -/
def rowOk (D : Data) (P : Par) (Q : CAP.PSD.Params) (rows i : Nat) : Bool :=
  allBelow (fun j => allBelow (fun c => allBelow (fun d => entOk D P Q rows i c j d) 4) 4) D.N

def formOk (D : Data) (P : Par) (Q : CAP.PSD.Params) (rows : Nat) : Bool :=
  Nat.beq Q.n (Nat.mul D.N 4) && allBelow (rowOk D P Q rows) D.N

end HE.Form
