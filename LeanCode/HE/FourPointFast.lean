module

public import HE.FourPointOrder
public import HE.FourPointTotal

/-!
# The four-point identity: evaluation in the kernel

The six variables are powers of two, `t_p = 2 ^ (b * e_p)`. The linear combinations of the columns are computed with natural numbers, the few
products of the results with integers. `pairF`, `levF`, `sqF` are the values of the three kinds of blocks at one image of the point, and
`pairS`, `levS`, `sqS` the sums over all images; the symmetry of the blocks reduces `24` images to `6`, to `3 + 12 + 6`, and to the number
of the cosets.

This is a file without Mathlib.
-/

@[expose] public section

namespace HE.FP

/-- `p - n` plus the combination of the list with the digits of `P`; `M = 2 ^ w`. -/
def dot (w M : Nat) : List Int → Nat → Nat → Nat → Int
  | [], _, p, n => Int.subNatNat p n
  | x :: F, P, p, n =>
    match x with
    | .ofNat x => dot w M F (Nat.shiftRight P w) (Nat.add p (Nat.mul x (Nat.mod P M))) n
    | .negSucc x => dot w M F (Nat.shiftRight P w) p (Nat.add n (Nat.mul (Nat.succ x) (Nat.mod P M)))

/-- A power of two. -/
def pt (b e : Nat) : Int := .ofNat (Nat.pow 2 (Nat.mul b e))

/-- The value of a function of a third point. -/
def pfF (b : Nat) (eps : Bool) (s a h : Nat) (f : Nat × Nat × Nat) : Int :=
  match f with
  | (p, q, r) =>
    bif eps then .ofNat (Nat.add (Nat.pow 2 (Nat.mul b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul p a) (Nat.mul q h)))))
        (Nat.pow 2 (Nat.mul b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul q a) (Nat.mul p h))))))
    else Int.subNatNat (Nat.pow 2 (Nat.mul b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul p a) (Nat.mul q h)))))
        (Nat.pow 2 (Nat.mul b (Nat.add (Nat.mul r s) (Nat.add (Nat.mul q a) (Nat.mul p h)))))

/-- The three sums over the columns, for the lists `F` and `G` with the sums `S` and `T`. -/
def pcols (w M : Nat) (off : Int) : List Nat → List Int → List Int → Int → Int → Int → Int → Int → Int × Int × Int
  | [], _, _, _, _, x, y, z => (x, y, z)
  | P :: Ps, F, G, S, T, x, y, z =>
    pcols w M off Ps F.tail G.tail (S - F.headD 0) (T - G.headD 0)
      (x + (dot w M F P 0 0 - off * S) * (dot w M G P 0 0 - off * T))
      (y + (dot w M F P 0 0 - off * S) * (dot w M F P 0 0 - off * S))
      (z + (dot w M G P 0 0 - off * T) * (dot w M G P 0 0 - off * T))

/-- The kernels around the pair `0, 1`, summed over the four permutations that keep the pairs `0, 1` and `2, 3`. -/
def pairF (N b : Nat) (B : PB) (E : E6) : Int :=
  match pcols B.w (Nat.pow 2 B.w) (ofs B.w) B.cols (B.fn.map (pfF b B.eps E.x0 E.x1 E.x3)) (B.fn.map (pfF b B.eps E.x0 E.x2 E.x4))
    (sumA (B.fn.map (pfF b B.eps E.x0 E.x1 E.x3))) (sumA (B.fn.map (pfF b B.eps E.x0 E.x2 E.x4))) 0 0 0 with
  | (x, y, z) => 2 * (wt (pt b E.x0) B.wt *
      (2 * ((N - 3 : Nat) : Int) * (cheb (cc (pt b E.x0) (pt b E.x1) (pt b E.x2) (pt b E.x3) (pt b E.x4) (pt b E.x5))
          (rr (pt b E.x0) (pt b E.x1) (pt b E.x3) * rr (pt b E.x0) (pt b E.x2) (pt b E.x4)) B.m).1 * x
        + (pw (rr (pt b E.x0) (pt b E.x1) (pt b E.x3)) B.m * y + pw (rr (pt b E.x0) (pt b E.x2) (pt b E.x4)) B.m * z)))

/-- Representatives of the images of a pair kernel. -/
def rep6 : List (Fin 4 → Fin 4) := [mk4 0 1 2 3, mk4 0 2 1 3, mk4 0 3 1 2, mk4 1 2 0 3, mk4 1 3 0 2, mk4 2 3 0 1]

/-- The sum over all permutations. -/
def pairS (N b : Nat) (e : E6) (B : PB) : Int := sumA (rep6.map fun g => pairF N b B (e.perm g))

/-- The values of the packed polynomials of a column. -/
def polys (b w top e : Nat) (c : List Nat) : List Int :=
  c.map fun P => dot w (Nat.pow 2 w) ((List.range top).map fun k => pt b (Nat.mul e k)) P 0 0
    - ofs w * sumA ((List.range top).map fun k => pt b (Nat.mul e k))

/-- The table of the point `E`. -/
def Tab (b : Nat) (E : E6) : Tb Int := fun i j => pt b (E.at i j)

/-- The kernel of the second level. -/
def levF (b : Nat) (B : LB) (E : E6) : Int :=
  sumA (B.cols.map fun c =>
    ip (polys b B.w B.top E.x0 c) (B.orb.map fun O => ip (B.orb.map (entry B.n (Tab b E) O)) (polys b B.w B.top E.x5 c)))

/-- Representatives of the images of two disjoint pairs. -/
def rep3 : List (Fin 4 → Fin 4) := [mk4 0 1 2 3, mk4 0 2 1 3, mk4 0 3 1 2]

/-- Representatives of the images of two pairs with a common point. -/
def rep12 : List (Fin 4 → Fin 4) :=
  [mk4 0 1 2 3, mk4 0 1 3 2, mk4 0 2 3 1, mk4 1 0 2 3, mk4 1 0 3 2, mk4 1 2 3 0,
   mk4 2 0 1 3, mk4 2 0 3 1, mk4 2 1 3 0, mk4 3 0 1 2, mk4 3 0 2 1, mk4 3 1 2 0]

/-- The three sums over the images. -/
def levS3 (b : Nat) (e : E6) (B : LB) : Int := sumA (rep3.map fun g => levF b B (e.perm g))
/-- The sum over the images with a common point. -/
def levS12 (b : Nat) (e : E6) (B : LB) : Int := sumA (rep12.map fun g => levF b B (e.perm (g ∘ mk4 0 1 0 2)))
/-- The sum over the images with the same pair. -/
def levS6 (b : Nat) (e : E6) (B : LB) : Int := sumA (rep6.map fun g => levF b B (e.perm (g ∘ mk4 0 1 0 1)))

/-- The sum over all permutations. -/
def levS (N b : Nat) (e : E6) (B : LB) : Int :=
  8 * (((N - 3) * (N - 2) : Nat) : Int) * levS3 b e B + 2 * ((4 * (N - 2) : Nat) : Int) * levS12 b e B + 4 * 2 * levS6 b e B

/-- The slot of a term. -/
def Mo.dot (m : Mo) (e : E6) : Nat :=
  match m, e with
  | ⟨_, a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, b2, b3, b4, b5⟩ =>
    Nat.add (Nat.mul a0 b0) (Nat.add (Nat.mul a1 b1) (Nat.add (Nat.mul a2 b2)
      (Nat.add (Nat.mul a3 b3) (Nat.add (Nat.mul a4 b4) (Nat.mul a5 b5)))))

/-- The sum of a term over a group, without the coefficient. -/
def orbF (b : Nat) (m : Mo) : List (Bool × E6) → Nat → Nat → Int
  | [], p, n => Int.subNatNat p n
  | (c, E) :: H, p, n =>
    match c with
    | true => orbF b m H (Nat.add p (Nat.pow 2 (Nat.mul b (m.dot E)))) n
    | false => orbF b m H p (Nat.add n (Nat.pow 2 (Nat.mul b (m.dot E))))

/-- The images of the weights under a group with the signs. -/
def grpF (k : Nat) (e : E6) (g : Fin 4 → Fin 4) : List (Bool × E6) := (grp k).map fun h => (h.1 == 1, e.perm (g ∘ h.2))

/-- The sum of the squares of the columns, for the list `F` with the sum `S`. -/
def scols (w M : Nat) (off : Int) : List Nat → List Int → Int → Int → Int
  | [], _, _, x => x
  | P :: Ps, F, S, x => scols w M off Ps F.tail (S - F.headD 0) (x + (dot w M F P 0 0 - off * S) * (dot w M F P 0 0 - off * S))

/-- The values of the functions of a block of squares. -/
def sfnF (b : Nat) (e : E6) (B : SB) (g : Fin 4 → Fin 4) : List Int :=
  B.fn.map fun f => sumA (f.map fun m => m.c * orbF b m (grpF B.grp e g) 0 0)

/-- A block of squares at one image. -/
def sqF (b : Nat) (e : E6) (B : SB) (g : Fin 4 → Fin 4) : Int :=
  scols B.w (Nat.pow 2 B.w) (ofs B.w) B.cols (sfnF b e B g) (sumA (sfnF b e B g)) 0

/-- The sum over all permutations. -/
def sqS (b : Nat) (e : E6) (B : SB) : Int := (((grp B.grp).length : Nat) : Int) * sumA ((reps B.grp).map (sqF b e B))

/-- The sum of the target over all permutations. -/
def tgtS (b : Nat) (e : E6) (tgt : List Int) : Int := 4 * sumA (rep6.map fun g => pev tgt (pt b (e.perm g).x0))

/-- A wedge block, summed over all permutations. -/
def wedS (N b : Nat) (e : E6) (B : WB) : Int := symm (wedP N B) (Tab b e)

/-- The value of the identity, summed over all permutations. -/
def value (b : Nat) (e : E6) (C : Cert) : Int :=
  tgtS b e C.tgt - 24 * C.lam - sumA (C.pair.map (pairS C.N b e)) - sumA (C.lev.map (levS C.N b e)) - sumA (C.sq.map (sqS b e))
    - gd (Tab b e) * sumA (C.dsq.map (sqS b e)) - sumA (C.wed.map (wedS C.N b e))

/-! ## Checks of the value in parts -/

/-- All `2 ^ k` digits of `T` to the base `2 ^ b` are at most `d`. -/
def digB (b d : Nat) : Nat → Nat → Bool
  | 0, T => Nat.ble T d
  | k + 1, T => digB b d k (Nat.mod T (Nat.pow 2 (Nat.mul b (Nat.pow 2 k)))) &&
      digB b d k (Nat.shiftRight T (Nat.mul b (Nat.pow 2 k)))

/-- All digits of the integer `v`, to the base `2 ^ b`, are between `-δ` and `δ`. -/
def digI (b δ k : Nat) (v : Int) : Bool :=
  match v + (δ : Int) * (((2 ^ b) ^ 2 ^ k - 1) / (2 ^ b - 1) : Nat) with
  | .ofNat T => digB b (2 * δ) k T
  | .negSucc _ => false

/-- Compares an integer with a sign and an absolute value. -/
def isInt (x : Int) (neg : Bool) (n : Nat) : Bool :=
  match x with
  | .ofNat m => bif neg then false else Nat.beq m n
  | .negSucc m => bif neg then Nat.beq (m + 1) n else false

/-- The integer with a sign and an absolute value. -/
def mkInt (neg : Bool) (n : Nat) : Int := bif neg then Int.negOfNat n else Int.ofNat n

theorem isInt_eq {x : Int} : ∀ {neg : Bool} {n : Nat}, isInt x neg n = true → x = mkInt neg n := by
  intro neg n h
  cases x with
  | ofNat m => cases neg with
    | true => cases h
    | false => rw [show m = n from Nat.eq_of_beq_eq_true h]; rfl
  | negSucc m => cases neg with
    | true => rw [← show m + 1 = n from Nat.eq_of_beq_eq_true h]; rfl
    | false => cases h

theorem sumA_append (l m : List Int) : sumA (l ++ m) = sumA l + sumA m := by
  induction l with
  | nil => exact (Int.zero_add _).symm
  | cons a l ih => change a + sumA (l ++ m) = a + sumA l + sumA m; rw [ih, Int.add_assoc]

theorem sumA_map_append {α : Type} (f : α → Int) (l m : List α) {x y : Int} (h1 : sumA (l.map f) = x) (h2 : sumA (m.map f) = y) :
    sumA ((l ++ m).map f) = x + y := by
  rw [List.map_append, sumA_append, h1, h2]

theorem value_split {b : Nat} {e : E6} {C : Cert} {x y z u v : Int} (h1 : sumA (C.pair.map (pairS C.N b e)) = x)
    (h2 : sumA (C.lev.map (levS C.N b e)) = y) (h3 : sumA (C.sq.map (sqS b e)) = z) (h4 : sumA (C.dsq.map (sqS b e)) = u)
    (h5 : sumA (C.wed.map (wedS C.N b e)) = v) :
    value b e C = tgtS b e C.tgt - 24 * C.lam - x - y - z - gd (Tab b e) * u - v := by
  rw [value, h1, h2, h3, h4, h5]

end HE.FP
