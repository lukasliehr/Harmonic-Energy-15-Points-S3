module

/-!
# The colour types of four points: the checker (`Init` only)

The inner products of `N` unit vectors of `ℝ⁴`, multiplied by the scale `S`, lie in the intervals `[V a - r a, V a + r a]`;
the index `a < m` is the *colour* of the pair. The checker proves for one colour type of four points (six colours) that it does
not occur, or that all further points have the colours of points of the model, a list `cs` of the colours of `N` points.

* `imp z`: the integer vector `z` shows that the Gram matrix is not positive semidefinite.
* `frame A D τ s`: `A` is an integer matrix with `A G = D`. A further point is given by its four colours `u`; a fast test with the
  uniform tolerance `τ` (arithmetic modulo `2 ^ 160`) and the function `self` decide whether such a point can exist. The list of the possible `u` is then treated by the script `s`.

Scripts: `few`: the list is too short for the `N - 4` other points; `leaf b ms`: all elements of the list are points of the model,
where the four points correspond to the points `b`; `del k`: the element `k` is compatible with too few others; `split k`: the
element `k` belongs to a point or not.
-/

@[expose] public section

namespace HE.Frame

/-- Four integers. -/
structure Q4 where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Four colours. -/
structure U4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- The parameters of a case. -/
structure Par where
  /-- the number of the points -/
  N : Nat
  /-- the scale -/
  S : Int
  /-- an upper bound of the scaled inner products -/
  vm : Int
  /-- a bound of the values -/
  q : Int
  /-- a bound of the tolerances -/
  e : Int
  /-- the values of the colours -/
  V : List Int
  /-- the tolerances of the colours -/
  r : List Int
  /-- the colours of the pairs of the model -/
  cs : List (List Nat)

/-- The list of the pair colours of the four points: `01, 02, 03, 12, 13, 23`. -/
structure Pat where
  c01 : Nat
  c02 : Nat
  c03 : Nat
  c12 : Nat
  c13 : Nat
  c23 : Nat

inductive Script where
  | few : Script
  | leaf : U4 → List Nat → Script
  | del : Nat → Script → Script
  | split : Nat → Script → Script → Script

inductive Cert where
  | imp : Q4 → Cert
  | frame : Q4 → Q4 → Q4 → Q4 → Int → Nat → Script → Cert

/-- `F v`, where `v` is evaluated first. -/
noncomputable def frN {α : Type} (v : Nat) (F : Nat → α) : α := Nat.rec (F 0) (fun n _ => F (Nat.succ n)) v

noncomputable def frI {α : Type} (x : Int) (F : Int → α) : α := match x with
  | .ofNat n => frN n (fun k => F (Int.ofNat k))
  | .negSucc n => frN n (fun k => F (Int.negSucc k))

noncomputable def frQ {α : Type} (x : Q4) (F : Q4 → α) : α :=
  frI x.a fun a => frI x.b fun b => frI x.c fun c => frI x.d fun d => F ⟨a, b, c, d⟩

/-- `x ≤ y` -/
def leB (x y : Int) : Bool := match Int.sub y x with
  | .ofNat _ => true
  | .negSucc _ => false

/-- `|x|` -/
def ab (x : Int) : Int := Int.ofNat x.natAbs

def dot (x y : Q4) : Int := Int.add (Int.add (Int.mul x.a y.a) (Int.mul x.b y.b)) (Int.add (Int.mul x.c y.c) (Int.mul x.d y.d))

def abQ (x : Q4) : Q4 := ⟨ab x.a, ab x.b, ab x.c, ab x.d⟩

def sumQ (x : Q4) : Int := Int.add (Int.add x.a x.b) (Int.add x.c x.d)

def maxI (x y : Int) : Int := if leB x y then y else x

def maxQ (x : Q4) : Int := maxI (maxI x.a x.b) (maxI x.c x.d)

/-- The entry `i` of a list of integers. -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, k + 1 => nth l k

def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, k + 1 => nthN l k

def nthL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: l, k + 1 => nthL l k

def vals (l : List Int) (u : U4) : Q4 := ⟨nth l u.a, nth l u.b, nth l u.c, nth l u.d⟩

/-- A symmetric matrix with the diagonal `s`; the four rows. -/
def rows (l : List Int) (s : Int) (p : Pat) : Q4 × Q4 × Q4 × Q4 :=
  (⟨s, nth l p.c01, nth l p.c02, nth l p.c03⟩, ⟨nth l p.c01, s, nth l p.c12, nth l p.c13⟩,
   ⟨nth l p.c02, nth l p.c12, s, nth l p.c23⟩, ⟨nth l p.c03, nth l p.c13, nth l p.c23, s⟩)

/-- The product of a matrix, given by its rows, with a vector. -/
def app (M : Q4 × Q4 × Q4 × Q4) (x : Q4) : Q4 := ⟨dot M.1 x, dot M.2.1 x, dot M.2.2.1 x, dot M.2.2.2 x⟩

/-- What is computed once for a colour type. -/
structure Fr where
  /-- the matrix `A` -/
  A : Q4 × Q4 × Q4 × Q4
  /-- the errors `E` -/
  E : Q4 × Q4 × Q4 × Q4
  /-- the column sums of `|A|` -/
  cs : Q4
  D : Int
  Dm : Int

/-- A further point: its colours `u`, their values, `l = A u`, and the two factors of the tolerance. -/
structure Cand where
  u : U4
  v : Q4
  l : Q4
  W : Int
  Nu : Int

def mkW (F : Fr) (al e : Q4) : Int :=
  let lE := app F.E al
  maxQ ⟨Int.add lE.a (Int.mul F.D e.a), Int.add lE.b (Int.mul F.D e.b), Int.add lE.c (Int.mul F.D e.c),
    Int.add lE.d (Int.mul F.D e.d)⟩

def mkCand (P : Par) (F : Fr) (u : U4) : Cand :=
  { u := u, v := vals P.V u, l := app F.A (vals P.V u), W := mkW F (abQ (app F.A (vals P.V u))) (vals P.r u),
    Nu := Int.add (sumQ (abQ (app F.A (vals P.V u)))) (dot F.cs (vals P.r u)) }

/-- The same with evaluated numbers. -/
noncomputable def withCand {α : Type} (P : Par) (F : Fr) (u : U4) (K : Cand → α) : α :=
  frQ (vals P.V u) fun v => frQ (app F.A v) fun l => frQ (abQ l) fun al => frQ (vals P.r u) fun e =>
    frI (mkW F al e) fun W => frI (Int.add (sumQ al) (dot F.cs e)) fun Nu => K ⟨u, v, l, W, Nu⟩

/-- The tolerance for the inner product of the points `p` and `q`, multiplied by `Dm`. -/
def tol (P : Par) (F : Fr) (p q : Cand) : Int :=
  Int.add (Int.mul p.W q.Nu) (Int.mul F.Dm (dot (abQ p.l) (vals P.r q.u)))

/-- `|D t - l · v| Dm ≤ tol` -/
def near (P : Par) (F : Fr) (p q : Cand) (t e : Int) : Bool :=
  leB (Int.mul (ab (Int.sub (Int.mul F.D t) (dot p.l q.v))) F.Dm) (Int.add (tol P F p q) (Int.mul F.Dm (Int.mul F.D e)))

/-- The test for one point: the norm is `1`. -/
def self (P : Par) (F : Fr) (p : Cand) : Bool := near P F p p P.S 0

/-- Two points with the same colours are equal. -/
def dist (P : Par) (F : Fr) (p : Cand) : Bool :=
  leB (Int.add (Int.mul 2 (tol P F p p)) 1) (Int.mul F.Dm (Int.mul F.D (Int.sub P.S P.vm)))

/-- The pair of `p` and `q` can have the colour `x`. -/
def comp (P : Par) (F : Fr) (p q : Cand) (x : Nat) : Bool := near P F p q (nth P.V x) (nth P.r x)

def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => f k || anyBelow f k

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

def compAny (P : Par) (F : Fr) (p q : Cand) : Bool := anyBelow (comp P F p q) P.V.length

/-- The modulus of the fast test. -/
def Md : Nat := 1461501637330902918203684832716283019655932542976

/-- The residue of an integer. -/
def rs (x : Int) : Nat := Int.toNat (Int.emod x (Int.ofNat Md))

/-- The data of the fast test: residues of the values and of the coefficients of `uᵀ A u + k`; the bound is `w`. -/
structure Fast where
  v : List Nat
  a00 : Nat
  a11 : Nat
  a22 : Nat
  a33 : Nat
  a01 : Nat
  a02 : Nat
  a03 : Nat
  a12 : Nat
  a13 : Nat
  a23 : Nat
  k : Nat
  w : Nat

/-- The list of the possible points: all colours below `m`. -/
noncomputable def candsD (P : Par) (F : Fr) (T : Fast) (a b c q s : Nat) : Nat → List Cand → Option (List Cand)
  | 0, acc => some acc
  | d + 1, acc =>
    match Nat.ble (Nat.mod (Nat.add (Nat.add q (Nat.mul (nthN T.v d) (Nat.add s (Nat.mul T.a33 (nthN T.v d))))) T.k) Md) T.w with
    | true => withCand P F ⟨a, b, c, d⟩ fun p => match self P F p with
      | true => match dist P F p with
        | true => candsD P F T a b c q s d (p :: acc)
        | false => none
      | false => candsD P F T a b c q s d acc
    | false => candsD P F T a b c q s d acc

noncomputable def candsC (P : Par) (F : Fr) (T : Fast) (a b q s2 s3 : Nat) : Nat → List Cand → Option (List Cand)
  | 0, acc => some acc
  | c + 1, acc =>
    match frN (Nat.mod (Nat.add q (Nat.mul (nthN T.v c) (Nat.add s2 (Nat.mul T.a22 (nthN T.v c))))) Md) fun q' =>
      frN (Nat.mod (Nat.add s3 (Nat.mul T.a23 (nthN T.v c))) Md) fun s' => candsD P F T a b c q' s' P.V.length acc with
    | some acc' => candsC P F T a b q s2 s3 c acc'
    | none => none

noncomputable def candsB (P : Par) (F : Fr) (T : Fast) (a q s1 s2 s3 : Nat) : Nat → List Cand → Option (List Cand)
  | 0, acc => some acc
  | b + 1, acc =>
    match frN (Nat.mod (Nat.add q (Nat.mul (nthN T.v b) (Nat.add s1 (Nat.mul T.a11 (nthN T.v b))))) Md) fun q' =>
      frN (Nat.mod (Nat.add s2 (Nat.mul T.a12 (nthN T.v b))) Md) fun s2' =>
      frN (Nat.mod (Nat.add s3 (Nat.mul T.a13 (nthN T.v b))) Md) fun s3' => candsC P F T a b q' s2' s3' P.V.length acc with
    | some acc' => candsB P F T a q s1 s2 s3 b acc'
    | none => none

noncomputable def candsA (P : Par) (F : Fr) (T : Fast) : Nat → List Cand → Option (List Cand)
  | 0, acc => some acc
  | a + 1, acc =>
    match frN (Nat.mod (Nat.mul (nthN T.v a) (Nat.mul T.a00 (nthN T.v a))) Md) fun q' =>
      frN (Nat.mod (Nat.mul T.a01 (nthN T.v a)) Md) fun s1' => frN (Nat.mod (Nat.mul T.a02 (nthN T.v a)) Md) fun s2' =>
      frN (Nat.mod (Nat.mul T.a03 (nthN T.v a)) Md) fun s3' => candsB P F T a q' s1' s2' s3' P.V.length acc with
    | some acc' => candsA P F T a acc'
    | none => none

def eqU (x y : U4) : Bool := Nat.beq x.a y.a && Nat.beq x.b y.b && Nat.beq x.c y.c && Nat.beq x.d y.d

def modelCol (P : Par) (i j : Nat) : Nat := nthN (nthL P.cs i) j

/-- The elements of the list and the numbers of points of the model that belong to them. -/
def zipOk (P : Par) (b : U4) : List Cand → List Nat → Bool
  | [], [] => true
  | p :: l, k :: ms => Nat.blt k P.N && (!Nat.beq k b.a && !Nat.beq k b.b && !Nat.beq k b.c && !Nat.beq k b.d) &&
      eqU p.u ⟨modelCol P b.a k, modelCol P b.b k, modelCol P b.c k, modelCol P b.d k⟩ && zipOk P b l ms
  | _, _ => false

/-- The pair of `p` and an element of the list has only the colour of the model, unless `p` and the element are the same. -/
def rowOk (P : Par) (F : Fr) (p : Cand) (k : Nat) : List Cand → List Nat → Bool
  | q :: l, k' :: ms => (Nat.beq k k' || allBelow (fun x => Nat.beq x (modelCol P k k') || !comp P F p q x) P.V.length) &&
      rowOk P F p k l ms
  | _, _ => true

def pairsOk (P : Par) (F : Fr) (L : List Cand) (Ms : List Nat) : List Cand → List Nat → Bool
  | p :: l, k :: ms => rowOk P F p k L Ms && pairsOk P F L Ms l ms
  | _, _ => true

/-- The four points of the model have the colours of the type. -/
def baseOk (P : Par) (c : Pat) (b : U4) : Bool :=
  Nat.blt b.a P.N && Nat.blt b.b P.N && Nat.blt b.c P.N && Nat.blt b.d P.N &&
  !Nat.beq b.a b.b && !Nat.beq b.a b.c && !Nat.beq b.a b.d && !Nat.beq b.b b.c && !Nat.beq b.b b.d && !Nat.beq b.c b.d &&
  Nat.beq (modelCol P b.a b.b) c.c01 && Nat.beq (modelCol P b.a b.c) c.c02 && Nat.beq (modelCol P b.a b.d) c.c03 &&
  Nat.beq (modelCol P b.b b.c) c.c12 && Nat.beq (modelCol P b.b b.d) c.c13 && Nat.beq (modelCol P b.c b.d) c.c23

/-- The number of the elements that are compatible with `p`. -/
def countC (P : Par) (F : Fr) (p : Cand) : List Cand → Nat
  | [] => 0
  | q :: l => match compAny P F p q with
    | true => Nat.succ (countC P F p l)
    | false => countC P F p l

def filterC (P : Par) (F : Fr) (p : Cand) : List Cand → List Cand
  | [] => []
  | q :: l => match compAny P F p q with
    | true => q :: filterC P F p l
    | false => filterC P F p l

/-- The element `k` of a list and the other elements. -/
def pick : Nat → List Cand → Option (Cand × List Cand)
  | _, [] => none
  | 0, p :: l => some (p, l)
  | k + 1, p :: l => match pick k l with
    | some (q, l') => some (q, p :: l')
    | none => none

def run (P : Par) (F : Fr) (c : Pat) : Script → List Cand → Bool
  | .few, L => Nat.blt (Nat.add L.length 4) P.N
  | .leaf b ms, L => baseOk P c b && zipOk P b L ms && pairsOk P F L ms L ms
  | .del k s, L => match pick k L with
    | some (p, L') => Nat.blt (Nat.add (countC P F p L') 5) P.N && run P F c s L'
    | none => false
  | .split k s1 s2, L => match pick k L with
    | some (p, L') => run P F c s1 (p :: filterC P F p L') && run P F c s2 L'
    | none => false

def eqI (x y : Int) : Bool := match Int.sub x y with
  | .ofNat 0 => true
  | _ => false

/-- `M = A G` is `D` times the unit matrix, for symmetric `A` and `G`. -/
def isInv (A G : Q4 × Q4 × Q4 × Q4) (D : Int) : Bool :=
  eqI (dot A.1 G.1) D && eqI (dot A.1 G.2.1) 0 && eqI (dot A.1 G.2.2.1) 0 && eqI (dot A.1 G.2.2.2) 0 &&
  eqI (dot A.2.1 G.1) 0 && eqI (dot A.2.1 G.2.1) D && eqI (dot A.2.1 G.2.2.1) 0 && eqI (dot A.2.1 G.2.2.2) 0 &&
  eqI (dot A.2.2.1 G.1) 0 && eqI (dot A.2.2.1 G.2.1) 0 && eqI (dot A.2.2.1 G.2.2.1) D && eqI (dot A.2.2.1 G.2.2.2) 0 &&
  eqI (dot A.2.2.2 G.1) 0 && eqI (dot A.2.2.2 G.2.1) 0 && eqI (dot A.2.2.2 G.2.2.1) 0 && eqI (dot A.2.2.2 G.2.2.2) D

def isSymm (A : Q4 × Q4 × Q4 × Q4) : Bool :=
  eqI A.1.b A.2.1.a && eqI A.1.c A.2.2.1.a && eqI A.1.d A.2.2.2.a && eqI A.2.1.c A.2.2.1.b && eqI A.2.1.d A.2.2.2.b &&
  eqI A.2.2.1.d A.2.2.2.c

def mkFr (P : Par) (c : Pat) (A : Q4 × Q4 × Q4 × Q4) (D : Int) : Fr :=
  let E := rows P.r 0 c
  let s : Q4 := ⟨sumQ (abQ A.1), sumQ (abQ A.2.1), sumQ (abQ A.2.2.1), sumQ (abQ A.2.2.2)⟩
  { A := A, E := E, cs := s, D := D, Dm := Int.sub D (maxQ (app E s)) }

noncomputable def withFr {α : Type} (P : Par) (c : Pat) (A : Q4 × Q4 × Q4 × Q4) (D : Int) (K : Fr → α) : α :=
  frQ (rows P.r 0 c).1 fun e1 => frQ (rows P.r 0 c).2.1 fun e2 => frQ (rows P.r 0 c).2.2.1 fun e3 =>
  frQ (rows P.r 0 c).2.2.2 fun e4 =>
  frQ ⟨sumQ (abQ A.1), sumQ (abQ A.2.1), sumQ (abQ A.2.2.1), sumQ (abQ A.2.2.2)⟩ fun s =>
  frI (Int.sub D (maxQ (app (e1, e2, e3, e4) s))) fun Dm => K ⟨A, (e1, e2, e3, e4), s, D, Dm⟩

def rsL : List Int → List Nat
  | [] => []
  | x :: l => rs x :: rsL l

noncomputable def frL {α : Type} : List Nat → (List Nat → α) → α
  | [], K => K []
  | x :: l, K => frN x fun x => frL l fun l => K (x :: l)

noncomputable def withFast {α : Type} (P : Par) (F : Fr) (τ : Nat) (K : Fast → α) : α :=
  frL (rsL P.V) fun v => frN (rs F.A.1.a) fun a00 => frN (rs F.A.2.1.b) fun a11 => frN (rs F.A.2.2.1.c) fun a22 =>
  frN (rs F.A.2.2.2.d) fun a33 => frN (rs (Int.mul 2 F.A.1.b)) fun a01 => frN (rs (Int.mul 2 F.A.1.c)) fun a02 =>
  frN (rs (Int.mul 2 F.A.1.d)) fun a03 => frN (rs (Int.mul 2 F.A.2.1.c)) fun a12 =>
  frN (rs (Int.mul 2 F.A.2.1.d)) fun a13 => frN (rs (Int.mul 2 F.A.2.2.1.d)) fun a23 =>
  frN (rs (Int.sub (Int.ofNat τ) (Int.mul F.D P.S))) fun k =>
  K ⟨v, a00, a11, a22, a33, a01, a02, a03, a12, a13, a23, k, Nat.mul 2 τ⟩

/-- All values and all tolerances are at most `q` and `e`, and their sums at most `v`. -/
def bdd (q e v : Int) : List Int → List Int → Bool
  | [], [] => true
  | x :: l, y :: l' => leB (ab x) q && leB (ab y) e && leB (Int.add x y) v && bdd q e v l l'
  | _, _ => false

/-- The uniform tolerance: `W Nu + Dm |l| · e ≤ Dm τ` for all possible points. -/
def tauOk (P : Par) (F : Fr) (τ : Nat) : Bool :=
  leB (Int.add (Int.mul (Int.add (Int.mul P.q (Int.sub F.D F.Dm)) (Int.mul F.D P.e)) (Int.mul (sumQ F.cs) (Int.add P.q P.e)))
    (Int.mul F.Dm (Int.mul (Int.mul (sumQ F.cs) P.q) P.e))) (Int.mul F.Dm (Int.ofNat τ)) && Nat.blt (Nat.mul 2 τ) Md

/-- The checker for one colour type. -/
noncomputable def check (P : Par) (c : Pat) : Cert → Bool
  | .imp z => leB (Int.add (Int.add (dot z (app (rows P.V P.S c) z)) (dot (abQ z) (app (rows P.r 0 c) (abQ z)))) 1) 0
  | .frame a1 a2 a3 a4 D τ s =>
    isSymm (a1, a2, a3, a4) && isInv (a1, a2, a3, a4) (rows P.V P.S c) D && leB 0 D &&
    withFr P c (a1, a2, a3, a4) D fun F => leB 1 F.Dm && tauOk P F τ && withFast P F τ fun T =>
    match candsA P F T P.V.length [] with
    | some L => run P F c s L
    | none => false

/-- The colour types of a base colour `a`: three points with the colour `a` to the first one, `c12 ≤ c13 ≤ c23`; the
certificates are in the order of the loops. -/
noncomputable def loop23 (P : Par) (a c12 c13 : Nat) : Nat → List Cert → Option (List Cert)
  | 0, l => some l
  | k + 1, l => match l with
    | [] => none
    | C :: l' => match check P ⟨a, a, a, c12, c13, Nat.add c13 k⟩ C with
      | true => loop23 P a c12 c13 k l'
      | false => none

noncomputable def loop13 (P : Par) (a c12 : Nat) : Nat → List Cert → Option (List Cert)
  | 0, l => some l
  | k + 1, l => match loop23 P a c12 (Nat.add c12 k) (Nat.sub P.V.length (Nat.add c12 k)) l with
    | some l' => loop13 P a c12 k l'
    | none => none

/-- The parameters: the values are at most `q`, the tolerances at most `e`, their sums at most `vm`, and the colours of the
model are symmetric. -/
def parOk (P : Par) : Bool := bdd P.q P.e P.vm P.V P.r && leB 0 P.q && leB 0 P.e &&
  allBelow (fun i => allBelow (fun j => Nat.beq (modelCol P i j) (modelCol P j i)) P.N) P.N

/-- All colour types with the base colour `a` and the least colour `c12` of the other pairs. -/
noncomputable def checkAll (P : Par) (a c12 : Nat) (l : List Cert) : Bool :=
  parOk P && match loop13 P a c12 (Nat.sub P.V.length c12) l with
  | some [] => true
  | _ => false

end HE.Frame
