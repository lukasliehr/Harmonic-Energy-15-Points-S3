module

public import HE.FourPointCore

/-!
# The four-point identity: relations between two readings

A relation between two types that is compatible with addition, subtraction, multiplication and the integers is compatible with
every polynomial of `HE.FourPointCore`. This one statement is used for ring homomorphisms (the value of the polynomial at a
point) and for the bounds of the coefficients and of the degree.
-/

@[expose] public section

namespace HE.FP

variable {A B : Type} [Add A] [Mul A] [Sub A] [IntCast A] [Add B] [Mul B] [Sub B] [IntCast B]

/-- `r` is compatible with the operations. -/
structure Rl (r : A → B → Prop) : Prop where
  /-- addition -/
  add : ∀ {x y x' y'}, r x x' → r y y' → r (x + y) (x' + y')
  /-- subtraction -/
  sub : ∀ {x y x' y'}, r x x' → r y y' → r (x - y) (x' - y')
  /-- multiplication -/
  mul : ∀ {x y x' y'}, r x x' → r y y' → r (x * y) (x' * y')
  /-- integers -/
  cst : ∀ z : Int, r (z : A) (z : B)

namespace Rl

variable {r : A → B → Prop} (h : Rl r)

include h

theorem sum {α : Type} {f : α → A} {g : α → B} : ∀ l : List α, (∀ x ∈ l, r (f x) (g x)) → r (sumA (l.map f)) (sumA (l.map g))
  | [], _ => h.cst 0
  | x :: l, H => h.add (H x (by simp)) (sum l fun y hy => H y (by simp [hy]))

theorem pw {x : A} {x' : B} (hx : r x x') : ∀ n, r (pw x n) (pw x' n)
  | 0 => h.cst 1
  | n + 1 => h.mul hx (pw hx n)

theorem pev {x : A} {x' : B} (hx : r x x') : ∀ l, r (pev l x) (pev l x')
  | [] => h.cst 0
  | c :: l => h.add (h.cst c) (h.mul hx (pev hx l))

theorem lcd {α : Type} {f : α → A} {g : α → B} (H : ∀ x, r (f x) (g x)) (w : Nat) (off : Int) :
    ∀ (l : List α) (P : Nat), r (lcd w off (l.map f) P) (lcd w off (l.map g) P)
  | [], _ => h.cst 0
  | x :: l, P => h.add (h.mul (h.cst _) (H x)) (lcd H w off l _)

theorem bil {α : Type} {f f₂ : α → A} {g g₂ : α → B} (H : ∀ x, r (f x) (g x)) (H₂ : ∀ x, r (f₂ x) (g₂ x)) (w : Nat) (off : Int) :
    ∀ (Ps : List Nat) (l : List α), r (bil w off (l.map f) (l.map f₂) Ps) (bil w off (l.map g) (l.map g₂) Ps)
  | [], _ => h.cst 0
  | P :: Ps, l => by
    simp only [FP.bil, ← List.map_tail]
    exact h.add (h.mul (h.lcd H w off l P) (h.lcd H₂ w off l P)) (bil H H₂ w off Ps l.tail)

theorem pfn {s a k : A} {s' a' k' : B} (hs : r s s') (ha : r a a') (hk : r k k') (eps : Bool) (f : Nat × Nat × Nat) :
    r (pfn eps s a k f) (pfn eps s' a' k' f) := by
  unfold FP.pfn
  cases eps
  · exact h.mul (h.pw hs _) (h.sub (h.mul (h.pw ha _) (h.pw hk _)) (h.mul (h.pw ha _) (h.pw hk _)))
  · exact h.mul (h.pw hs _) (h.add (h.mul (h.pw ha _) (h.pw hk _)) (h.mul (h.pw ha _) (h.pw hk _)))

theorem cheb {c x : A} {c' x' : B} (hc : r c c') (hx : r x x') :
    ∀ n, r (cheb c x n).1 (cheb c' x' n).1 ∧ r (cheb c x n).2 (cheb c' x' n).2
  | 0 => ⟨h.cst 1, hc⟩
  | n + 1 => ⟨(cheb hc hx n).2, h.sub (h.mul (h.mul (h.cst 2) hc) (cheb hc hx n).2) (h.mul hx (cheb hc hx n).1)⟩

theorem sV {c x : A} {c' x' : B} (hc : r c c') (hx : r x x') :
    ∀ n, r (sV c x n).1 (sV c' x' n).1 ∧ r (sV c x n).2 (sV c' x' n).2
  | 0 => ⟨h.cst 1, hc⟩
  | n + 1 => ⟨(sV hc hx n).2, h.sub (h.mul hc (sV hc hx n).2) (h.mul hx (sV hc hx n).1)⟩

theorem wt {s : A} {s' : B} (hs : r s s') : ∀ n, r (wt s n) (wt s' n)
  | 0 => h.cst 1
  | 1 => h.sub (h.cst 1) (h.mul hs hs)
  | 2 => h.add (h.cst 1) hs
  | _ + 3 => h.sub (h.cst 1) hs

theorem ip : ∀ {l m : List A} {l' m' : List B}, l.length = l'.length → m.length = m'.length →
    (∀ i (h₁ : i < l.length) (h₂ : i < l'.length), r l[i] l'[i]) → (∀ i (h₁ : i < m.length) (h₂ : i < m'.length), r m[i] m'[i]) →
    r (ip l m) (ip l' m')
  | [], _, [], _, _, _, _, _ => by simpa [FP.ip] using h.cst 0
  | _ :: _, [], _ :: _, [], _, _, _, _ => by simpa [FP.ip] using h.cst 0
  | x :: l, y :: m, x' :: l', y' :: m', h₁, h₂, h₃, h₄ => by
    refine h.add (h.mul (h₃ 0 (by simp) (by simp)) (h₄ 0 (by simp) (by simp))) (ip (by simpa using h₁) (by simpa using h₂) ?_ ?_)
    · intro i a b; exact h₃ (i + 1) (by simpa using a) (by simpa using b)
    · intro i a b; exact h₄ (i + 1) (by simpa using a) (by simpa using b)

theorem ip_map {α β : Type} {f : α → A} {f' : α → B} {g : β → A} {g' : β → B} (l : List α) (m : List β)
    (h₁ : ∀ x, r (f x) (f' x)) (h₂ : ∀ x, r (g x) (g' x)) : r (FP.ip (l.map f) (m.map g)) (FP.ip (l.map f') (m.map g')) :=
  h.ip (by simp) (by simp) (by simp [h₁]) (by simp [h₂])

variable {t : Tb A} {t' : Tb B}

theorem pairP (ht : ∀ i j, r (t i j) (t' i j)) (N : Nat) (P : PB) : r (pairP N P t) (pairP N P t') := by
  have hrr : ∀ {s a k : A} {s' a' k' : B}, r s s' → r a a' → r k k' → r (rr s a k) (rr s' a' k') := fun hs ha hk =>
    h.add (h.sub (h.sub (h.sub (h.cst 1) (h.mul hs hs)) (h.mul ha ha)) (h.mul hk hk)) (h.mul (h.cst 2) (h.mul hs (h.mul ha hk)))
  unfold FP.pairP
  refine h.mul (h.wt (ht 0 1) _) (h.add (h.mul (h.mul (h.cst _) (h.cheb ?_ (h.mul (hrr (ht _ _) (ht _ _) (ht _ _)) (hrr (ht _ _) (ht _ _) (ht _ _))) _).1) ?_)
    (h.mul (h.pw (hrr (ht _ _) (ht _ _) (ht _ _)) _) ?_))
  · exact h.add (h.sub (h.sub (h.mul (h.sub (h.cst 1) (h.mul (ht _ _) (ht _ _))) (ht _ _)) (h.mul (ht _ _) (ht _ _)))
      (h.mul (ht _ _) (ht _ _))) (h.mul (ht _ _) (h.add (h.mul (ht _ _) (ht _ _)) (h.mul (ht _ _) (ht _ _))))
  · exact h.bil (h.pfn (ht _ _) (ht _ _) (ht _ _) _) (h.pfn (ht _ _) (ht _ _) (ht _ _) _) _ _ _ _
  · exact h.bil (h.pfn (ht _ _) (ht _ _) (ht _ _) _) (h.pfn (ht _ _) (ht _ _) (ht _ _) _) _ _ _ _

theorem levQ (ht : ∀ i j, r (t i j) (t' i j)) (P : LB) : r (levQ P t) (levQ P t') := by
  have hvn : ∀ {s : A} {s' : B} (x : Int × Int), r s s' → r (vn x s) (vn x s') := fun x hs => h.add (h.cst _) (h.mul (h.cst _) hs)
  unfold FP.levQ
  refine h.sum _ fun c _ => h.ip_map _ _ (h.lcd (h.pw (ht _ _)) _ _ _) fun O => h.ip_map _ _ (fun Q => ?_) (h.lcd (h.pw (ht _ _)) _ _ _)
  unfold FP.entry
  refine h.sum _ fun x _ => h.sum _ fun y _ => (h.sV ?_ (h.mul (hvn _ (ht _ _)) (hvn _ (ht _ _))) _).1
  exact h.add (h.add (h.mul (h.cst _) (ht _ _)) (h.mul (h.cst _) (ht _ _))) (h.add (h.mul (h.cst _) (ht _ _)) (h.mul (h.cst _) (ht _ _)))

theorem levP (ht : ∀ i j, r (t i j) (t' i j)) (N : Nat) (P : LB) : r (levP N P t) (levP N P t') :=
  h.add (h.add (h.mul (h.cst _) (h.levQ ht P)) (h.mul (h.cst _) (h.levQ (fun _ _ => ht _ _) P)))
    (h.mul (h.cst _) (h.levQ (fun _ _ => ht _ _) P))

theorem sfn (ht : ∀ i j, r (t i j) (t' i j)) (H : List (Int × (Fin 4 → Fin 4))) (f : List Mo) : r (sfn H t f) (sfn H t' f) := by
  unfold FP.sfn
  refine h.sum _ fun x _ => h.mul (h.cst _) (h.sum _ fun m _ => ?_)
  unfold FP.mono
  exact h.mul (h.cst _) (h.mul (h.pw (ht _ _) _) (h.mul (h.pw (ht _ _) _) (h.mul (h.pw (ht _ _) _) (h.mul (h.pw (ht _ _) _)
    (h.mul (h.pw (ht _ _) _) (h.pw (ht _ _) _))))))

theorem sqP (ht : ∀ i j, r (t i j) (t' i j)) (P : SB) : r (sqP P t) (sqP P t') :=
  h.bil (h.sfn ht _) (h.sfn ht _) _ _ _ _

end Rl

end HE.FP
