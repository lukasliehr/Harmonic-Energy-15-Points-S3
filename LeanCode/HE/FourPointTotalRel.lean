module

public import HE.FourPointTotal
public import HE.WedgeRel

/-!
# The four-point identity: relations between two readings of the whole identity
-/

@[expose] public section

namespace HE.FP

variable {A B : Type} [Add A] [Mul A] [Sub A] [IntCast A] [Add B] [Mul B] [Sub B] [IntCast B]

namespace Rl

variable {r : A → B → Prop} (h : Rl r) {t : Tb A} {t' : Tb B}

include h

theorem kv (ht : ∀ i j, r (t i j) (t' i j)) (M : Nat) (T : List Tm) : r (kv M T t) (HE.FP.kv M T t') := by
  refine h.sum _ fun x _ => h.mul (h.cst _) ?_
  cases Nat.ble (x.2.1 + x.2.2.1 + x.2.2.2) M
  · exact h.cst 0
  · exact ((h.wV (h.wd ht) _).1 _ _ _ _).1

theorem wedQ (ht : ∀ i j, r (t i j) (t' i j)) (P : WB) : r (wedQ P t) (HE.FP.wedQ P t') := by
  unfold HE.FP.wedQ
  exact h.sum _ fun c _ => h.ip_map _ _ (h.lcd (h.pw (ht _ _)) _ _ _) fun row => h.ip_map _ _ (fun T => h.kv ht _ _) (h.lcd (h.pw (ht _ _)) _ _ _)

theorem wedP (ht : ∀ i j, r (t i j) (t' i j)) (N : Nat) (P : WB) : r (wedP N P t) (wedP N P t') :=
  h.add (h.add (h.mul (h.cst _) (h.wedQ ht P)) (h.mul (h.cst _) (h.wedQ (fun _ _ => ht _ _) P)))
    (h.mul (h.cst _) (h.wedQ (fun _ _ => ht _ _) P))

theorem gd (ht : ∀ i j, r (t i j) (t' i j)) : r (gd t) (FP.gd t') := (h.wd ht).D

theorem total (ht : ∀ i j, r (t i j) (t' i j)) (C : Cert) : r (total C t) (total C t') :=
  h.sub (h.sub (h.sub (h.sub (h.sub (h.sub (h.pev (ht _ _) _) (h.cst _)) (h.sum _ fun P _ => h.pairP ht C.N P))
    (h.sum _ fun P _ => h.levP ht C.N P)) (h.sum _ fun P _ => h.sqP ht P)) (h.mul (h.gd ht) (h.sum _ fun P _ => h.sqP ht P)))
    (h.sum _ fun P _ => h.wedP ht C.N P)

end Rl

end HE.FP
