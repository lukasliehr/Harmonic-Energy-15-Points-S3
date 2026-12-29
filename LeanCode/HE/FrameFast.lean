module

public import HE.FrameCands
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic

/-!
# The colour types of four points: the fast test

The integer `l · v - D S` is at most `τ` for a further point. The checker computes this number only modulo `2 ^ 160`.
-/

@[expose] public section

namespace HE.Frame

open Finset

/-! ## The uniform tolerance -/

variable {P : Par} {N : ℕ} {y : Fin N → Fin 4 → ℝ} {c : Fin N → Fin N → ℕ} {t : Fin 4 → Fin N} {p : Pat}
  {A : Q4 × Q4 × Q4 × Q4} {D : ℤ}

/-- The parameters are bounds of the values and of the tolerances. -/
structure Bdd (P : Par) : Prop where
  hq : 0 ≤ P.q
  he : 0 ≤ P.e
  hV : ∀ a, |nth P.V a| ≤ P.q
  hr : ∀ a, |nth P.r a| ≤ P.e
  hv : ∀ a < P.V.length, nth P.V a + nth P.r a ≤ P.vm

theorem bdd_nth {q e v : ℤ} (hq : 0 ≤ q) (he : 0 ≤ e) : ∀ {l l' : List ℤ}, bdd q e v l l' = true →
    (∀ a, |nth l a| ≤ q) ∧ (∀ a, |nth l' a| ≤ e) ∧ ∀ a < l.length, nth l a + nth l' a ≤ v
  | [], [], _ => ⟨fun a => by simpa [nth] using hq, fun a => by simpa [nth] using he, fun a h => absurd h (by simp)⟩
  | [], _ :: _, h => absurd h (by simp [bdd])
  | _ :: _, [], h => absurd h (by simp [bdd])
  | x :: l, x' :: l', h => by
    simp only [bdd, Bool.and_eq_true, leB_iff, ab_eq, add_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨k1, k2, k3⟩ := bdd_nth hq he h4
    refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩
    · cases a with
      | zero => exact h1
      | succ a => exact k1 a
    · cases a with
      | zero => exact h2
      | succ a => exact k2 a
    · cases a with
      | zero => exact h3
      | succ a => exact k3 a (by simpa using ha)

theorem maxQ_le (x : Q4) (b : ℝ) (h : ∀ i, qr x i ≤ b) : ((maxQ x : ℤ) : ℝ) ≤ b := by
  have hm : ∀ x y : ℤ, maxI x y = x ∨ maxI x y = y := fun x y => by
    unfold maxI
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h0 : (x.a : ℝ) ≤ b := h 0
  have h1 : (x.b : ℝ) ≤ b := h 1
  have h2 : (x.c : ℝ) ≤ b := h 2
  have h3 : (x.d : ℝ) ≤ b := h 3
  unfold maxQ
  rcases hm (maxI x.a x.b) (maxI x.c x.d) with e | e <;> rw [e]
  · rcases hm x.a x.b with e | e <;> rw [e] <;> assumption
  · rcases hm x.c x.d with e | e <;> rw [e] <;> assumption

/-- The tolerance of a further point is at most `Dm τ`. -/
theorem uniform (hb : Bdd P) (hc : Colouring P y c) (ht : IsFrame c t p) (h1 : isSymm A = true)
    (h2 : isInv A (rows P.V P.S p) D = true) (h3 : 1 ≤ (mkFr P p A D).Dm) (hD : 0 ≤ D) {τ : ℕ}
    (hτ : tauOk P (mkFr P p A D) τ = true) {j : Fin N} (hj : ∀ i, t i ≠ j) :
    |D * P.S - dot (mkCand P (mkFr P p A D) (vec c t j)).l (mkCand P (mkFr P p A D) (vec c t j)).v| ≤ τ := by
  have key := prod_cand hc ht h1 h2 h3 hD hj hj
  rw [hc.unit, mul_one] at key
  have hDm : (1 : ℝ) ≤ ((mkFr P p A D).Dm : ℤ) := by exact_mod_cast h3
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  have hq : (0 : ℝ) ≤ P.q := by exact_mod_cast hb.hq
  have he : (0 : ℝ) ≤ P.e := by exact_mod_cast hb.he
  have hrn : ∀ i j, i ≠ j → (0 : ℝ) ≤ ((nth P.r (c i j) : ℤ) : ℝ) := fun i j h => (abs_nonneg _).trans (hc.near i j h)
  have hcs : ∀ i, 0 ≤ qr (mkFr P p A D).cs i := fun i => by
    rw [cs_cast h1]; exact sum_nonneg fun _ _ => abs_nonneg _
  have hE : ∀ i k, 0 ≤ mr (rows P.r 0 p) i k := fun i k => by
    rw [rows_cast]
    split
    · simp
    · rename_i h
      rw [← ht.col i k h]
      exact hrn _ _ fun e => h (ht.inj e)
  have hl : ∀ k, |qr (mkCand P (mkFr P p A D) (vec c t j)).l k| ≤ qr (mkFr P p A D).cs k * P.q := fun k => by
    have : qr (mkCand P (mkFr P p A D) (vec c t j)).l k = ∑ i, mr A k i * qr (vals P.V (vec c t j)) i := app_cast _ _ _
    rw [this, cs_cast h1, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, symm_cast A h1 k i]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [vals_vec]
    exact_mod_cast hb.hV _
  have hre : ∀ i, qr (vals P.r (vec c t j)) i ≤ P.e := fun i => by
    rw [vals_vec]
    exact (le_abs_self _).trans (by exact_mod_cast hb.hr _)
  have hr0 : ∀ i, 0 ≤ qr (vals P.r (vec c t j)) i := fun i => by
    rw [vals_vec]
    exact hrn _ _ (hj i)
  have hW : ((mkCand P (mkFr P p A D) (vec c t j)).W : ℝ) ≤ P.q * (D - ((mkFr P p A D).Dm : ℤ)) + D * P.e := by
    refine maxQ_le _ _ fun k => ?_
    have e : ∀ (a b : Q4), qr ⟨Int.add a.a (Int.mul D b.a), Int.add a.b (Int.mul D b.b), Int.add a.c (Int.mul D b.c),
        Int.add a.d (Int.mul D b.d)⟩ k = qr a k + D * qr b k := by
      intro a b
      fin_cases k <;> simp [qr, add_eq, mul_eq]
    refine (le_of_eq (e (app (rows P.r 0 p) (abQ (mkCand P (mkFr P p A D) (vec c t j)).l)) (vals P.r (vec c t j)))).trans ?_
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hre k) hD')
    have e1 : ((D : ℤ) : ℝ) - ((mkFr P p A D).Dm : ℤ) = ((maxQ (app (rows P.r 0 p) (mkFr P p A D).cs) : ℤ) : ℝ) := by
      have : (mkFr P p A D).Dm = D - maxQ (app (rows P.r 0 p) (mkFr P p A D).cs) := rfl
      rw [this]
      push_cast
      ring
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_maxQ _ k) hq)
    rw [app_cast, app_cast, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abQ_cast]
    have := mul_le_mul_of_nonneg_left (hl i) (hE k i)
    linarith
  have hs1 : ((sumQ (mkFr P p A D).cs : ℤ) : ℝ) = ∑ i, qr (mkFr P p A D).cs i := sumQ_cast _
  have hNu : ((mkCand P (mkFr P p A D) (vec c t j)).Nu : ℝ) ≤ (sumQ (mkFr P p A D).cs : ℤ) * (P.q + P.e) := by
    have : (mkCand P (mkFr P p A D) (vec c t j)).Nu
        = sumQ (abQ (mkCand P (mkFr P p A D) (vec c t j)).l) + dot (mkFr P p A D).cs (vals P.r (vec c t j)) := rfl
    rw [this, Int.cast_add, sumQ_cast, dot_cast, hs1, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [abQ_cast]
    have := hl i
    have := mul_le_mul_of_nonneg_left (hre i) (hcs i)
    linarith
  have hNu0 : (0 : ℝ) ≤ ((mkCand P (mkFr P p A D) (vec c t j)).Nu : ℝ) := by
    have : (mkCand P (mkFr P p A D) (vec c t j)).Nu
        = sumQ (abQ (mkCand P (mkFr P p A D) (vec c t j)).l) + dot (mkFr P p A D).cs (vals P.r (vec c t j)) := rfl
    rw [this, Int.cast_add, sumQ_cast, dot_cast]
    refine add_nonneg (sum_nonneg fun i _ => ?_) (sum_nonneg fun i _ => mul_nonneg (hcs i) (hr0 i))
    rw [abQ_cast]
    exact abs_nonneg _
  have hle : ((dot (abQ (mkCand P (mkFr P p A D) (vec c t j)).l) (vals P.r (vec c t j)) : ℤ) : ℝ)
      ≤ (sumQ (mkFr P p A D).cs : ℤ) * P.q * P.e := by
    rw [dot_cast, hs1, sum_mul, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [abQ_cast]
    exact mul_le_mul (hl i) (hre i) (hr0 i) (mul_nonneg (hcs i) hq)
  have hW0 : 0 ≤ (P.q : ℝ) * (D - ((mkFr P p A D).Dm : ℤ)) + D * P.e := by
    have e1 : ((D : ℤ) : ℝ) - ((mkFr P p A D).Dm : ℤ) = ((maxQ (app (rows P.r 0 p) (mkFr P p A D).cs) : ℤ) : ℝ) := by
      have : (mkFr P p A D).Dm = D - maxQ (app (rows P.r 0 p) (mkFr P p A D).cs) := rfl
      rw [this]
      push_cast
      ring
    rw [e1]
    refine add_nonneg (mul_nonneg hq (le_trans ?_ (le_maxQ _ 0))) (mul_nonneg hD' he)
    rw [app_cast]
    exact sum_nonneg fun i _ => mul_nonneg (hE _ _) (hcs i)
  have htol : ((tol P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) (mkCand P (mkFr P p A D) (vec c t j)) : ℤ) : ℝ)
      ≤ ((mkFr P p A D).Dm : ℤ) * τ := by
    have e : tol P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) (mkCand P (mkFr P p A D) (vec c t j))
        = (mkCand P (mkFr P p A D) (vec c t j)).W * (mkCand P (mkFr P p A D) (vec c t j)).Nu
          + (mkFr P p A D).Dm * dot (abQ (mkCand P (mkFr P p A D) (vec c t j)).l) (vals P.r (vec c t j)) := rfl
    rw [e, Int.cast_add, Int.cast_mul, Int.cast_mul]
    have h5 := mul_le_mul_of_nonneg_right hW hNu0
    have h6 := mul_le_mul_of_nonneg_left hNu hW0
    have h7 := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ ((mkFr P p A D).Dm : ℤ))
    simp only [tauOk, Bool.and_eq_true, leB_iff] at hτ
    have h8 := hτ.1
    rw [← Int.cast_le (R := ℝ)] at h8
    simp only [add_eq, mul_eq, sub_eq, Int.ofNat_eq_natCast] at h8
    push_cast at h8
    have e2 : (mkFr P p A D).D = D := rfl
    rw [e2] at h8
    linarith
  have hfin := key.trans htol
  have h9 : |(D : ℝ) * P.S - ((dot (mkCand P (mkFr P p A D) (vec c t j)).l
      (mkCand P (mkFr P p A D) (vec c t j)).v : ℤ) : ℝ)| ≤ τ := by
    rw [mul_comm] at hfin
    exact le_of_mul_le_mul_left hfin (by linarith)
  exact_mod_cast h9

/-! ## Arithmetic modulo `2 ^ 160` -/

theorem rs_cast (x : ℤ) : ((rs x : ℕ) : ZMod Md) = (x : ZMod Md) := by
  have h : ((rs x : ℕ) : ℤ) = x % (Md : ℤ) := by
    unfold rs
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h2 : ((rs x : ℕ) : ZMod Md) = (((rs x : ℕ) : ℤ) : ZMod Md) := by push_cast; rfl
  rw [h2, h, ZMod.intCast_mod]

theorem nthN_rsL : ∀ (l : List ℤ) (a : ℕ), nthN (rsL l) a = rs (nth l a)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, a + 1 => nthN_rsL l a

theorem mod_cast' (n : ℕ) : ((Nat.mod n Md : ℕ) : ZMod Md) = (n : ZMod Md) := ZMod.natCast_mod n Md

/-- A number that is known modulo `Md` and lies in a short interval. -/
theorem fast_le {n w : ℕ} {x : ℤ} (h : ((n : ℕ) : ZMod Md) = (x : ZMod Md)) (h0 : 0 ≤ x) (h1 : x ≤ w) (h2 : w < Md) :
    Nat.ble (Nat.mod n Md) w = true := by
  rw [Nat.ble_eq]
  have h3 : ((n : ℤ) : ZMod Md) = (x : ZMod Md) := by rw [← h]; push_cast; rfl
  rw [ZMod.intCast_eq_intCast_iff'] at h3
  have h4 : x % (Md : ℤ) = x := Int.emod_eq_of_lt h0 (by omega)
  have h5 : ((Nat.mod n Md : ℕ) : ℤ) = (n : ℤ) % (Md : ℤ) := Int.natCast_mod n Md
  rw [h4] at h3
  omega

end HE.Frame
