module

public import HE.WedgeRel
public import HE.FourPointWedgeFast

/-!
# The table of the wedge kernels

The nested lists of `HE.FourPointWedgeFast` contain the values `V_β`: every element is related to the element of the family `wV`. The relation is
arbitrary, so the same proof serves the table of the pairs and the table of the first components, over every type.
-/

@[expose] public section

namespace HE.FP

section

variable {A P : Type} [Add A] [Mul A] [Sub A] [IntCast A] {ρ : A × A → P → Prop} {z o : P} {st : Stp P} {w : Wd A}

/-- The values of a family at the exponents of degree `K - d`, zero outside. -/
def E (d K : ℕ) (F : Fam A) (i j l : ℕ) : A × A := if i + j + l + d ≤ K then F i j l (K - (i + j + l + d)) else zP

/-- The steps are compatible with the relation. -/
structure SR (ρ : A × A → P → Prop) (w : Wd A) (z o : P) (st : Stp P) : Prop where
  z : ρ zP z
  o : ρ (((1 : Int) : A), ((0 : Int) : A)) o
  st : ∀ {p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 : A × A} {p0' p1' p2' p3' q00' q11' q22' q33' q01' q23' q02' q13' q03' q12' : P},
    ρ p0 p0' → ρ p1 p1' → ρ p2 p2' → ρ p3 p3' → ρ q00 q00' → ρ q11 q11' → ρ q22 q22' → ρ q33 q33' → ρ q01 q01' → ρ q23 q23' → ρ q02 q02' →
    ρ q13 q13' → ρ q03 q03' → ρ q12 q12' →
    ρ (wst w p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12) (st p0' p1' p2' p3' q00' q11' q22' q33' q01' q23' q02' q13' q03' q12')

/-- The elements of a list are related to the values of a function from `l` on. -/
def RR (ρ : A × A → P → Prop) (z : P) (u : ℕ → A × A) (l : ℕ) (L : List P) : Prop := ∀ r, ρ (u (l + r)) (L.getD r z)

theorem RR.hd {u : ℕ → A × A} {l : ℕ} {L : List P} (h : RR ρ z u l L) : ρ (u l) (hdz z L) := by
  have := h 0
  cases L <;> exact this

theorem RR.tl {u : ℕ → A × A} {l : ℕ} {L : List P} (h : RR ρ z u l L) : RR ρ z u (l + 1) L.tail := by
  intro r
  have := h (r + 1)
  rw [show l + (r + 1) = l + 1 + r by omega] at this
  cases L <;> exact this

/-- The shift of a function. -/
def dl (u : ℕ → A × A) : ℕ → A × A
  | 0 => zP
  | l + 1 => u l

theorem gRow_spec (h : SR ρ w z o st) {u0 u1 u3 v0 v1 v v01 w0 w1 : ℕ → A × A} : ∀ (n l : ℕ) {P0 P1 P2 Q00 Q11 Q Q01 Q0 Q1 : List P}
    {p q2 q1 a b : P}, RR ρ z u0 l P0 → RR ρ z u1 l P1 → RR ρ z u3 l P2 → RR ρ z v0 l Q00 → RR ρ z v1 l Q11 → RR ρ z v l Q → RR ρ z v01 l Q01 →
    RR ρ z w0 l Q0 → RR ρ z w1 l Q1 → ρ (dl u3 l) p → ρ (dl (dl v) l) q2 → ρ (dl v l) q1 → ρ (dl w0 l) a → ρ (dl w1 l) b → ∀ r,
    ρ (if r < n then wst w (u0 (l + r)) (u1 (l + r)) (dl u3 (l + r)) (u3 (l + r)) (v0 (l + r)) (v1 (l + r)) (dl (dl v) (l + r)) (v (l + r))
      (v01 (l + r)) (dl v (l + r)) (dl w0 (l + r)) (w1 (l + r)) (w0 (l + r)) (dl w1 (l + r)) else zP)
      ((gRow z st n P0 P1 P2 Q00 Q11 Q Q01 Q0 Q1 p q2 q1 a b).getD r z)
  | 0, l, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r => by
    rw [if_neg (by omega)]; exact h.z
  | n + 1, l, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h3, k0, k1, k, k01, m0, m1, hp, hq2, hq1, ha, hb, 0 => by
    rw [if_pos (by omega)]
    exact h.st h0.hd h1.hd hp h3.hd k0.hd k1.hd hq2 k.hd k01.hd hq1 ha m1.hd m0.hd hb
  | n + 1, l, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h3, k0, k1, k, k01, m0, m1, hp, hq2, hq1, ha, hb, r + 1 => by
    have := gRow_spec h n (l + 1) h0.tl h1.tl h3.tl k0.tl k1.tl k.tl k01.tl m0.tl m1.tl h3.hd hq1 k.hd m0.hd m1.hd r
    rw [show l + 1 + r = l + (r + 1) by omega] at this
    simp only [Nat.add_lt_add_iff_right]
    exact this

/-! ## The levels -/

/-- A level contains the values of a family. -/
def LR (ρ : A × A → P → Prop) (z : P) (d K : ℕ) (F : Fam A) (L : Lv P) : Prop := ∀ i j, RR ρ z (fun l => E d K F i j l) 0 (gr L i j)

theorem LR.up {d K : ℕ} {F : Fam A} {L : Lv P} (h : LR ρ z d K F L) : LR ρ z (d + 1) (K + 1) F L := by
  intro i j r
  have := h i j r
  have e : E (d + 1) (K + 1) F i j (0 + r) = E d K F i j (0 + r) := by
    unfold E
    by_cases c : i + j + (0 + r) + d ≤ K
    · rw [if_pos c, if_pos (by omega)]; congr 1 <;> omega
    · rw [if_neg c, if_neg (by omega)]
  dsimp only at this ⊢
  rw [e]
  exact this

/-- The shifts of a function of three indices. -/
def es (e : ℕ → ℕ → ℕ → A × A) : ℕ → ℕ → ℕ → A × A
  | 0, _, _ => zP
  | i + 1, j, l => e i j l
def et (e : ℕ → ℕ → ℕ → A × A) : ℕ → ℕ → ℕ → A × A
  | _, 0, _ => zP
  | i, j + 1, l => e i j l

theorem RR.nil (hz : ρ zP z) (l : ℕ) : RR ρ z (fun _ => zP) l [] := fun _ => hz

section shifts

variable {d K : ℕ} {F : Fam A} {L : Lv P}

theorem LR.s (hz : ρ zP z) (h : LR ρ z d K F L) : ∀ i j, RR ρ z (fun l => es (E d K F) i j l) 0 (grs L i j)
  | 0, _ => RR.nil hz 0
  | i + 1, j => h i j
theorem LR.t (hz : ρ zP z) (h : LR ρ z d K F L) : ∀ i j, RR ρ z (fun l => et (E d K F) i j l) 0 (grt L i j)
  | _, 0 => RR.nil hz 0
  | i, j + 1 => h i j
theorem LR.ss (hz : ρ zP z) (h : LR ρ z d K F L) : ∀ i j, RR ρ z (fun l => es (es (E d K F)) i j l) 0 (grss L i j)
  | 0, _ => RR.nil hz 0
  | i + 1, j => h.s hz i j
theorem LR.sht (hz : ρ zP z) (h : LR ρ z d K F L) : ∀ i j, RR ρ z (fun l => es (et (E d K F)) i j l) 0 (grst L i j)
  | 0, _ => RR.nil hz 0
  | i + 1, j => h.t hz i j
theorem LR.tt (hz : ρ zP z) (h : LR ρ z d K F L) : ∀ i j, RR ρ z (fun l => et (et (E d K F)) i j l) 0 (grtt L i j)
  | _, 0 => RR.nil hz 0
  | i, j + 1 => h.t hz i j

end shifts

theorem nth_range {α : Type} (f : ℕ → List α) (n i : ℕ) : nth ((List.range n).map f) i = if i < n then f i else [] := by
  have h : ∀ (l : List (List α)) (i : ℕ), nth l i = l.getD i [] := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons x l ih => intro i; cases i with
      | zero => rfl
      | succ i => exact ih i
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases c : i < n
  · rw [List.getElem?_range c, if_pos c]; rfl
  · rw [List.getElem?_eq_none (by simpa using c), if_neg c]; rfl

theorem gLv_spec (h : SR ρ w z o st) {F G : Fam A} {K : ℕ} {L M : Lv P} (hL : LR ρ z 1 K F L) (hM : LR ρ z 2 K G M) :
    LR ρ z 0 K (wstep w F G) (gLv z st K L M) := by
  intro i j r
  dsimp only
  rw [Nat.zero_add]
  unfold gr gLv
  rw [nth_range]
  by_cases hi : i < K + 1
  swap
  · rw [if_neg hi, E, if_neg (by omega)]; exact h.z
  rw [if_pos hi, nth_range]
  by_cases hj : j < K + 1 - i
  swap
  · rw [if_neg hj, E, if_neg (by omega)]; exact h.z
  rw [if_pos hj]
  have := gRow_spec h (K + 1 - i - j) 0 (hL.s h.z i j) (hL.t h.z i j) (hL i j) (hM.ss h.z i j) (hM.tt h.z i j) (hM i j) (hM.sht h.z i j)
    (hM.s h.z i j) (hM.t h.z i j) h.z h.z h.z h.z h.z r
  rw [Nat.zero_add] at this
  refine Eq.subst (motive := fun x => ρ x _) ?_ this
  by_cases hr : r < K + 1 - i - j
  swap
  · rw [if_neg hr, E, if_neg (by omega)]
  have hs : i + j + r ≤ K := by omega
  have e0 : E 0 K (wstep w F G) i j r = wstep w F G i j r (K - (i + j + r)) := by unfold E; rw [if_pos (by omega)]; rfl
  rw [if_pos hr, e0]
  clear this hi hj hr hL hM
  unfold wstep
  congr 1
  · cases i with
    | zero => rfl
    | succ i => simp only [es, E, sh0]; rw [if_pos (by omega)]; congr 1 <;> omega
  · cases j with
    | zero => rfl
    | succ i => simp only [et, E, sh1]; rw [if_pos (by omega)]; congr 1 <;> omega
  · cases r with
    | zero => rfl
    | succ i => simp only [dl, E, sh2]; rw [if_pos (by omega)]; congr 1 <;> omega
  · generalize e : K - (i + j + r) = d
    cases d with
    | zero => simp only [E, sh3]; rw [if_neg (by omega)]
    | succ i => simp only [E, sh3]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases i with _ | _ | i
    · rfl
    · rfl
    · simp only [es, E, sh0]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases j with _ | _ | j
    · rfl
    · rfl
    · simp only [et, E, sh1]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases r with _ | _ | r
    · rfl
    · rfl
    · simp only [dl, E, sh2]; rw [if_pos (by omega)]; congr 1 <;> omega
  · generalize e : K - (i + j + r) = d
    rcases d with _ | _ | d
    · simp only [E, sh3]; rw [if_neg (by omega)]
    · simp only [E, sh3]; rw [if_neg (by omega)]
    · simp only [E, sh3]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases i with _ | i
    · rfl
    rcases j with _ | j
    · rfl
    simp only [es, et, E, sh0, sh1]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases r with _ | r
    · rfl
    generalize e : K - (i + j + (r + 1)) = d
    rcases d with _ | d
    · simp only [dl, E, sh2, sh3]; rw [if_neg (by omega)]
    · simp only [dl, E, sh2, sh3]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases r with _ | r
    · rcases i with _ | i <;> rfl
    rcases i with _ | i
    · rfl
    simp only [es, dl, E, sh0, sh2]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases j with _ | j
    · rfl
    generalize e : K - (i + (j + 1) + r) = d
    rcases d with _ | d
    · simp only [et, E, sh1, sh3]; rw [if_neg (by omega)]
    · simp only [et, E, sh1, sh3]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases i with _ | i
    · rfl
    generalize e : K - (i + 1 + j + r) = d
    rcases d with _ | d
    · simp only [es, E, sh0, sh3]; rw [if_neg (by omega)]
    · simp only [es, E, sh0, sh3]; rw [if_pos (by omega)]; congr 1 <;> omega
  · rcases r with _ | r
    · rcases j with _ | j <;> rfl
    rcases j with _ | j
    · rfl
    simp only [et, dl, E, sh1, sh2]; rw [if_pos (by omega)]; congr 1 <;> omega

theorem gGo_spec (h : SR ρ w z o st) : ∀ (n k : ℕ) {K L : Lv P}, LR ρ z 0 k (wV w k).1 K → LR ρ z 0 (k + 1) (wV w k).2 L → ∀ q < n,
    LR ρ z 0 (k + q) (wV w (k + q)).1 ((gGo z st n k K L).getD q [])
  | 0, _, _, _, _, _, q, hq => absurd hq (by omega)
  | n + 1, k, K, L, h1, h2, 0, _ => h1
  | n + 1, k, K, L, h1, h2, q + 1, hq => by
    have := gGo_spec h n (k + 1) (K := L) (L := gLv z st (k + 2) L K) h2 (gLv_spec h h2.up h1.up.up) q (by omega)
    rw [show k + 1 + q = k + (q + 1) by omega] at this
    exact this

theorem gTab_spec (h : SR ρ w z o st) {M k : ℕ} (hk : k ≤ M) : LR ρ z 0 k (wV w k).1 ((gTab z o st M).getD k []) := by
  have h0 : LR ρ z 0 0 (wV w 0).1 [[[o]]] := by
    intro i j r
    dsimp only
    rcases i with _ | i
    · rcases j with _ | j
      · rcases r with _ | r
        · exact h.o
        · rw [E, if_neg (by omega)]; exact h.z
      · rw [E, if_neg (by omega)]; exact h.z
    · rw [E, if_neg (by omega)]; exact h.z
  have h1 : LR ρ z 2 1 (fun _ _ _ _ => zP : Fam A) ([] : Lv P) := by
    intro i j r
    dsimp only
    have : E 2 1 (fun _ _ _ _ => zP : Fam A) i j (0 + r) = zP := by unfold E; split <;> rfl
    rw [this]
    exact h.z
  have := gGo_spec h (M + 1) 0 h0 (gLv_spec h h0.up h1) k (by omega)
  rw [Nat.zero_add] at this
  exact this

/-- The elements of the table. -/
theorem g3_spec (h : SR ρ w z o st) {M k : ℕ} (hk : k ≤ M) (i j l : ℕ) : ρ (E 0 k (wV w k).1 i j l) (g3 z ((gTab z o st M).getD k []) i j l) := by
  have := gTab_spec h hk i j l
  dsimp only at this
  rw [Nat.zero_add] at this
  exact this

end

end HE.FP
