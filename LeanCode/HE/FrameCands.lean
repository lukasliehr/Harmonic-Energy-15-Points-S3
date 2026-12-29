module

public import HE.FrameCast

/-!
# The colour types of four points: the list of the possible further points

`Colouring P y c`: the points `y` have the colours `c`. For four points `t` of a colour type and a certificate, every further
point occurs in the list of the checker.
-/

@[expose] public section

namespace HE.Frame

open Finset

/-- The scaled inner products of the points `y` are close to the values of the colours `c`. -/
structure Colouring (P : Par) {N : ℕ} (y : Fin N → Fin 4 → ℝ) (c : Fin N → Fin N → ℕ) : Prop where
  hN : P.N = N
  unit : ∀ i, ip (y i) (y i) = 1
  symm : ∀ i j, c i j = c j i
  lt : ∀ i j, i ≠ j → c i j < P.V.length
  near : ∀ i j, i ≠ j → |(P.S : ℝ) * ip (y i) (y j) - ((nth P.V (c i j) : ℤ) : ℝ)| ≤ ((nth P.r (c i j) : ℤ) : ℝ)

/-- The four points `t` have the colour type `p`. -/
structure IsFrame {N : ℕ} (c : Fin N → Fin N → ℕ) (t : Fin 4 → Fin N) (p : Pat) : Prop where
  inj : Function.Injective t
  col : ∀ i j, i ≠ j → c (t i) (t j) = patCol p i j

/-- The colours of a further point. -/
def vec {N : ℕ} (c : Fin N → Fin N → ℕ) (t : Fin 4 → Fin N) (j : Fin N) : U4 := ⟨c (t 0) j, c (t 1) j, c (t 2) j, c (t 3) j⟩

theorem vals_vec {N : ℕ} (c : Fin N → Fin N → ℕ) (t : Fin 4 → Fin N) (j : Fin N) (l : List ℤ) (i : Fin 4) :
    qr (vals l (vec c t j)) i = ((nth l (c (t i) j) : ℤ) : ℝ) := by
  fin_cases i <;> rfl

theorem vec_inj {N : ℕ} {c : Fin N → Fin N → ℕ} {t : Fin 4 → Fin N} {j k : Fin N} (h : vec c t j = vec c t k) (i : Fin 4) :
    c (t i) j = c (t i) k := by
  simp only [vec, U4.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

variable {P : Par} {N : ℕ} {y : Fin N → Fin 4 → ℝ} {c : Fin N → Fin N → ℕ} {t : Fin 4 → Fin N} {p : Pat}
  {A : Q4 × Q4 × Q4 × Q4} {D : ℤ}

/-- The column sums of `|A|`. -/
theorem cs_cast (h1 : isSymm A = true) (i : Fin 4) : qr (mkFr P p A D).cs i = ∑ j, |mr A j i| := by
  have e : ∀ i, qr (mkFr P p A D).cs i = ∑ j, |mr A i j| := by
    intro i
    have k : ∀ x : Q4, ((sumQ (abQ x) : ℤ) : ℝ) = ∑ j, |qr x j| := fun x => by
      rw [sumQ_cast]
      exact sum_congr rfl fun j _ => abQ_cast x j
    fin_cases i
    · exact k A.1
    · exact k A.2.1
    · exact k A.2.2.1
    · exact k A.2.2.2
  rw [e]
  exact sum_congr rfl fun j _ => by rw [symm_cast A h1 i j]

theorem good_of (hc : Colouring P y c) (ht : IsFrame c t p) (h1 : isSymm A = true)
    (h2 : isInv A (rows P.V P.S p) D = true) (h3 : 1 ≤ (mkFr P p A D).Dm) :
    Good P.S (fun i => y (t i)) (mr (rows P.V P.S p)) (mr A) (mr (rows P.r 0 p)) D (mkFr P p A D).Dm where
  inv := fun j k => by
    rw [← inv_cast A _ D h2 j k]
    exact sum_congr rfl fun i _ => by rw [rows_symm P.V P.S p i k]
  symm := symm_cast A h1
  err := fun i k => by
    rw [rows_cast, rows_cast]
    by_cases h : i = k
    · subst h
      rw [if_pos rfl, if_pos rfl, hc.unit]
      simp
    · rw [if_neg h, if_neg h, ← ht.col i k h]
      exact hc.near _ _ fun e => h (ht.inj e)
  pos := by
    have : (1 : ℝ) ≤ ((mkFr P p A D).Dm : ℤ) := by exact_mod_cast h3
    linarith
  small := fun k => by
    have e : ((D : ℤ) : ℝ) - ((mkFr P p A D).Dm : ℤ) = ((maxQ (app (rows P.r 0 p) (mkFr P p A D).cs) : ℤ) : ℝ) := by
      have : (mkFr P p A D).Dm = D - maxQ (app (rows P.r 0 p) (mkFr P p A D).cs) := rfl
      rw [this]
      push_cast
      ring
    rw [e]
    refine le_trans (le_of_eq ?_) (le_maxQ _ k)
    rw [app_cast, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [cs_cast h1, ← sum_mul, rows_symm P.r 0 p i k, mul_comm]

/-- The tolerance for the pair of two further points. -/
theorem prod_cand (hc : Colouring P y c) (ht : IsFrame c t p) (h1 : isSymm A = true)
    (h2 : isInv A (rows P.V P.S p) D = true) (h3 : 1 ≤ (mkFr P p A D).Dm) (hD : 0 ≤ D) {j j' : Fin N} (hj : ∀ i, t i ≠ j)
    (hj' : ∀ i, t i ≠ j') :
    |(D : ℝ) * (P.S * ip (y j) (y j')) - ((dot (mkCand P (mkFr P p A D) (vec c t j)).l
        (mkCand P (mkFr P p A D) (vec c t j')).v : ℤ) : ℝ)| * ((mkFr P p A D).Dm : ℤ)
      ≤ ((tol P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) (mkCand P (mkFr P p A D) (vec c t j')) : ℤ) : ℝ) := by
  have hg := good_of hc ht h1 h2 h3
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  have hl : ∀ k (u : U4), qr (mkCand P (mkFr P p A D) u).l k = ∑ i, mr A k i * qr (vals P.V u) i := fun k u => app_cast _ _ _
  have key := hg.product hD' (y j) (y j') (qr (vals P.V (vec c t j))) (qr (vals P.r (vec c t j)))
    (qr (vals P.V (vec c t j'))) (qr (vals P.r (vec c t j'))) (qr (mkCand P (mkFr P p A D) (vec c t j)).l)
    ((mkCand P (mkFr P p A D) (vec c t j)).W : ℤ) ((mkCand P (mkFr P p A D) (vec c t j')).Nu : ℤ)
    (fun i => by rw [vals_vec, vals_vec]; exact hc.near _ _ (hj i))
    (fun i => by rw [vals_vec, vals_vec]; exact hc.near _ _ (hj' i)) (fun k => hl k _)
    (fun k => by
      have h := le_maxQ ⟨Int.add (app (rows P.r 0 p) (abQ (mkCand P (mkFr P p A D) (vec c t j)).l)).a
          (Int.mul D (vals P.r (vec c t j)).a), Int.add (app (rows P.r 0 p) (abQ (mkCand P (mkFr P p A D) (vec c t j)).l)).b
          (Int.mul D (vals P.r (vec c t j)).b), Int.add (app (rows P.r 0 p) (abQ (mkCand P (mkFr P p A D) (vec c t j)).l)).c
          (Int.mul D (vals P.r (vec c t j)).c), Int.add (app (rows P.r 0 p) (abQ (mkCand P (mkFr P p A D) (vec c t j)).l)).d
          (Int.mul D (vals P.r (vec c t j)).d)⟩ k
      refine le_trans (le_of_eq ?_) h
      have e : ∀ (a b : Q4), qr ⟨Int.add a.a (Int.mul D b.a), Int.add a.b (Int.mul D b.b), Int.add a.c (Int.mul D b.c),
          Int.add a.d (Int.mul D b.d)⟩ k = qr a k + D * qr b k := by
        intro a b
        fin_cases k <;> simp [qr, add_eq, mul_eq]
      rw [e, app_cast]
      congr 1
      exact sum_congr rfl fun i _ => by rw [abQ_cast, rows_symm P.r 0 p i k, mul_comm])
    (by
      have e : (((mkCand P (mkFr P p A D) (vec c t j')).Nu : ℤ) : ℝ)
          = ∑ k, |qr (mkCand P (mkFr P p A D) (vec c t j')).l k|
            + ∑ i, qr (mkFr P p A D).cs i * qr (vals P.r (vec c t j')) i := by
        have : (mkCand P (mkFr P p A D) (vec c t j')).Nu
            = sumQ (abQ (mkCand P (mkFr P p A D) (vec c t j')).l) + dot (mkFr P p A D).cs (vals P.r (vec c t j')) := rfl
        rw [this, Int.cast_add, sumQ_cast, dot_cast]
        congr 1
        exact sum_congr rfl fun k _ => abQ_cast _ k
      rw [e]
      refine le_of_eq ?_
      congr 1
      · exact sum_congr rfl fun k _ => by rw [hl]
      · rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [cs_cast h1, sum_mul])
  rw [dot_cast]
  refine key.trans (le_of_eq ?_)
  have e : tol P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) (mkCand P (mkFr P p A D) (vec c t j'))
      = (mkCand P (mkFr P p A D) (vec c t j)).W * (mkCand P (mkFr P p A D) (vec c t j')).Nu
        + (mkFr P p A D).Dm * dot (abQ (mkCand P (mkFr P p A D) (vec c t j)).l) (vals P.r (vec c t j')) := rfl
  rw [e, Int.cast_add, Int.cast_mul, Int.cast_mul, dot_cast]
  congr 2
  exact sum_congr rfl fun i _ => by rw [abQ_cast]

theorem near_true (hc : Colouring P y c) (ht : IsFrame c t p) (h1 : isSymm A = true)
    (h2 : isInv A (rows P.V P.S p) D = true) (h3 : 1 ≤ (mkFr P p A D).Dm) (hD : 0 ≤ D) {j j' : Fin N} (hj : ∀ i, t i ≠ j)
    (hj' : ∀ i, t i ≠ j') (x e : ℤ) (hx : |(P.S : ℝ) * ip (y j) (y j') - x| ≤ e) :
    near P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) (mkCand P (mkFr P p A D) (vec c t j')) x e = true := by
  have h := prod_cand hc ht h1 h2 h3 hD hj hj'
  have hDm : (0 : ℝ) ≤ ((mkFr P p A D).Dm : ℤ) := by exact_mod_cast (by omega : 0 ≤ (mkFr P p A D).Dm)
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  unfold near
  rw [leB_iff]
  have e0 : (mkFr P p A D).D = D := rfl
  rw [← Int.cast_le (R := ℝ), add_eq, mul_eq, mul_eq, mul_eq, mul_eq, sub_eq, ab_eq, e0]
  push_cast
  generalize ((dot (mkCand P (mkFr P p A D) (vec c t j)).l (mkCand P (mkFr P p A D) (vec c t j')).v : ℤ) : ℝ) = L at h ⊢
  have h4 : |(D : ℝ) * x - L| ≤ |(D : ℝ) * (P.S * ip (y j) (y j')) - L| + D * e := by
    have : (D : ℝ) * x - L = (D * (P.S * ip (y j) (y j')) - L) - D * (P.S * ip (y j) (y j') - x) := by ring
    rw [this]
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_nonneg hD']
    exact mul_le_mul_of_nonneg_left hx hD'
  have h5 := mul_le_mul_of_nonneg_right h4 hDm
  linarith

theorem self_true (hc : Colouring P y c) (ht : IsFrame c t p) (h1 : isSymm A = true)
    (h2 : isInv A (rows P.V P.S p) D = true) (h3 : 1 ≤ (mkFr P p A D).Dm) (hD : 0 ≤ D) {j : Fin N} (hj : ∀ i, t i ≠ j) :
    self P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) = true :=
  near_true hc ht h1 h2 h3 hD hj hj _ _ (by rw [hc.unit]; simp)

theorem comp_true (hc : Colouring P y c) (ht : IsFrame c t p) (h1 : isSymm A = true)
    (h2 : isInv A (rows P.V P.S p) D = true) (h3 : 1 ≤ (mkFr P p A D).Dm) (hD : 0 ≤ D) {j j' : Fin N} (hj : ∀ i, t i ≠ j)
    (hj' : ∀ i, t i ≠ j') (hne : j ≠ j') :
    comp P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) (mkCand P (mkFr P p A D) (vec c t j')) (c j j') = true :=
  near_true hc ht h1 h2 h3 hD hj hj' _ _ (hc.near _ _ hne)

/-- Different points have different colours, if the test `dist` is passed. -/
theorem eq_of_vec (hc : Colouring P y c) (ht : IsFrame c t p) (h1 : isSymm A = true)
    (h2 : isInv A (rows P.V P.S p) D = true) (h3 : 1 ≤ (mkFr P p A D).Dm) (hD : 0 ≤ D)
    (hv : ∀ a < P.V.length, nth P.V a + nth P.r a ≤ P.vm) {j j' : Fin N} (hj : ∀ i, t i ≠ j)
    (hj' : ∀ i, t i ≠ j') (hd : dist P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) = true)
    (he : vec c t j = vec c t j') : j = j' := by
  by_contra hne
  have k1 := prod_cand hc ht h1 h2 h3 hD hj hj
  have k2 := prod_cand hc ht h1 h2 h3 hD hj hj'
  rw [← he] at k2
  have hDm : (0 : ℝ) ≤ ((mkFr P p A D).Dm : ℤ) := by exact_mod_cast (by omega : 0 ≤ (mkFr P p A D).Dm)
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  unfold dist at hd
  rw [leB_iff] at hd
  have e0 : (mkFr P p A D).D = D := rfl
  rw [← Int.cast_le (R := ℝ), add_eq, mul_eq, mul_eq, mul_eq, sub_eq, e0] at hd
  push_cast at hd
  rw [hc.unit, mul_one] at k1
  have hS : (P.S : ℝ) * ip (y j) (y j') ≤ P.vm := by
    have n1 := (abs_le.1 (hc.near j j' hne)).2
    have n2 : ((nth P.V (c j j') : ℤ) : ℝ) + ((nth P.r (c j j') : ℤ) : ℝ) ≤ P.vm := by
      exact_mod_cast hv _ (hc.lt j j' hne)
    linarith
  generalize ((dot (mkCand P (mkFr P p A D) (vec c t j)).l (mkCand P (mkFr P p A D) (vec c t j)).v : ℤ) : ℝ) = L at k1 k2
  generalize ((tol P (mkFr P p A D) (mkCand P (mkFr P p A D) (vec c t j)) (mkCand P (mkFr P p A D) (vec c t j)) : ℤ) : ℝ)
    = T at k1 k2 hd
  have m1 := mul_le_mul_of_nonneg_right (le_abs_self ((D : ℝ) * P.S - L)) hDm
  have m2 := mul_le_mul_of_nonneg_right (neg_abs_le ((D : ℝ) * (P.S * ip (y j) (y j')) - L)) hDm
  have m3 : 0 ≤ ((mkFr P p A D).Dm : ℝ) * (D * (P.vm - P.S * ip (y j) (y j'))) :=
    mul_nonneg hDm (mul_nonneg hD' (by linarith))
  nlinarith

end HE.Frame
