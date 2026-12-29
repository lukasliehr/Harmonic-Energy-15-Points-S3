module

public import HE.FrameFast
public import HE.FrameList

/-!
# The colour types of four points: the soundness of the checker

`found_of_checkAll`: if all colour types with a base colour `a` are accepted, and if one of the points has three neighbours of
the colour `a`, then the colours of all points are the colours of the model.
-/

@[expose] public section

namespace HE.Frame

open Finset

/-! ## The list of the possible points -/

section Cands

variable {P : Par} {F : Fr} {τ : ℕ}

/-- The two tests that a further point passes. -/
def Res (P : Par) (F : Fr) (τ : ℕ) (u : U4) : Prop :=
  |F.D * P.S - dot (mkCand P F u).l (mkCand P F u).v| ≤ τ ∧ self P F (mkCand P F u) = true

/-- The value of a colour modulo `Md`. -/
def vz (P : Par) (a : ℕ) : ZMod Md := (nth P.V a : ZMod Md)

theorem v_cast (a : ℕ) : ((nthN (mkFast P F τ).v a : ℕ) : ZMod Md) = vz P a := by
  have : (mkFast P F τ).v = rsL P.V := rfl
  rw [this, nthN_rsL, rs_cast]
  rfl

theorem two_cast (x : ℤ) : ((rs (Int.mul 2 x) : ℕ) : ZMod Md) = 2 * (x : ZMod Md) := by
  rw [rs_cast, mul_eq]
  push_cast
  rfl

theorem fast_true (hF : isSymm F.A = true) (hw : 2 * τ < Md) {a b c d q s : ℕ} (h : Res P F τ ⟨a, b, c, d⟩)
    (hq : (q : ZMod Md) = F.A.1.a * vz P a ^ 2 + F.A.2.1.b * vz P b ^ 2 + F.A.2.2.1.c * vz P c ^ 2
      + 2 * F.A.1.b * vz P a * vz P b + 2 * F.A.1.c * vz P a * vz P c + 2 * F.A.2.1.c * vz P b * vz P c)
    (hs : (s : ZMod Md) = 2 * F.A.1.d * vz P a + 2 * F.A.2.1.d * vz P b + 2 * F.A.2.2.1.d * vz P c) :
    Nat.ble (Nat.mod (Nat.add (Nat.add q (Nat.mul (nthN (mkFast P F τ).v d) (Nat.add s (Nat.mul (mkFast P F τ).a33
      (nthN (mkFast P F τ).v d))))) (mkFast P F τ).k) Md) (mkFast P F τ).w = true := by
  have hr := abs_le.1 h.1
  refine fast_le (x := dot (mkCand P F ⟨a, b, c, d⟩).l (mkCand P F ⟨a, b, c, d⟩).v + τ - F.D * P.S) ?_ (by linarith [hr.2]) ?_ hw
  · have e1 : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
    have e2 : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
    have e3 : (((mkFast P F τ).k : ℕ) : ZMod Md) = (τ : ZMod Md) - F.D * P.S := by
      have : (mkFast P F τ).k = rs (Int.sub (Int.ofNat τ) (Int.mul F.D P.S)) := rfl
      rw [this, rs_cast, sub_eq, mul_eq, Int.ofNat_eq_natCast]
      push_cast
      rfl
    have e4 : (((mkFast P F τ).a33 : ℕ) : ZMod Md) = F.A.2.2.2.d := rs_cast _
    simp only [e1, e2]
    push_cast
    rw [v_cast, e3, e4, hq, hs]
    simp only [isSymm, Bool.and_eq_true, eqI_iff] at hF
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hF
    have e5 : (mkCand P F ⟨a, b, c, d⟩).l = app F.A (vals P.V ⟨a, b, c, d⟩) := rfl
    have e6 : (mkCand P F ⟨a, b, c, d⟩).v = vals P.V ⟨a, b, c, d⟩ := rfl
    rw [e5, e6]
    simp only [dot_eq, app, vals, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, vz]
    push_cast
    ring
  · have : (((mkFast P F τ).w : ℕ) : ℤ) = 2 * τ := by
      have : (mkFast P F τ).w = 2 * τ := rfl
      rw [this]
      push_cast
      rfl
    rw [this]
    linarith [hr.1]

/-- What a loop does: the old elements are kept, the points of `R` are added, all elements pass the test `dist`. -/
def Adds (P : Par) (F : Fr) (acc L : List Cand) : Prop :=
  (∀ p ∈ acc, p ∈ L) ∧ ((∀ p ∈ acc, dist P F p = true) → ∀ p ∈ L, dist P F p = true)

theorem Adds.refl (acc : List Cand) : Adds P F acc acc := ⟨fun _ h => h, fun h => h⟩

theorem Adds.trans {l1 l2 l3 : List Cand} (h1 : Adds P F l1 l2) (h2 : Adds P F l2 l3) : Adds P F l1 l3 :=
  ⟨fun p h => h2.1 p (h1.1 p h), fun h => h2.2 (h1.2 h)⟩

variable (hF : isSymm F.A = true) (hw : 2 * τ < Md)

include hF hw

theorem candsD_spec {a b c q s : ℕ}
    (hq : (q : ZMod Md) = F.A.1.a * vz P a ^ 2 + F.A.2.1.b * vz P b ^ 2 + F.A.2.2.1.c * vz P c ^ 2
      + 2 * F.A.1.b * vz P a * vz P b + 2 * F.A.1.c * vz P a * vz P c + 2 * F.A.2.1.c * vz P b * vz P c)
    (hs : (s : ZMod Md) = 2 * F.A.1.d * vz P a + 2 * F.A.2.1.d * vz P b + 2 * F.A.2.2.1.d * vz P c) :
    ∀ (n : ℕ) (acc L : List Cand), candsD P F (mkFast P F τ) a b c q s n acc = some L →
      Adds P F acc L ∧ ∀ d < n, Res P F τ ⟨a, b, c, d⟩ → mkCand P F ⟨a, b, c, d⟩ ∈ L
  | 0, acc, L, h => by
    simp only [candsD, Option.some.injEq] at h
    subst h
    exact ⟨Adds.refl _, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
  | n + 1, acc, L, h => by
    have low : ∀ {acc' : List Cand}, Adds P F acc acc' → (Res P F τ ⟨a, b, c, n⟩ → mkCand P F ⟨a, b, c, n⟩ ∈ acc') →
        candsD P F (mkFast P F τ) a b c q s n acc' = some L →
        Adds P F acc L ∧ ∀ d < n + 1, Res P F τ ⟨a, b, c, d⟩ → mkCand P F ⟨a, b, c, d⟩ ∈ L := by
      intro acc' h1 h2 h3
      obtain ⟨k1, k2⟩ := candsD_spec hq hs n acc' L h3
      refine ⟨h1.trans k1, fun d hd hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | hd
      · exact k2 d hd hr
      · subst hd
        exact k1.1 _ (h2 hr)
    unfold candsD at h
    split at h
    · rw [withCand_eq] at h
      split at h
      · split at h
        · rename_i hd
          refine low ⟨fun p hp => List.mem_cons_of_mem _ hp, fun k p hp => ?_⟩ (fun _ => List.mem_cons_self) h
          rcases List.mem_cons.1 hp with hp | hp
          · rw [hp]; exact hd
          · exact k p hp
        · exact absurd h (by simp)
      · rename_i hn
        exact low (Adds.refl _) (fun hr => absurd hr.2 (by rw [hn]; simp)) h
    · rename_i hn
      exact low (Adds.refl _) (fun hr => absurd (fast_true hF hw hr hq hs) (by rw [hn]; simp)) h

theorem candsC_spec {a b q s2 s3 : ℕ}
    (hq : (q : ZMod Md) = F.A.1.a * vz P a ^ 2 + F.A.2.1.b * vz P b ^ 2 + 2 * F.A.1.b * vz P a * vz P b)
    (hs2 : (s2 : ZMod Md) = 2 * F.A.1.c * vz P a + 2 * F.A.2.1.c * vz P b)
    (hs3 : (s3 : ZMod Md) = 2 * F.A.1.d * vz P a + 2 * F.A.2.1.d * vz P b) :
    ∀ (n : ℕ) (acc L : List Cand), candsC P F (mkFast P F τ) a b q s2 s3 n acc = some L →
      Adds P F acc L ∧ ∀ c < n, ∀ d < P.V.length, Res P F τ ⟨a, b, c, d⟩ → mkCand P F ⟨a, b, c, d⟩ ∈ L
  | 0, acc, L, h => by
    simp only [candsC, Option.some.injEq] at h
    subst h
    exact ⟨Adds.refl _, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
  | n + 1, acc, L, h => by
    unfold candsC at h
    split at h
    · rename_i acc' h'
      simp only [frN_eq] at h'
      have e1 : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
      have e2 : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
      have a1 : (((mkFast P F τ).a22 : ℕ) : ZMod Md) = F.A.2.2.1.c := rs_cast _
      have a2 : (((mkFast P F τ).a23 : ℕ) : ZMod Md) = 2 * F.A.2.2.1.d := two_cast _
      obtain ⟨k1, k2⟩ := candsD_spec hF hw (by
          rw [mod_cast']
          simp only [e1, e2]
          push_cast
          rw [v_cast, hq, hs2, a1]
          ring) (by
          rw [mod_cast']
          simp only [e1, e2]
          push_cast
          rw [v_cast, hs3, a2]) _ _ _ h'
      obtain ⟨l1, l2⟩ := candsC_spec hq hs2 hs3 n acc' L h
      refine ⟨k1.trans l1, fun c hc d hd hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
      · exact l2 c hc d hd hr
      · subst hc
        exact l1.1 _ (k2 d hd hr)
    · exact absurd h (by simp)

theorem candsB_spec {a q s1 s2 s3 : ℕ}
    (hq : (q : ZMod Md) = F.A.1.a * vz P a ^ 2) (hs1 : (s1 : ZMod Md) = 2 * F.A.1.b * vz P a)
    (hs2 : (s2 : ZMod Md) = 2 * F.A.1.c * vz P a) (hs3 : (s3 : ZMod Md) = 2 * F.A.1.d * vz P a) :
    ∀ (n : ℕ) (acc L : List Cand), candsB P F (mkFast P F τ) a q s1 s2 s3 n acc = some L →
      Adds P F acc L ∧ ∀ b < n, ∀ c < P.V.length, ∀ d < P.V.length, Res P F τ ⟨a, b, c, d⟩ → mkCand P F ⟨a, b, c, d⟩ ∈ L
  | 0, acc, L, h => by
    simp only [candsB, Option.some.injEq] at h
    subst h
    exact ⟨Adds.refl _, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
  | n + 1, acc, L, h => by
    unfold candsB at h
    split at h
    · rename_i acc' h'
      simp only [frN_eq] at h'
      have e1 : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
      have e2 : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
      have a1 : (((mkFast P F τ).a11 : ℕ) : ZMod Md) = F.A.2.1.b := rs_cast _
      have a2 : (((mkFast P F τ).a12 : ℕ) : ZMod Md) = 2 * F.A.2.1.c := two_cast _
      have a3 : (((mkFast P F τ).a13 : ℕ) : ZMod Md) = 2 * F.A.2.1.d := two_cast _
      obtain ⟨k1, k2⟩ := candsC_spec hF hw (by
          rw [mod_cast']
          simp only [e1, e2]
          push_cast
          rw [v_cast, hq, hs1, a1]
          ring) (by
          rw [mod_cast']
          simp only [e1, e2]
          push_cast
          rw [v_cast, hs2, a2]) (by
          rw [mod_cast']
          simp only [e1, e2]
          push_cast
          rw [v_cast, hs3, a3]) _ _ _ h'
      obtain ⟨l1, l2⟩ := candsB_spec hq hs1 hs2 hs3 n acc' L h
      refine ⟨k1.trans l1, fun c hc d hd e he hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
      · exact l2 c hc d hd e he hr
      · subst hc
        exact l1.1 _ (k2 d hd e he hr)
    · exact absurd h (by simp)

theorem candsA_spec : ∀ (n : ℕ) (acc L : List Cand), candsA P F (mkFast P F τ) n acc = some L →
      Adds P F acc L ∧ ∀ a < n, ∀ b < P.V.length, ∀ c < P.V.length, ∀ d < P.V.length, Res P F τ ⟨a, b, c, d⟩ →
        mkCand P F ⟨a, b, c, d⟩ ∈ L
  | 0, acc, L, h => by
    simp only [candsA, Option.some.injEq] at h
    subst h
    exact ⟨Adds.refl _, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
  | n + 1, acc, L, h => by
    unfold candsA at h
    split at h
    · rename_i acc' h'
      simp only [frN_eq] at h'
      have e2 : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
      have a0 : (((mkFast P F τ).a00 : ℕ) : ZMod Md) = F.A.1.a := rs_cast _
      have a1 : (((mkFast P F τ).a01 : ℕ) : ZMod Md) = 2 * F.A.1.b := two_cast _
      have a2 : (((mkFast P F τ).a02 : ℕ) : ZMod Md) = 2 * F.A.1.c := two_cast _
      have a3 : (((mkFast P F τ).a03 : ℕ) : ZMod Md) = 2 * F.A.1.d := two_cast _
      obtain ⟨k1, k2⟩ := candsB_spec hF hw (by
          rw [mod_cast']
          simp only [e2]
          push_cast
          rw [v_cast, a0]
          ring) (by
          rw [mod_cast']
          simp only [e2]
          push_cast
          rw [v_cast, a1]) (by
          rw [mod_cast']
          simp only [e2]
          push_cast
          rw [v_cast, a2]) (by
          rw [mod_cast']
          simp only [e2]
          push_cast
          rw [v_cast, a3]) _ _ _ h'
      obtain ⟨l1, l2⟩ := candsA_spec n acc' L h
      refine ⟨k1.trans l1, fun c hc d hd e he f hf hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
      · exact l2 c hc d hd e he f hf hr
      · subst hc
        exact l1.1 _ (k2 d hd e he f hf hr)
    · exact absurd h (by simp)

end Cands

/-! ## One colour type -/

variable {P : Par} {N : ℕ} {y : Fin N → Fin 4 → ℝ} {c : Fin N → Fin N → ℕ} {t : Fin 4 → Fin N} {p : Pat}

theorem parOk_iff (h : parOk P = true) : Bdd P ∧ ∀ i j, i < P.N → j < P.N → modelCol P i j = modelCol P j i := by
  simp only [parOk, Bool.and_eq_true, leB_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨k1, k2, k3⟩ := bdd_nth h2 h3 h1
  refine ⟨⟨h2, h3, k1, k2, k3⟩, fun i j hi hj => ?_⟩
  have h5 := allBelow_of h4 hi
  have h6 := allBelow_of h5 hj
  exact Nat.eq_of_beq_eq_true h6

/-- The Gram matrix is positive semidefinite. -/
theorem imp_false (hS : 0 ≤ P.S) (hc : Colouring P y c) (ht : IsFrame c t p) (z : Q4)
    (h : check P p (.imp z) = true) : False := by
  simp only [check, leB_iff, add_eq] at h
  rw [← Int.cast_le (R := ℝ)] at h
  push_cast at h
  rw [dot_cast, dot_cast] at h
  have hS' : (0 : ℝ) ≤ P.S := by exact_mod_cast hS
  have h0 : 0 ≤ (P.S : ℝ) * ∑ k, (∑ i, qr z i * y (t i) k) ^ 2 := mul_nonneg hS' (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : (P.S : ℝ) * ∑ k, (∑ i, qr z i * y (t i) k) ^ 2
      = ∑ i, ∑ j, qr z i * qr z j * (P.S * ip (y (t i)) (y (t j))) := by
    have l1 : (P.S : ℝ) * ∑ k, (∑ i, qr z i * y (t i) k) ^ 2
        = ∑ k, ∑ i, ∑ j, (P.S : ℝ) * ((qr z i * y (t i) k) * (qr z j * y (t j) k)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => mul_sum _ _ _
    rw [l1, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [ip, mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have h2 : ∑ i, ∑ j, qr z i * qr z j * (P.S * ip (y (t i)) (y (t j)))
      ≤ ∑ i, ∑ j, (qr z i * qr z j * mr (rows P.V P.S p) i j + |qr z i| * |qr z j| * mr (rows P.r 0 p) i j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h3 : |(P.S : ℝ) * ip (y (t i)) (y (t j)) - mr (rows P.V P.S p) i j| ≤ mr (rows P.r 0 p) i j := by
      rw [rows_cast, rows_cast]
      by_cases e : i = j
      · subst e
        rw [if_pos rfl, if_pos rfl, hc.unit]
        simp
      · rw [if_neg e, if_neg e, ← ht.col i j e]
        exact hc.near _ _ fun e' => e (ht.inj e')
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (qr z i * qr z j))
    rw [← abs_mul] at h4
    have h5 := (le_abs_self _).trans h4
    rw [abs_mul] at h5
    linarith
  have h6 : ∑ i, ∑ j, (qr z i * qr z j * mr (rows P.V P.S p) i j + |qr z i| * |qr z j| * mr (rows P.r 0 p) i j)
      = ∑ i, qr z i * qr (app (rows P.V P.S p) z) i + ∑ i, qr (abQ z) i * qr (app (rows P.r 0 p) (abQ z)) i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [app_cast, app_cast, abQ_cast, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [abQ_cast]; ring
  linarith

/-- A colour type that is accepted by the checker. -/
theorem check_sound (hP : parOk P = true) (hS : 0 ≤ P.S) (hc : Colouring P y c) (ht : IsFrame c t p) (C : Cert)
    (h : check P p C = true) : Found P c := by
  obtain ⟨hb, hs⟩ := parOk_iff hP
  cases C with
  | imp z => exact (imp_false hS hc ht z h).elim
  | frame a1 a2 a3 a4 D τ s =>
    simp only [check, Bool.and_eq_true, leB_iff, withFr_eq, withFast_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hD⟩, ⟨h3, h4⟩, h5⟩ := h
    split at h5
    · rename_i L hL
      have hw : 2 * τ < Md := by
        simp only [tauOk, Bool.and_eq_true] at h4
        exact Nat.blt_eq.mp h4.2
      obtain ⟨k1, k2⟩ := candsA_spec (F := mkFr P p (a1, a2, a3, a4) D) h1 hw _ _ _ hL
      have hd : ∀ q ∈ L, dist P (mkFr P p (a1, a2, a3, a4) D) q = true := k1.2 (by simp)
      refine run_sound (F := mkFr P p (a1, a2, a3, a4) D) (t := t) ⟨hc.lt, hc.symm, ?_, ?_⟩ hc.hN ht.inj ht.col hs s L h5 hd ?_
      · intro j j' hj hj' hne
        exact comp_true hc ht h1 h2 h3 hD hj hj' hne
      · intro j j' hj hj' hdi he
        exact eq_of_vec hc ht h1 h2 h3 hD hb.hv hj hj' hdi he
      · intro j hj
        exact k2 _ (hc.lt _ _ (hj 0)) _ (hc.lt _ _ (hj 1)) _ (hc.lt _ _ (hj 2)) _ (hc.lt _ _ (hj 3))
          ⟨uniform hb hc ht h1 h2 h3 hD h4 hj, self_true hc ht h1 h2 h3 hD hj⟩
    · exact absurd h5 (by simp)

/-! ## All colour types -/

theorem loop23_spec {a c12 c13 : ℕ} : ∀ (k : ℕ) (l l' : List Cert), loop23 P a c12 c13 k l = some l' →
    ∀ j < k, ∃ C, check P ⟨a, a, a, c12, c13, c13 + j⟩ C = true
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, [], _, h, _, _ => by simp [loop23] at h
  | k + 1, C :: l, l', h, j, hj => by
    unfold loop23 at h
    simp only at h
    split at h
    · rename_i hC
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact loop23_spec k l l' h j hj
      · subst hj
        exact ⟨C, hC⟩
    · exact absurd h (by simp)

theorem loop13_spec {a c12 : ℕ} : ∀ (k : ℕ) (l l' : List Cert), loop13 P a c12 k l = some l' →
    ∀ i < k, ∀ j < P.V.length - (c12 + i), ∃ C, check P ⟨a, a, a, c12, c12 + i, c12 + i + j⟩ C = true
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, l, l', h, i, hi => by
    unfold loop13 at h
    split at h
    · rename_i l1 h1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact loop13_spec k l1 l' h i hi
      · subst hi
        exact fun j hj => loop23_spec _ _ _ h1 j hj
    · exact absurd h (by simp)

theorem checkAll_spec {a c12 : ℕ} {l : List Cert} (h : checkAll P a c12 l = true) : parOk P = true ∧
    ∀ c13 c23, c12 ≤ c13 → c13 ≤ c23 → c23 < P.V.length → ∃ C, check P ⟨a, a, a, c12, c13, c23⟩ C = true := by
  simp only [checkAll, Bool.and_eq_true] at h
  refine ⟨h.1, fun c13 c23 h1 h2 h3 => ?_⟩
  have h' := h.2
  split at h'
  · rename_i hl
    have := loop13_spec _ _ _ hl (c13 - c12) (by have : Nat.sub P.V.length c12 = P.V.length - c12 := rfl; omega) (c23 - c13)
      (by omega)
    have e1 : c12 + (c13 - c12) = c13 := by omega
    have e2 : c13 + (c23 - c13) = c23 := by omega
    rw [e1, e2] at this
    exact this
  · exact absurd h' (by simp)

theorem frame_of (hP : parOk P = true) (hS : 0 ≤ P.S) (hc : Colouring P y c) {a : ℕ}
    (H : ∀ c12 c13 c23, c12 ≤ c13 → c13 ≤ c23 → c23 < P.V.length → ∃ C, check P ⟨a, a, a, c12, c13, c23⟩ C = true)
    {x0 x1 x2 x3 : Fin N} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (c01 : c x0 x1 = a) (c02 : c x0 x2 = a) (c03 : c x0 x3 = a) (k1 : c x1 x2 ≤ c x1 x3) (k2 : c x1 x3 ≤ c x2 x3) :
    Found P c := by
  obtain ⟨C, hC⟩ := H _ _ _ k1 k2 (hc.lt _ _ h23)
  refine check_sound (t := ![x0, x1, x2, x3]) hP hS hc ⟨?_, ?_⟩ C hC
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero]
  · intro i j e
    have hs := hc.symm
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl e | skip
    · exact c01
    · exact c02
    · exact c03
    · exact (hs _ _).trans c01
    · rfl
    · rfl
    · exact (hs _ _).trans c02
    · exact hs _ _
    · rfl
    · exact (hs _ _).trans c03
    · exact hs _ _
    · exact hs _ _

/-- **The model is found**: all colour types with the base colour `a` are accepted, and the point `x0` has three neighbours of the
colour `a`. -/
theorem found_of (hS : 0 ≤ P.S) (hc : Colouring P y c) {a : ℕ} (hm : 0 < P.V.length)
    (H : ∀ c12 < P.V.length, ∃ l, checkAll P a c12 l = true) {x0 x1 x2 x3 : Fin N} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2)
    (h03 : x0 ≠ x3) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) (c01 : c x0 x1 = a) (c02 : c x0 x2 = a)
    (c03 : c x0 x3 = a) : Found P c := by
  have hP : parOk P = true := by
    obtain ⟨l, hl⟩ := H 0 hm
    exact (checkAll_spec hl).1
  have H' : ∀ c12 c13 c23, c12 ≤ c13 → c13 ≤ c23 → c23 < P.V.length → ∃ C, check P ⟨a, a, a, c12, c13, c23⟩ C = true := by
    intro c12 c13 c23 h1 h2 h3
    obtain ⟨l, hl⟩ := H c12 (by omega)
    exact (checkAll_spec hl).2 c13 c23 h1 h2 h3
  have G := fun x1 x2 x3 h01 h02 h03 h12 h13 h23 => frame_of (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) hP hS hc H' h01 h02 h03 h12 h13 h23
  have s12 := hc.symm x1 x2
  have s13 := hc.symm x1 x3
  have s23 := hc.symm x2 x3
  rcases le_total (c x1 x2) (c x1 x3) with e1 | e1 <;> rcases le_total (c x1 x3) (c x2 x3) with e2 | e2 <;>
    rcases le_total (c x1 x2) (c x2 x3) with e3 | e3
  · exact G x1 x2 x3 h01 h02 h03 h12 h13 h23 c01 c02 c03 e1 e2
  · exact G x1 x2 x3 h01 h02 h03 h12 h13 h23 c01 c02 c03 e1 e2
  · exact G x2 x1 x3 h02 h01 h03 h12.symm h23 h13 c02 c01 c03 (by omega) (by omega)
  · exact G x2 x3 x1 h02 h03 h01 h23 h12.symm h13.symm c02 c03 c01 (by omega) (by omega)
  · exact G x1 x3 x2 h01 h03 h02 h13 h12 h23.symm c01 c03 c02 (by omega) (by omega)
  · exact G x3 x1 x2 h03 h01 h02 h13.symm h23.symm h12 c03 c01 c02 (by omega) (by omega)
  · exact G x3 x2 x1 h03 h02 h01 h23.symm h13.symm h12.symm c03 c02 c01 (by omega) (by omega)
  · exact G x3 x2 x1 h03 h02 h01 h23.symm h13.symm h12.symm c03 c02 c01 (by omega) (by omega)

end HE.Frame
