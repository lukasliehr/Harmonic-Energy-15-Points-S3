module

public import HE.FourPointMain
public import HE.FourPointEval
public import HE.Final

/-!
# From the target polynomial to the lower bound with the penalty

The target polynomial is `κ (H - C W)`, rounded to integer coefficients. Here `H` is the polynomial that touches `1 / (2 - 2t)` at the
nodes `a` and takes its value at `-1`: `(2 - 2t) H = 1 - (1 + t) / 2 ∏ ((t - a) / (1 - a))²`, and `W = ∏ (t - v)²`.
`penaltyBound_of`: the bound for `N` points from the finite checks.
-/

@[expose] public section

namespace HE.FP

open Finset

/-! ## Polynomials with rational coefficients -/

/-- The value of a polynomial, the constant term first. -/
noncomputable def qev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => (c : ℝ) + x * qev l x

/-- The sum. -/
def qadd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: qadd p q

/-- The multiple. -/
def qsm (c : ℚ) (p : List ℚ) : List ℚ := p.map fun a => c * a

/-- The product. -/
def qmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => qadd (qsm a q) (0 :: qmul p q)

/-- The sum of the absolute values of the coefficients. -/
def qnrm : List ℚ → ℚ
  | [] => 0
  | c :: l => |c| + qnrm l

theorem qev_add : ∀ (p q : List ℚ) (x : ℝ), qev (qadd p q) x = qev p x + qev q x
  | [], q, x => by simp [qadd, qev]
  | a :: p, [], x => by simp [qadd, qev]
  | a :: p, b :: q, x => by simp only [qadd, qev, qev_add p q x]; push_cast; ring

theorem qev_sm (c : ℚ) : ∀ (p : List ℚ) (x : ℝ), qev (qsm c p) x = c * qev p x
  | [], x => by simp [qsm, qev]
  | a :: p, x => by
    have := qev_sm c p x
    simp only [qsm, List.map_cons, qev] at this ⊢
    rw [this]; push_cast; ring

theorem qev_mul : ∀ (p q : List ℚ) (x : ℝ), qev (qmul p q) x = qev p x * qev q x
  | [], q, x => by simp [qmul, qev]
  | a :: p, q, x => by simp only [qmul, qev_add, qev_sm, qev, qev_mul p q x]; push_cast; ring

theorem qev_le {x : ℝ} (hx : |x| ≤ 1) : ∀ p : List ℚ, |qev p x| ≤ qnrm p
  | [] => by simp [qev, qnrm]
  | c :: l => by
    simp only [qev, qnrm]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (qev_le hx l)

theorem pev_eq (x : ℝ) : ∀ l : List ℤ, pev l x = qev (l.map fun c : ℤ => (c : ℚ)) x
  | [] => by simp [pev, qev]
  | c :: l => by simp only [pev, qev, List.map_cons, pev_eq x l]; push_cast; ring

/-! ## The touching polynomial and the penalty -/

/-- `∏ ((t - a) / (1 - a))²` -/
def nodeP : List ℚ → List ℚ
  | [] => [1]
  | a :: l => qmul (qmul [-a / (1 - a), 1 / (1 - a)] [-a / (1 - a), 1 / (1 - a)]) (nodeP l)

/-- `∏ (t - v)²` -/
def penP : List ℚ → List ℚ
  | [] => [1]
  | v :: l => qmul (qmul [-v, 1] [-v, 1]) (penP l)

theorem nodeP_nonneg (x : ℝ) : ∀ l, 0 ≤ qev (nodeP l) x
  | [] => by simp [nodeP, qev]
  | a :: l => by rw [nodeP, qev_mul, qev_mul]; exact mul_nonneg (mul_self_nonneg _) (nodeP_nonneg x l)

theorem penP_eq (x : ℝ) : ∀ l, qev (penP l) x = pen l x
  | [] => by simp [penP, qev, pen]
  | v :: l => by
    have := penP_eq x l
    simp only [pen, List.map_cons, List.prod_cons] at this ⊢
    rw [penP, qev_mul, qev_mul, this]
    simp only [qev]
    push_cast
    ring

/-- All coefficients are zero. -/
def allZ : List ℚ → Bool
  | [] => true
  | c :: l => (c == 0) && allZ l

theorem qev_allZ (x : ℝ) : ∀ l, allZ l = true → qev l x = 0
  | [], _ => rfl
  | c :: l, h => by
    simp only [allZ, Bool.and_eq_true, beq_iff_eq] at h
    simp [qev, h.1, qev_allZ x l h.2]

/-- The test for the target: `H` is the touching polynomial, and `tgt` is `κ (H - C W)` up to coefficients with the sum `η`. -/
def tgtOk (nodes vs : List ℚ) (C κ η : ℚ) (H : List ℚ) (tgt : List ℤ) : Bool :=
  allZ (qadd (qadd (qmul [2, -2] H) [-1]) (qmul [1 / 2, 1 / 2] (nodeP nodes))) &&
    decide (qnrm (qadd (tgt.map fun c : ℤ => (c : ℚ)) (qsm (-κ) (qadd H (qsm (-C) (penP vs))))) ≤ η)

theorem tgt_le {nodes vs : List ℚ} {C κ η : ℚ} {H : List ℚ} {tgt : List ℤ} (h : tgtOk nodes vs C κ η H tgt = true) (hκ : 0 ≤ κ)
    {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) : pev tgt t ≤ κ * (1 / (2 - 2 * t) - C * pen vs t) + η := by
  simp only [tgtOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := qev_allZ t _ h.1
  have b := (le_abs_self _).trans ((qev_le (abs_le.2 ⟨h1, h2.le⟩) _).trans (Rat.cast_le (K := ℝ).2 h.2))
  rw [qev_add, qev_add, qev_mul, qev_mul] at a
  rw [qev_add, qev_sm, qev_add, qev_sm, penP_eq, ← pev_eq] at b
  simp only [qev] at a
  push_cast at a b
  have c : qev H t ≤ 1 / (2 - 2 * t) := by
    rw [le_div_iff₀ (by linarith)]
    have := mul_nonneg (show 0 ≤ (1 + t) / 2 by linarith) (nodeP_nonneg t nodes)
    linarith
  have d := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ κ by exact_mod_cast hκ)
  linarith

/-! ## The bound -/

theorem sum_ne_eq {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j with j ≠ i, f i j = 2 * ∑ i, ∑ j with i < j, f i j := by
  have h : ∀ i, ∑ j with j ≠ i, f i j = ∑ j with i < j, f i j + ∑ j with j < i, f i j := by
    intro i
    rw [← sum_union (disjoint_filter.2 fun j _ h1 h2 => absurd h1 h2.asymm)]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    rw [or_comm]
    exact lt_or_lt_iff_ne.symm
  have h' : ∑ i, ∑ j with j < i, f i j = ∑ i, ∑ j with i < j, f i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, h', two_mul]

/-- The finite facts about a certificate for `N` points. -/
structure Good (C : Cert) (c : ℚ) (B : ℚ) (vs : List ℚ) (D r h A b δ k : ℕ) (e : E6) (L : List Ln) (nodes H : List ℚ) (κ η : ℚ) : Prop where
  num : 4 ≤ C.N
  orbits : ∀ B ∈ C.lev, B.Closed
  order : orderOk D r h e L A = true
  base : 1 ≤ b
  degree : (bound C).d ≤ D
  size : 24 * (bound C).n + δ < 2 ^ b
  digits : digI b δ k (value b e C) = true
  target : tgtOk nodes vs c κ η H C.tgt = true
  scale : 0 < κ
  final : B * (2 * κ) ≤ C.N * (C.N - 1 : ℕ) * (C.lam - A * δ / 24 - η)
  wedges : ∀ B ∈ C.wed, B.ok = true := by exact fun _ h => (List.not_mem_nil h).elim

/-- The facts about a certificate for `N` points, with a bound for the coefficients of the difference of the two sides. -/
structure Good' (C : Cert) (c : ℚ) (B : ℚ) (vs : List ℚ) (A δ : ℕ) (nodes H : List ℚ) (κ η : ℚ) : Prop where
  num : 4 ≤ C.N
  orbits : ∀ B ∈ C.lev, B.Closed
  wedges : ∀ B ∈ C.wed, B.ok = true
  small : nrm (resid C) ≤ A * δ
  target : tgtOk nodes vs c κ η H C.tgt = true
  scale : 0 < κ
  final : B * (2 * κ) ≤ C.N * (C.N - 1 : ℕ) * (C.lam - A * δ / 24 - η)

instance (B : LB) : Decidable B.Closed := inferInstanceAs (Decidable (∀ O ∈ B.orb, (O.map Prod.swap).Perm O))

theorem bounds_of {C : Cert} {D b δ : ℕ} (h : (Nat.ble (bound C).d D && Nat.blt (24 * (bound C).n + δ) (2 ^ b)) = true) :
    (bound C).d ≤ D ∧ 24 * (bound C).n + δ < 2 ^ b := by
  rw [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

/-- **The four-point bound with the penalty.** -/
theorem penaltyBound_of' {C : Cert} {c B : ℚ} {vs : List ℚ} {A δ : ℕ} {nodes H : List ℚ} {κ η : ℚ}
    (hG : Good' C c B vs A δ nodes H κ η) : PenaltyBound C.N B c vs := by
  intro x hx hinj
  let y : Fin C.N → E4 := fun i => WithLp.toLp 2 (x i)
  have hy : ∀ i, ‖y i‖ = 1 := fun i => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [y] using hx i
  have hin : ∀ i j, inner ℝ (y i) (y j) = ∑ k, x i k * x j k := fun i j => by
    simp [y, PiLp.inner_apply, mul_comm]
  have hd : ∀ i j, ∑ k, (x i k - x j k) ^ 2 = 2 - 2 * ∑ k, x i k * x j k := fun i j => by
    have a : ∀ k, (x i k - x j k) ^ 2 = x i k ^ 2 + x j k ^ 2 - 2 * (x i k * x j k) := fun k => by ring
    rw [sum_congr rfl fun k _ => a k, sum_sub_distrib, sum_add_distrib, hx i, hx j, ← mul_sum]
    norm_num
  have hs : ∀ i j, ∑ k, x i k * x j k = ∑ k, x j k * x i k := fun i j => sum_congr rfl fun k _ => mul_comm _ _
  have hκ : (0 : ℝ) < κ := by exact_mod_cast hG.scale
  have h1 := target_sum_ge' hG.num hG.orbits hG.wedges hG.small y hy
  have h2 : ∑ i, ∑ j with j ≠ i, pev C.tgt (inner ℝ (y i) (y j)) ≤
      ∑ i, ∑ j with j ≠ i, (κ * (1 / (∑ k, (x i k - x j k) ^ 2) - c * pen vs (∑ k, x i k * x j k)) + η) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    rw [mem_filter] at hj
    rw [hin, hd]
    have a : 0 < ∑ k, (x i k - x j k) ^ 2 := by
      refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h0 => hj.2 (hinj ?_).symm
      funext k
      have := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x i k - x j k)).1 h0.symm k (mem_univ _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have b : 0 ≤ ∑ k, (x i k + x j k) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have b' : ∑ k, (x i k + x j k) ^ 2 = 2 + 2 * ∑ k, x i k * x j k := by
      have a : ∀ k, (x i k + x j k) ^ 2 = x i k ^ 2 + x j k ^ 2 + 2 * (x i k * x j k) := fun k => by ring
      rw [sum_congr rfl fun k _ => a k, sum_add_distrib, sum_add_distrib, hx i, hx j, ← mul_sum]
      norm_num
    rw [hd] at a
    exact tgt_le hG.target hG.scale.le (by linarith) (by linarith)
  have h3 : ∑ i, ∑ j with j ≠ i, (κ * (1 / (∑ k, (x i k - x j k) ^ 2) - c * pen vs (∑ k, x i k * x j k)) + (η : ℝ)) =
      2 * κ * (energy x - c * ∑ i, ∑ j with i < j, pen vs (∑ k, x i k * x j k)) + C.N * (C.N - 1 : ℕ) * η := by
    have e1 : ∀ i : Fin C.N, ∑ j with j ≠ i, (η : ℝ) = (C.N - 1 : ℕ) * η := by
      intro i
      rw [sum_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [sum_add_distrib]
    rw [sum_ne_eq (fun i j => (κ : ℝ) * (1 / (∑ k, (x i k - x j k) ^ 2) - c * pen vs (∑ k, x i k * x j k)))
        fun i j => by simp only [hd, hs i j],
      sum_congr rfl fun i _ => e1 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold energy
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    ring_nf
  have h4 : ((B * (2 * κ) : ℚ) : ℝ) ≤ ((C.N * (C.N - 1 : ℕ) * (C.lam - A * δ / 24 - η) : ℚ) : ℝ) := by exact_mod_cast hG.final
  push_cast at h4
  rw [h3] at h2
  have h5 : 2 * (κ : ℝ) * (B + c * ∑ i, ∑ j with i < j, pen vs (∑ k, x i k * x j k)) ≤ 2 * κ * energy x := by
    have := h1.trans h2
    linarith
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- **The four-point bound with the penalty**, from the value of the identity at one point. -/
theorem penaltyBound_of {C : Cert} {c B : ℚ} {vs : List ℚ} {D r h A b δ k : ℕ} {e : E6} {L : List Ln} {nodes H : List ℚ} {κ η : ℚ}
    (hG : Good C c B vs D r h A b δ k e L nodes H κ η) : PenaltyBound C.N B c vs :=
  penaltyBound_of' ⟨hG.num, hG.orbits, hG.wedges, resid_small hG.order hG.base hG.degree hG.size (by rw [← value_eq _ _ _ hG.orbits]; exact hG.digits),
    hG.target, hG.scale, hG.final⟩

end HE.FP
