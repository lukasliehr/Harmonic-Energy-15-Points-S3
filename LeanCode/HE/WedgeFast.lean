module

public import HE.WedgeAlg
public import HE.WedgeTable

/-!
# The fast evaluation of the wedge kernels is correct

The exchange of the two points of a pair permutes the indices of the `V_β` and changes the sign of the second components, so all four parts of
`wK` can be read from one table. `Rl.wKf` and `Rl.wKf0`: the sum over the terms of `wTm`, read from the table over any type, is related to the
kernel over a commutative ring.
-/

@[expose] public section

namespace HE.FP

open Finset

section symmetry

variable {A : Type} [CommRing A]

/-- The exchange of the first two points for the families. -/
def cw (f : Fam A) : Fam A := fun a b c d => ((f c d a b).1, -(f c d a b).2)
def Wd.cw (w : Wd A) : Wd A := ⟨w.l2, w.l3, w.l0, w.l1, w.S, w.T, w.G, w.F, w.D⟩

theorem sh0_cw (f : Fam A) : sh0 (cw f) = cw (sh2 f) := by
  funext a b c d
  cases a with
  | zero => ext <;> simp [cw, sh0, sh2, zP]
  | succ a => rfl
theorem sh1_cw (f : Fam A) : sh1 (cw f) = cw (sh3 f) := by
  funext a b c d
  cases b with
  | zero => ext <;> simp [cw, sh1, sh3, zP]
  | succ a => rfl
theorem sh2_cw (f : Fam A) : sh2 (cw f) = cw (sh0 f) := by
  funext a b c d
  cases c with
  | zero => ext <;> simp [cw, sh0, sh2, zP]
  | succ a => rfl
theorem sh3_cw (f : Fam A) : sh3 (cw f) = cw (sh1 f) := by
  funext a b c d
  cases d with
  | zero => ext <;> simp [cw, sh1, sh3, zP]
  | succ a => rfl

theorem sh_comm02 (f : Fam A) : sh2 (sh0 f) = sh0 (sh2 f) := by
  funext a b c d
  cases a <;> cases c <;> rfl
theorem sh_comm13 (f : Fam A) : sh3 (sh1 f) = sh1 (sh3 f) := by
  funext a b c d
  cases b <;> cases d <;> rfl
theorem sh_comm03 (f : Fam A) : sh3 (sh0 f) = sh0 (sh3 f) := by
  funext a b c d
  cases a <;> cases d <;> rfl

theorem wstep_cw (w : Wd A) (f g : Fam A) : wstep w.cw (cw f) (cw g) = cw (wstep w f g) := by
  funext a b c d
  unfold wstep
  simp only [sh0_cw, sh1_cw, sh2_cw, sh3_cw, sh_comm02, sh_comm13, sh_comm03, ← sh_comm]
  unfold wst cw Wd.cw
  ext
  · dsimp only; ring
  · dsimp only; ring

theorem wV_cw (w : Wd A) (k : ℕ) : (wV w.cw k).1 = cw (wV w k).1 ∧ (wV w.cw k).2 = cw (wV w k).2 := by
  have h0 : (wV0 : Fam A) = cw wV0 := by
    funext a b c d
    unfold cw wV0
    cases a <;> cases b <;> cases c <;> cases d <;> ext <;> simp [zP]
  have h1 : (fun _ _ _ _ => zP : Fam A) = cw fun _ _ _ _ => zP := by
    funext a b c d
    ext <;> simp [cw, zP]
  induction k with
  | zero =>
    refine ⟨h0, ?_⟩
    rw [wV, wV]
    refine Eq.trans ?_ (wstep_cw w wV0 fun _ _ _ _ => zP)
    rw [← h0, ← h1]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [wV, wV, ih.1, ih.2]
    exact wstep_cw w _ _

theorem chs_symm {m j : ℕ} (h : j ≤ m) : chs m (m - j) = chs m j := by
  rw [chs_eq, chs_eq, Nat.choose_symm h]

theorem wcf_reflect {n m a b i j : ℕ} (ha : a ≤ n) (hi : i ≤ b) (hj : j ≤ m) :
    wcf n m a b (b - i) (m - j) = (-1) ^ m * wcf n m (n - a) b i j := by
  unfold wcf
  by_cases h : b - i ≤ a ∧ b - i ≤ b ∧ a + b ≤ n + (b - i)
  · rw [if_pos h, if_pos ⟨by omega, hi, by omega⟩, chs_symm hj, show a - (b - i) = n + i - (n - a + b) by omega, show b - (b - i) = i by omega,
      show n + (b - i) - (a + b) = n - a - i by omega, show m - (m - j) = j by omega]
    have hs : (-1 : ℤ) ^ (m - j) = (-1) ^ m * (-1) ^ j := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : ℤ) ^ j), mul_assoc, ← mul_pow]
      norm_num
    have hd : fct (b - i) * (fct (n + i - (n - a + b)) * fct i) * fct (n - a - i) = fct i * (fct (n - a - i) * fct (b - i)) * fct (n + i - (n - a + b)) := by
      ring
    rw [hs, hd]
    push_cast
    ring
  · rw [if_neg h, if_neg fun h' => h ⟨by omega, by omega, by omega⟩, mul_zero]

theorem wcf_zero {n m a b i j : ℕ} (h : ¬(i ≤ a ∧ i ≤ b ∧ a + b ≤ n + i)) : wcf n m a b i j = 0 := by unfold wcf; exact if_neg h

/-- The exchange of the first two points. -/
theorem wX_swap (n m : ℕ) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {t : Tb A} (ht : IsTb t) :
    wX n m a b (act t (mk4 1 0 2 3)) = (-1) ^ m * wX n m (n - a) b t := by
  have h : wd (act t (mk4 1 0 2 3)) = (wd t).cw := by
    simp only [wd, act, mk4, Wd.cw]
    rw [ht.symm 1 0]
    congr 1
    · ring
    · ring
    · unfold gdet; ring
  unfold wX
  rw [h, (wV_cw _ _).1]
  simp only [sumA_range]
  have cut : ∀ g : ℕ → A, (∀ i, b < i → g i = 0) → ∑ i ∈ range (n + 1), g i = ∑ i ∈ range (b + 1), g i := fun g hg =>
    (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => hg i (by simpa using hi)).symm
  rw [cut _ fun i hi => sum_eq_zero fun j _ => by rw [wcf_zero (by omega)]; simp,
    cut _ fun i hi => sum_eq_zero fun j _ => by rw [wcf_zero (by omega)]; simp, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [show b + 1 - 1 - i = b - i by omega, show m + 1 - 1 - j = m - j by omega, wcf_reflect ha (by omega) (by omega)]
  by_cases c : i ≤ n - a ∧ i ≤ b ∧ n - a + b ≤ n + i
  · unfold cw
    dsimp only
    rw [show a - (b - i) + (m - j) = n + i - (n - a + b) + (m - j) by omega, show b - i + (m - (m - j)) = b - i + j by omega,
      show n + (b - i) - (a + b) + (m - (m - j)) = n - a - i + j by omega, show b - (b - i) + (m - j) = i + (m - j) by omega]
    push_cast
    ring
  · rw [wcf_zero c]; simp

/-- The exchange of the last two points. -/
theorem wX_swap' (n m : ℕ) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {t : Tb A} (ht : IsTb t) :
    wX n m a b (act t (mk4 0 1 3 2)) = (-1) ^ m * wX n m a (n - b) t := by
  have e : act t (mk4 0 1 3 2) = act (act (act t (mk4 2 3 0 1)) (mk4 1 0 2 3)) (mk4 2 3 0 1) := by
    rw [act_mk t _ _ (mk4 3 2 0 1) (by decide), act_mk t _ _ (mk4 0 1 3 2) (by decide)]
  rw [e, wX_exchange n m a b ((ht.act _).act _), wX_swap n m hb ha (ht.act _), wX_exchange n m _ _ ht]

/-- The kernel from one table. -/
theorem wK_one (n m : ℕ) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {t : Tb A} (ht : IsTb t) :
    wK n m a b t = wX n m a b t + (-1) ^ m * wX n m (n - a) b t + (-1) ^ m * wX n m a (n - b) t + wX n m (n - a) (n - b) t := by
  have e : act t (mk4 1 0 3 2) = act (act t (mk4 0 1 3 2)) (mk4 1 0 2 3) := by rw [act_mk t _ _ (mk4 1 0 3 2) (by decide)]
  have s : ((-1 : A) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  unfold wK
  rw [e, wX_swap n m ha hb ht, wX_swap' n m ha hb ht, wX_swap n m ha hb (ht.act _), wX_swap' n m (Nat.sub_le n a) hb ht, ← mul_assoc, s]
  ring

/-! ## Lists of terms -/

/-- The value of a list of terms. -/
def tv (φ : ℕ × ℕ × ℕ → A) (T : List Tm) : A := sumA (T.map fun x => (x.1 : A) * φ x.2)

variable (φ : ℕ × ℕ × ℕ → A)

theorem tv_nil : tv φ [] = 0 := by simp [tv, sumA]
theorem tv_cons (x : Tm) (T : List Tm) : tv φ (x :: T) = (x.1 : A) * φ x.2 + tv φ T := rfl

theorem tv_append (S T : List Tm) : tv φ (S ++ T) = tv φ S + tv φ T := by
  induction S with
  | nil => rw [tv_nil, zero_add]; rfl
  | cons x S ih => rw [List.cons_append, tv_cons, tv_cons, ih, add_assoc]

theorem tv_filter (T : List Tm) : tv φ (T.filter fun x => x.1 ≠ 0) = tv φ T := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    by_cases h : x.1 = 0
    · rw [List.filter_cons_of_neg (by simpa using h), ih, tv_cons, h]; simp
    · rw [List.filter_cons_of_pos (by simpa using h), tv_cons, tv_cons, ih]

theorem tv_insT (x : Tm) (T : List Tm) : tv φ (insT x T) = (x.1 : A) * φ x.2 + tv φ T := by
  induction T with
  | nil => rfl
  | cons y T ih =>
    unfold insT
    split_ifs with h
    · rw [tv_cons, tv_cons, h]; push_cast; ring
    · rw [tv_cons, tv_cons, ih]; ring

theorem tv_foldr (T : List Tm) : tv φ (T.foldr insT []) = tv φ T := by
  induction T with
  | nil => rfl
  | cons x T ih => rw [List.foldr_cons, tv_insT, ih, tv_cons]

theorem tv_flatMap (f : ℕ → List Tm) : ∀ l : List ℕ, tv φ (l.flatMap f) = sumA (l.map fun i => tv φ (f i))
  | [] => rfl
  | i :: l => by rw [List.flatMap_cons, tv_append, tv_flatMap f l]; rfl

theorem sumA_mul (c : A) (f : ℕ → A) (l : List ℕ) : sumA (l.map fun i => c * f i) = c * sumA (l.map f) := (mul_sumA c f l).symm

/-- The terms of one order of the points. -/
theorem tv_tmX (c : ℤ) (n m a b : ℕ) (t : Tb A) :
    tv (fun x => (E 0 (n + 2 * m) (wV (wd t) (n + 2 * m)).1 x.1 x.2.1 x.2.2).1) (tmX c n m a b) = c * wX n m a b t := by
  unfold tmX wX
  rw [tv_flatMap, ← sumA_mul]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [← sumA_mul, tv, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  dsimp only [Function.comp]
  by_cases h : i ≤ a ∧ i ≤ b ∧ a + b ≤ n + i
  · rw [E, if_pos (by omega), show n + 2 * m - (n + i - (a + b) + (m - j) + (b - i + j) + (a - i + j) + 0) = i + (m - j) by omega]
    push_cast
    ring
  · rw [wcf_zero h]; simp

/-- The kernel as a sum over the list of terms. -/
theorem wK_terms (n m : ℕ) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {t : Tb A} (ht : IsTb t) :
    wK n m a b t = tv (fun x => (E 0 (n + 2 * m) (wV (wd t) (n + 2 * m)).1 x.1 x.2.1 x.2.2).1) (wTm n m a b) := by
  unfold wTm
  rw [tv_filter, tv_foldr, tv_filter, tv_append, tv_append, tv_append, tv_tmX, tv_tmX, tv_tmX, tv_tmX, wK_one n m ha hb ht]
  push_cast
  ring

end symmetry

/-! ## The relation -/

namespace Rl

section

variable {A B : Type} [CommRing A] [Add B] [Mul B] [Sub B] [IntCast B] {r : A → B → Prop} (h : Rl r)

include h

theorem sr {w : Wd A} {v : Wd B} (H : WR r w v) : SR (PR r) w (HE.FP.zP : B × B) (((1 : Int) : B), ((0 : Int) : B)) (HE.FP.wst v) where
  z := h.zP
  o := ⟨h.cst 1, h.cst 0⟩
  st h0 h1 h2 h3 h00 h11 h22 h33 h01 h23 h02 h13 h03 h12 := h.wst H h0 h1 h2 h3 h00 h11 h22 h33 h01 h23 h02 h13 h03 h12

theorem sr0 {w : Wd A} {v : Wd B} (H : WR r w v) (hD : w.D = 0) :
    SR (fun p q => r p.1 q) w ((0 : Int) : B) ((1 : Int) : B) (HE.FP.wst0 v) where
  z := h.cst 0
  o := h.cst 1
  st := by
    intro p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 p0' p1' p2' p3' q00' q11' q22' q33' q01' q23' q02' q13' q03' q12'
      h0 h1 h2 h3 h00 h11 h22 h33 h01 h23 h02 h13 h03 h12
    have e : (HE.FP.wst w p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12).1
        = HE.FP.wst0 w p0.1 p1.1 p2.1 p3.1 q00.1 q11.1 q22.1 q33.1 q01.1 q23.1 q02.1 q13.1 q03.1 q12.1 := by
      unfold HE.FP.wst HE.FP.wst0
      dsimp only
      rw [hD]
      ring
    show r (HE.FP.wst w p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12).1 _
    rw [e]
    exact h.sub (h.sub (h.mul (h.cst 2) (h.add (h.add (h.add (h.mul H.l0 h0) (h.mul H.l1 h1)) (h.mul H.l2 h2)) (h.mul H.l3 h3)))
      (h.add (h.add (h.add h00 h11) h22) h33)) (h.mul (h.cst 2) (h.add (h.add (h.add (h.mul H.T (h.add h01 h23))
      (h.mul H.S (h.add h02 h13))) (h.mul H.F h03)) (h.mul H.G h12)))

/-- **The fast evaluation of the wedge kernels**, over any type. -/
theorem wKf {t : Tb A} {t' : Tb B} (ht : ∀ i j, r (t i j) (t' i j)) (hs : IsTb t) {M n m a b : ℕ} (hM : n + 2 * m ≤ M) (ha : a ≤ n) (hb : b ≤ n) :
    r (HE.FP.wK n m a b t) (HE.FP.wKf (wTm n m a b) ((wTab M (HE.FP.wd t')).getD (n + 2 * m) [])) := by
  rw [wK_terms n m ha hb hs]
  exact h.sum _ fun x _ => h.mul (h.cst _) (g3_spec (h.sr (h.wd ht)) hM _ _ _).1

/-- The fast evaluation from the first components, if the determinant is zero. -/
theorem wKf0 {t : Tb A} {t' : Tb B} (ht : ∀ i j, r (t i j) (t' i j)) (hs : IsTb t) (hD : (HE.FP.wd t).D = 0) {M n m a b : ℕ} (hM : n + 2 * m ≤ M)
    (ha : a ≤ n) (hb : b ≤ n) : r (HE.FP.wK n m a b t) (HE.FP.wKf0 (wTm n m a b) ((wTab0 M (HE.FP.wd t')).getD (n + 2 * m) [])) := by
  rw [wK_terms n m ha hb hs]
  exact h.sum _ fun x _ => h.mul (h.cst _) (g3_spec (h.sr0 (h.wd ht) hD) hM _ _ _)

end

end Rl

end HE.FP
