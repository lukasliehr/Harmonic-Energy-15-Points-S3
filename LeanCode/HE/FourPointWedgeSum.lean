module

public import HE.FourPointLevel
public import HE.FourPointTotalRel
public import HE.WedgePos
public import HE.WedgeFast

/-!
# The sum of the wedge blocks over all choices of four points

`Q4_share`: a function of two pairs of points whose sum over all pairs of pairs is nonnegative, with the shares of the pairs with a common
point, has a nonnegative sum over all choices of four points. `Q4_wed` is the case of a wedge block.
-/

@[expose] public section

namespace HE.FP

open Finset

variable {N : ℕ}

/-- The sum over quadruples from the sum over pairs of pairs. -/
theorem Q4_share (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) (f : Tb ℝ → ℝ) (hs : ∀ t, IsTb t → f (act t (mk4 1 0 2 3)) = f t)
    (hs' : ∀ t, IsTb t → f (act t (mk4 0 1 3 2)) = f t)
    (hF : 0 ≤ ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k, f (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l))) :
    0 ≤ Q4 (fun i j => inner ℝ (x i) (x j)) (fun t => ((((N - 3) * (N - 2) : ℕ) : ℤ) : ℝ) * f t
      + (((4 * (N - 2) : ℕ) : ℤ) : ℝ) * f (act t (mk4 0 1 0 2)) + ((2 : ℤ) : ℝ) * f (act t (mk4 0 1 0 1))) := by
  set g : Fin N → Fin N → ℝ := fun i j => inner ℝ (x i) (x j) with hg
  let q : Fin N → Fin N → Fin N → Fin N → ℝ := fun i j k l => f (tb g (tup i j k l))
  have hT : ∀ φ, IsTb (tb g φ) := fun φ => ⟨fun a b => real_inner_comm _ _, fun a => by
    simp only [tb, hg]; rw [real_inner_self_eq_norm_sq, hx]; norm_num⟩
  let P : Tb ℝ → ℝ := fun t => ((((N - 3) * (N - 2) : ℕ) : ℤ) : ℝ) * f t + (((4 * (N - 2) : ℕ) : ℤ) : ℝ) * f (act t (mk4 0 1 0 2))
    + ((2 : ℤ) : ℝ) * f (act t (mk4 0 1 0 1))
  change 0 ≤ Q4 g P
  have h1 : ∀ i j k l, q j i k l = q i j k l := by
    intro i j k l
    have : tb g (tup j i k l) = act (tb g (tup i j k l)) (mk4 1 0 2 3) := by
      rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
    simp only [q]; rw [this, hs _ (hT _)]
  have h2 : ∀ i j k l, q i j l k = q i j k l := by
    intro i j k l
    have : tb g (tup i j l k) = act (tb g (tup i j k l)) (mk4 0 1 3 2) := by
      rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
    simp only [q]; rw [this, hs' _ (hT _)]
  have e1 : ∀ i j k l, act (tb g (tup i j k l)) (mk4 0 1 0 2) = tb g (tup i j i k) := by
    intro i j k l; rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
  have e2 : ∀ i j k l, act (tb g (tup i j k l)) (mk4 0 1 0 1) = tb g (tup i j i j) := by
    intro i j k l; rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
  have hP : ∀ i j k l, P (tb g (tup i j k l))
      = ((N - 3 : ℕ) * (N - 2 : ℕ) : ℝ) * q i j k l + 4 * (N - 2 : ℕ) * q i j i k + 2 * q i j i j := by
    intro i j k l
    simp only [P]; rw [e1, e2]
    push_cast
    rfl
  have hS : Q4 g P = ((N - 3 : ℕ) * (N - 2 : ℕ) : ℝ) *
      ∑ i, ∑ j with j ≠ i, (∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, q i j k l + 4 * ∑ k ∈ out i j, q i j i k + 2 * q i j i j) := by
    rw [Q4_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_filter] at hj
    have : ∀ k ∈ out i j, ∑ l ∈ (out i j).erase k, P (tb g (tup i j k l))
        = ((N - 3 : ℕ) * (N - 2 : ℕ) : ℝ) * ∑ l ∈ (out i j).erase k, q i j k l
          + (N - 3 : ℕ) * (4 * (N - 2 : ℕ) * q i j i k + 2 * q i j i j) := by
      intro k hk
      rw [sum_congr rfl fun l _ => hP i j k l]
      simp only [sum_add_distrib, sum_const, card_out_erase hj.2 hk, nsmul_eq_mul, ← mul_sum]
      ring
    rw [sum_congr rfl this]
    simp only [sum_add_distrib, sum_const, card_out hj.2, nsmul_eq_mul, ← mul_sum]
    ring
  have hF' : ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k, f (tb g (tup i j k l))
      = ∑ i, ∑ j with j ≠ i, (∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, q i j k l + 4 * ∑ k ∈ out i j, q i j i k + 2 * q i j i j) := by
    have a : ∀ i, ∀ j ∈ univ.filter (fun j => j ≠ i), ∑ k, ∑ l with l ≠ k, q i j k l
        = ∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, q i j k l + 2 * q i j i j + (2 * ∑ k ∈ out i j, q i j i k
          + 2 * ∑ k ∈ out i j, q i j j k) := by
      intro i j hj
      rw [mem_filter] at hj
      rw [sum_pairs hj.2 (q i j)]
      have : ∀ l ∈ out i j, q i j i l + q i j j l + q i j l i + q i j l j = 2 * q i j i l + 2 * q i j j l := by
        intro l _; rw [h2 i j i l, h2 i j j l]; ring
      rw [sum_congr rfl this, h2 i j i j, sum_add_distrib, ← mul_sum, ← mul_sum]
      ring
    have b : ∑ i, ∑ j with j ≠ i, ∑ k ∈ out i j, q i j j k = ∑ i, ∑ j with j ≠ i, ∑ k ∈ out i j, q i j i k := by
      rw [sum_ne_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have : out j i = out i j := by ext k; simp only [out, mem_filter, mem_univ, true_and]; tauto
      rw [this]
      exact sum_congr rfl fun k _ => h1 _ _ _ _
    change ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k, q i j k l = _
    rw [sum_congr rfl fun i _ => sum_congr rfl (a i)]
    simp only [sum_add_distrib, ← mul_sum]
    rw [b]
    ring
  rw [hS, ← hF']
  exact mul_nonneg (by positivity) hF

/-! ## Wedge blocks -/

theorem ip_range (f : ℕ → ℝ) : ∀ l : List ℝ, ip l ((List.range l.length).map f) = ∑ a ∈ range l.length, l.getD a 0 * f a
  | [] => by simp [ip]
  | x :: l => by
    have h := ip_range (fun a => f (a + 1)) l
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ip, sum_range_succ', add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← h]
    rfl

theorem tb_gt (x : Fin N → E4) (i j k l : Fin N) :
    tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l) = gt (x i) (x j) (x k) (x l) := by
  funext a b
  fin_cases a <;> fin_cases b <;> exact inner_eq _ _

theorem unit_sq (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) (i : Fin N) : ∑ r, x i r ^ 2 = 1 := by
  have := inner_eq (x i) (x i)
  rw [real_inner_self_eq_norm_sq, hx] at this
  rw [← one_pow 2, this]
  exact sum_congr rfl fun r _ => sq _

/-! ### The terms of a wedge block -/

section terms

variable {A : Type} [CommRing A]

/-- The kernel of a wedge block with the kernels `wK`. -/
def wedK (B : WB) (t : Tb A) : A :=
  sumA (B.cols.map fun c =>
    ip (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 0 1)))))
      ((List.range c.length).map fun a => ip ((List.range c.length).map fun b => wK B.n B.m a b t)
        (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 2 3)))))))

theorem kv_eq (M : ℕ) (T : List Tm) (t : Tb A) : kv M T t = tv (fun x => (E 0 M (wV (wd t) M).1 x.1 x.2.1 x.2.2).1) T := by
  unfold kv tv
  refine congrArg sumA (List.map_congr_left fun x _ => ?_)
  congr 2
  unfold E
  by_cases h : x.2.1 + x.2.2.1 + x.2.2.2 ≤ M
  · rw [if_pos (by omega), show Nat.ble (x.2.1 + x.2.2.1 + x.2.2.2) M = true from Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg (by omega), show Nat.ble (x.2.1 + x.2.2.1 + x.2.2.2) M = false from Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')]; rfl

theorem tv_scale (φ : ℕ × ℕ × ℕ → A) (g : ℤ) (T : List Tm) : tv φ (T.map fun x => (x.1 * g, x.2)) = g * tv φ T := by
  induction T with
  | nil => simp [tv_nil]
  | cons x T ih => rw [List.map_cons, tv_cons, tv_cons, ih]; push_cast; ring

theorem ip_scale {α : Type} (g : A) (f : α → A) : ∀ (l : List A) (m : List α), ip l (m.map fun x => g * f x) = g * ip l (m.map f)
  | [], _ => by simp [ip]
  | _ :: _, [] => by simp [ip]
  | x :: l, y :: m => by simp only [List.map_cons, ip]; rw [ip_scale g f l m]; ring

/-- `g` times the kernel of a wedge block. -/
theorem wedQ_scale {B : WB} (hB : B.ok = true) {t : Tb A} (ht : IsTb t) : ((B.g : ℤ) : A) * wedQ B t = wedK B t := by
  simp only [WB.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hB
  obtain ⟨-, h1, h2, h3⟩ := hB
  have hp : B.tm.length ≤ B.n + 1 := Nat.le_of_ble_eq_true h1
  unfold wedQ wedK
  rw [mul_sumA]
  refine congrArg sumA (List.map_congr_left fun c hc => ?_)
  have hl : c.length = B.tm.length := Nat.eq_of_beq_eq_true (h2 c hc)
  rw [hl, ← ip_scale]
  congr 1
  have key : ∀ F : List (List Tm) → A, (∀ row, F row = ip (row.map fun T => ((B.g : ℤ) : A) * kv (B.n + 2 * B.m) T t)
      (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 2 3)))))) →
      B.tm.map F = (List.range B.tm.length).map fun a => ip ((List.range B.tm.length).map fun b => wK B.n B.m a b t)
        (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 2 3))))) := by
    intro F hF
    have e1 : B.tm.map F = (B.tm.map fun row => row.map fun T => T.map fun x => (x.1 * (B.g : ℤ), x.2)).map fun row =>
        ip (row.map fun T => tv (fun x => (E 0 (B.n + 2 * B.m) (wV (wd t) (B.n + 2 * B.m)).1 x.1 x.2.1 x.2.2).1) T)
          (c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (t 2 3))))) := by
      rw [List.map_map]
      refine List.map_congr_left fun row _ => ?_
      rw [hF, Function.comp, List.map_map]
      congr 1
      refine List.map_congr_left fun T _ => ?_
      rw [Function.comp, tv_scale, kv_eq]
    rw [e1, h3, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    rw [Function.comp, List.map_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    rw [List.mem_range] at ha hb
    rw [Function.comp, wK_terms B.n B.m (by omega) (by omega) ht]
  refine key _ fun row => ?_
  rw [ip_comm, ← ip_scale, ip_comm]

end terms

/-- The sum over all ordered pairs of ordered pairs of distinct points is nonnegative. -/
theorem wedK_sum_nonneg (B : WB) (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k, wedK B (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l)) := by
  let D : List ℕ → Fin N × Fin N → List ℝ := fun c P => c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (inner ℝ (x P.1) (x P.2)))))
  have hD : ∀ c P, (D c P).length = c.length := fun c P => List.length_map _
  have h1 : ∀ i j k l, wedK B (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l)) = sumA (B.cols.map fun c =>
      ∑ a ∈ range c.length, ∑ b ∈ range c.length, (D c (i, j)).getD a 0 * (D c (k, l)).getD b 0 * wK B.n B.m a b (gt (x i) (x j) (x k) (x l))) := by
    intro i j k l
    unfold wedK
    refine congrArg sumA (List.map_congr_left fun c _ => ?_)
    change ip (D c (i, j)) ((List.range c.length).map fun a => ip ((List.range c.length).map fun b => wK B.n B.m a b _) (D c (k, l))) = _
    have e := ip_range (fun a => ip ((List.range c.length).map fun b => wK B.n B.m a b (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l))) (D c (k, l)))
      (D c (i, j))
    rw [hD] at e
    rw [e]
    refine sum_congr rfl fun a _ => ?_
    have e' := ip_range (fun b => wK B.n B.m a b (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l))) (D c (k, l))
    rw [hD] at e'
    rw [ip_comm, e', mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [tb_gt]
    ring
  simp only [h1]
  have key : ∀ Cs : List (List ℕ), 0 ≤ ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k, sumA (Cs.map fun c =>
      ∑ a ∈ range c.length, ∑ b ∈ range c.length, (D c (i, j)).getD a 0 * (D c (k, l)).getD b 0 * wK B.n B.m a b (gt (x i) (x j) (x k) (x l))) := by
    intro Cs
    induction Cs with
    | nil => simp [sumA]
    | cons c Cs ih =>
      simp only [List.map_cons, sumA, sum_add_distrib]
      refine add_nonneg ?_ ih
      have h := wK_nonneg (univ.filter fun P : Fin N × Fin N => P.2 ≠ P.1) (fun P r => x P.1 r) (fun P r => x P.2 r)
        (fun P => unit_sq x hx P.1) (fun P => unit_sq x hx P.2) B.n B.m c.length fun P a => (D c P).getD a 0
      have hp : ∀ F : Fin N × Fin N → ℝ, ∑ P ∈ univ.filter (fun P : Fin N × Fin N => P.2 ≠ P.1), F P = ∑ i, ∑ j with j ≠ i, F (i, j) := by
        intro F
        rw [sum_filter, ← univ_product_univ, sum_product]
        exact sum_congr rfl fun i _ => (sum_filter _ _).symm
      rw [hp] at h
      simp only [hp] at h
      exact h
  exact key B.cols

/-- The kernel of a wedge block over the reals. -/
theorem wedQ_real {B : WB} (hB : B.ok = true) {t : Tb ℝ} (ht : IsTb t) : wedQ B t = (B.g : ℝ)⁻¹ * wedK B t := by
  have h0 : (B.g : ℝ) ≠ 0 := by
    have := hB
    rw [WB.ok, Bool.and_eq_true] at this
    have h : 0 < B.g := Nat.le_of_ble_eq_true this.1
    exact_mod_cast h.ne'
  rw [← wedQ_scale hB ht, Int.cast_natCast, inv_mul_cancel_left₀ h0]

theorem wedK_swap (B : WB) {A : Type} [CommRing A] {t : Tb A} (ht : IsTb t) : wedK B (act t (mk4 1 0 2 3)) = wedK B t := by
  have h : act t (mk4 1 0 2 3) 0 1 = t 0 1 := ht.symm 1 0
  unfold wedK
  simp only [wK_swap, h]
  rfl

theorem wedK_swap' (B : WB) {A : Type} [CommRing A] {t : Tb A} (ht : IsTb t) : wedK B (act t (mk4 0 1 3 2)) = wedK B t := by
  have h : act t (mk4 0 1 3 2) 2 3 = t 2 3 := ht.symm 3 2
  unfold wedK
  simp only [wK_swap', h]
  rfl

/-- The sum of a wedge block over all choices of four points is nonnegative. -/
theorem Q4_wed (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) {B : WB} (hB : B.ok = true) : 0 ≤ Q4 (fun i j => inner ℝ (x i) (x j)) (wedP N B) := by
  have hT : ∀ φ, IsTb (tb (fun i j => inner ℝ (x i) (x j)) φ) := fun φ => ⟨fun a b => real_inner_comm _ _, fun a => by
    simp only [tb]; rw [real_inner_self_eq_norm_sq, hx]; norm_num⟩
  refine Q4_share x hx (wedQ B) (fun t ht => ?_) (fun t ht => ?_) ?_
  · rw [wedQ_real hB ht, wedQ_real hB (ht.act _), wedK_swap B ht]
  · rw [wedQ_real hB ht, wedQ_real hB (ht.act _), wedK_swap' B ht]
  · simp only [fun φ => wedQ_real hB (hT φ), ← Finset.mul_sum]
    exact mul_nonneg (by positivity) (wedK_sum_nonneg B x hx)

/-- The determinant of the inner products is nonnegative. -/
theorem gd_nonneg (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) (φ : Fin 4 → Fin N) : 0 ≤ gd (tb (fun i j => inner ℝ (x i) (x j)) φ) := by
  have hu : ∀ i, ipr (x i) (x i) = 1 := fun i => by rw [← unit_sq x hx i]; exact sum_congr rfl fun r _ => (sq _).symm
  have h : tb (fun i j => inner ℝ (x i) (x j)) φ = gt (x (φ 0)) (x (φ 1)) (x (φ 2)) (x (φ 3)) := by
    funext a b
    fin_cases a <;> fin_cases b <;> exact inner_eq _ _
  rw [h]
  have e := dd_sq (hu (φ 0)) (hu (φ 1)) (hu (φ 2)) (hu (φ 3))
  change 0 ≤ gdet (ipr (x (φ 0)) (x (φ 1))) (ipr (x (φ 0)) (x (φ 2))) (ipr (x (φ 0)) (x (φ 3))) (ipr (x (φ 1)) (x (φ 2)))
    (ipr (x (φ 1)) (x (φ 3))) (ipr (x (φ 2)) (x (φ 3)))
  rw [← e]
  exact mul_self_nonneg _

end HE.FP
