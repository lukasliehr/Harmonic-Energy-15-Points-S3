module

public import HE.FourPointHarmonic
public import HE.FourPointPair

/-!
# The kernels of the second level are positive

The kernel of the second level is the inner product of two sums over the ordered pairs of distinct points. Its sum over all pairs
of pairs is nonnegative. The pairs of pairs have four, three or two different points, and `levP` collects the three kinds.
-/

@[expose] public section

namespace HE.FP

open Finset

/-! ## Lists -/

section lists

variable {A : Type} [CommRing A]

theorem ip_nil (l : List A) : ip l [] = 0 := by cases l <;> simp [ip]

theorem ip_comm : ∀ l m : List A, ip l m = ip m l
  | [], m => by rw [ip_nil]; cases m <;> simp [ip]
  | x :: l, [] => by simp [ip]
  | x :: l, y :: m => by simp only [ip]; rw [ip_comm l m, mul_comm]

theorem ip_map_add {α : Type} (f g : α → A) : ∀ (H : List A) (l : List α),
    ip H (l.map fun a => f a + g a) = ip H (l.map f) + ip H (l.map g)
  | [], l => by cases l <;> simp [ip]
  | x :: H, [] => by simp [ip]
  | x :: H, a :: l => by simp only [List.map_cons, ip]; rw [ip_map_add f g H l]; ring

theorem ip_map_mul {α : Type} (c : A) (f : α → A) : ∀ (H : List A) (l : List α), ip H (l.map fun a => c * f a) = c * ip H (l.map f)
  | [], l => by cases l <;> simp [ip]
  | x :: H, [] => by simp [ip]
  | x :: H, a :: l => by simp only [List.map_cons, ip]; rw [ip_map_mul c f H l]; ring

theorem ip_map_zero {α : Type} : ∀ (H : List A) (l : List α), ip H (l.map fun _ => (0 : A)) = 0
  | [], l => by cases l <;> simp [ip]
  | x :: H, [] => by simp [ip]
  | x :: H, a :: l => by simp only [List.map_cons, ip]; rw [ip_map_zero H l]; ring

/-- The two sums of a bilinear form can be exchanged. -/
theorem ip_swap {α β : Type} (M : α → β → A) (m : List β) (H : List A) : ∀ (G : List A) (l : List α),
    ip G (l.map fun a => ip (m.map (M a)) H) = ip H (m.map fun b => ip (l.map fun a => M a b) G)
  | [], l => by
    have : (fun b => ip (l.map fun a => M a b) ([] : List A)) = fun _ => 0 := by funext b; exact ip_nil _
    rw [this, ip_map_zero]; cases l <;> simp [ip]
  | x :: G, [] => by
    have : (fun b => ip (([] : List α).map fun a => M a b) (x :: G)) = fun _ => 0 := by funext b; simp [ip]
    rw [this, ip_map_zero]; simp [ip]
  | x :: G, a :: l => by
    simp only [List.map_cons, ip]
    rw [ip_swap M m H G l, ip_map_add, ip_comm (m.map (M a)) H, ← ip_map_mul]
    congr 3
    funext b; ring

theorem sumA_swap {α β : Type} (M : α → β → A) (m : List β) : ∀ l : List α,
    sumA (l.map fun a => sumA (m.map (M a))) = sumA (m.map fun b => sumA (l.map fun a => M a b))
  | [] => by simp [sumA_eq]
  | a :: l => by
    simp only [List.map_cons, sumA]
    rw [sumA_swap M m l]
    simp only [sumA_eq]
    rw [← List.sum_map_add]

theorem mul_sumA {α : Type} (c : A) (f : α → A) (l : List α) : c * sumA (l.map f) = sumA (l.map fun a => c * f a) := by
  rw [sumA_eq, sumA_eq, List.sum_map_mul_left]

/-! ## Symmetry -/

/-- A table of inner products of unit vectors. -/
structure IsTb (t : Tb A) : Prop where
  /-- symmetry -/
  symm : ∀ i j, t i j = t j i
  /-- the diagonal -/
  one : ∀ i, t i i = 1

theorem IsTb.act {t : Tb A} (h : IsTb t) (σ : Fin 4 → Fin 4) : IsTb (act t σ) := ⟨fun _ _ => h.symm _ _, fun _ => h.one _⟩

theorem vl_exchange {t : Tb A} (ht : IsTb t) (x y : Int × Int) : vl x y (act t (mk4 2 3 0 1)) = vl y x t := by
  simp only [vl, act, mk4]
  rw [ht.symm 2 0, ht.symm 2 1, ht.symm 3 0, ht.symm 3 1]
  push_cast
  ring

/-- The exchange of the two pairs. -/
theorem levQ_exchange (B : LB) {t : Tb A} (ht : IsTb t) : levQ B (act t (mk4 2 3 0 1)) = levQ B t := by
  unfold levQ
  congr 1
  refine List.map_congr_left fun c _ => ?_
  have e : ∀ O P, entry B.n (act t (mk4 2 3 0 1)) O P = entry B.n t P O := by
    intro O P
    unfold entry
    rw [sumA_swap]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    congr 1
    refine List.map_congr_left fun y _ => ?_
    rw [vl_exchange ht, mul_comm (vn y _)]
    rfl
  simp only [show ∀ O, entry B.n (act t (mk4 2 3 0 1)) O = fun P => entry B.n t P O from fun O => funext fun P => e O P]
  exact ip_swap (fun O P => entry B.n t P O) B.orb _ _ B.orb

/-- The orbits are closed under the exchange of the two points. -/
def LB.Closed (B : LB) : Prop := ∀ O ∈ B.orb, (O.map Prod.swap).Perm O

/-- The exchange of the points of the first pair. -/
theorem levQ_swap (B : LB) (hB : B.Closed) {t : Tb A} (ht : IsTb t) : levQ B (act t (mk4 1 0 2 3)) = levQ B t := by
  unfold levQ
  congr 1
  refine List.map_congr_left fun c _ => ?_
  have e0 : act t (mk4 1 0 2 3) 0 1 = t 0 1 := ht.symm 1 0
  have e : ∀ O ∈ B.orb, ∀ P, entry B.n (act t (mk4 1 0 2 3)) O P = entry B.n t O P := by
    intro O hO P
    unfold entry
    rw [sumA_eq, sumA_eq, ← ((hB O hO).map _).sum_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    have h1 : vl x.swap y (act t (mk4 1 0 2 3)) = vl x y t := by
      simp only [vl, act, mk4, Prod.swap]
      ring
    have h2 : vn x.swap (act t (mk4 1 0 2 3) 0 1) = vn x (t 0 1) := by
      rw [e0]; simp only [vn, Prod.swap]; congr 2 <;> ring_nf
    rw [h1, h2]
    rfl
  rw [e0]
  congr 1
  exact List.map_congr_left fun O hO => by rw [List.map_congr_left (g := entry B.n t O) fun P _ => e O hO P]; rfl

theorem levQ_swap' (B : LB) (hB : B.Closed) {t : Tb A} (ht : IsTb t) : levQ B (act t (mk4 0 1 3 2)) = levQ B t := by
  have h : act t (mk4 0 1 3 2) = act (act (act t (mk4 2 3 0 1)) (mk4 1 0 2 3)) (mk4 2 3 0 1) := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h, levQ_exchange B ((ht.act _).act _), levQ_swap B hB (ht.act _), levQ_exchange B ht]

end lists

/-! ## The sum over all pairs of pairs -/

theorem fis_zero (p : P4) : fis p 0 = 0 := by simp [fis]

theorem fis_ip {α : Type} (p : P4) (f : α → P4) : ∀ (H : List ℝ) (l : List α),
    fis p (ip (H.map MvPolynomial.C) (l.map f)) = ip H (l.map fun a => fis p (f a))
  | [], l => by cases l <;> simp [ip, fis_zero]
  | x :: H, [] => by simp [ip, fis_zero]
  | x :: H, a :: l => by simp only [List.map_cons, ip]; rw [fis_add, fis_mul, fis_ip p f H l]

theorem fis_sumA {α : Type} (p : P4) (f : α → P4) : ∀ l : List α, fis p (sumA (l.map f)) = sumA (l.map fun a => fis p (f a))
  | [] => by simp [sumA, fis_zero]
  | a :: l => by simp only [List.map_cons, sumA]; rw [fis_add, fis_sumA p f l]

/-- The coordinates of `x₁ y + x₂ z`. -/
def vec (y z : E4) (x : Int × Int) : Fin 4 → ℝ := fun i => x.1 * y i + x.2 * z i

theorem inner_eq (y z : E4) : inner ℝ y z = ∑ i, y i * z i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

variable {N : ℕ}

/-- The sum of the vectors of a pair of points for one column, as a polynomial. -/
noncomputable def psi (B : LB) (c : List ℕ) (y z : E4) : P4 :=
  ip ((c.map (lcd B.w (ofs B.w) ((List.range B.top).map (pw (inner ℝ y z))))).map MvPolynomial.C)
    (B.orb.map fun O => sumA (O.map fun x => vP (vec y z x) (∑ i, vec y z x i ^ 2) B.n))

theorem levQ_eq (B : LB) (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) (i j k l : Fin N) :
    (2 ^ B.n * B.n.factorial : ℝ) * levQ B (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l))
      = sumA (B.cols.map fun c => fis (psi B c (x i) (x j)) (psi B c (x k) (x l))) := by
  have h1 : ∀ i, ∑ a, x i a * x i a = 1 := by intro i; rw [← inner_eq, real_inner_self_eq_norm_sq, hx]; norm_num
  have hvn : ∀ i j y, vn y (inner ℝ (x i) (x j)) = ∑ a, vec (x i) (x j) y a ^ 2 := by
    intro i j y
    have : ∑ a, vec (x i) (x j) y a ^ 2
        = (y.1 : ℝ) ^ 2 * ∑ a, x i a * x i a + (y.2 : ℝ) ^ 2 * ∑ a, x j a * x j a + 2 * y.1 * y.2 * ∑ a, x i a * x j a := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by unfold vec; ring
    rw [this, h1, h1, inner_eq, vn]
    push_cast
    ring
  have hentry : ∀ O P, (2 ^ B.n * B.n.factorial : ℝ) * entry B.n (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l)) O P
      = fis (sumA (O.map fun y => vP (vec (x i) (x j) y) (∑ a, vec (x i) (x j) y a ^ 2) B.n))
        (sumA (P.map fun y => vP (vec (x k) (x l) y) (∑ a, vec (x k) (x l) y a ^ 2) B.n)) := by
    intro O P
    rw [fis_comm, fis_sumA, entry, mul_sumA]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    rw [fis_comm, fis_sumA, mul_sumA]
    congr 1
    refine List.map_congr_left fun z _ => ?_
    rw [fis_vP _ _ _ _ rfl, eval_vP]
    congr 3
    · change vl y z (tb _ _) = _
      simp only [vl, tb, tup, inner_eq]
      rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      unfold vec
      push_cast
      ring
    · change vn y (inner ℝ (x i) (x j)) * vn z (inner ℝ (x k) (x l)) = _
      rw [hvn, hvn]
  rw [levQ, mul_sumA]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [psi, fis_comm, fis_ip, ← ip_map_mul]
  congr 1
  refine List.map_congr_left fun O _ => ?_
  rw [fis_comm, psi, fis_ip, ip_comm, ← ip_map_mul]
  congr 1
  exact List.map_congr_left fun P _ => hentry O P

/-- The sum over all ordered pairs of ordered pairs of distinct points is nonnegative. -/
theorem levQ_sum_nonneg (B : LB) (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k, levQ B (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l)) := by
  have h2 : (0 : ℝ) < 2 ^ B.n * B.n.factorial := by positivity
  refine nonneg_of_mul_nonneg_right ?_ h2
  simp only [mul_sum, levQ_eq B x hx]
  have key : ∀ Cs : List (List ℕ), 0 ≤ ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k,
      sumA (Cs.map fun c => fis (psi B c (x i) (x j)) (psi B c (x k) (x l))) := by
    intro Cs
    induction Cs with
    | nil => simp [sumA]
    | cons c Cs ih =>
      simp only [List.map_cons, sumA, sum_add_distrib]
      refine add_nonneg ?_ ih
      have := fis_self_nonneg (∑ i, ∑ j with j ≠ i, psi B c (x i) (x j))
      simp only [fis_sum_left] at this
      simp only [fis_sum] at this
      exact this
  exact key B.cols

theorem sum_ne_comm (f : Fin N → Fin N → ℝ) : ∑ i, ∑ j with j ≠ i, f i j = ∑ i, ∑ j with j ≠ i, f j i := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [ne_comm]

/-- The sum of the kernels of the second level over all choices of four points is nonnegative. -/
theorem Q4_lev (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) (B : LB) (hB : B.Closed) :
    0 ≤ Q4 (fun i j => inner ℝ (x i) (x j)) (levP N B) := by
  set g : Fin N → Fin N → ℝ := fun i j => inner ℝ (x i) (x j) with hg
  let q : Fin N → Fin N → Fin N → Fin N → ℝ := fun i j k l => levQ B (tb g (tup i j k l))
  have hT : ∀ φ, IsTb (tb g φ) := fun φ => ⟨fun a b => real_inner_comm _ _, fun a => by
    simp only [tb, hg]; rw [real_inner_self_eq_norm_sq, hx]; norm_num⟩
  have h1 : ∀ i j k l, q j i k l = q i j k l := by
    intro i j k l
    have : tb g (tup j i k l) = act (tb g (tup i j k l)) (mk4 1 0 2 3) := by
      rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
    simp only [q]; rw [this, levQ_swap B hB (hT _)]
  have h2 : ∀ i j k l, q i j l k = q i j k l := by
    intro i j k l
    have : tb g (tup i j l k) = act (tb g (tup i j k l)) (mk4 0 1 3 2) := by
      rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
    simp only [q]; rw [this, levQ_swap' B hB (hT _)]
  have e1 : ∀ i j k l, act (tb g (tup i j k l)) (mk4 0 1 0 2) = tb g (tup i j i k) := by
    intro i j k l; rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
  have e2 : ∀ i j k l, act (tb g (tup i j k l)) (mk4 0 1 0 1) = tb g (tup i j i j) := by
    intro i j k l; rw [act_tb]; congr 1; funext a; fin_cases a <;> rfl
  have hP : ∀ i j k l, levP N B (tb g (tup i j k l))
      = ((N - 3 : ℕ) * (N - 2 : ℕ) : ℝ) * q i j k l + 4 * (N - 2 : ℕ) * q i j i k + 2 * q i j i j := by
    intro i j k l
    rw [levP, e1, e2]
    push_cast
    rfl
  have hS : Q4 g (levP N B) = ((N - 3 : ℕ) * (N - 2 : ℕ) : ℝ) *
      ∑ i, ∑ j with j ≠ i, (∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, q i j k l + 4 * ∑ k ∈ out i j, q i j i k + 2 * q i j i j) := by
    rw [Q4_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_filter] at hj
    have : ∀ k ∈ out i j, ∑ l ∈ (out i j).erase k, levP N B (tb g (tup i j k l))
        = ((N - 3 : ℕ) * (N - 2 : ℕ) : ℝ) * ∑ l ∈ (out i j).erase k, q i j k l
          + (N - 3 : ℕ) * (4 * (N - 2 : ℕ) * q i j i k + 2 * q i j i j) := by
      intro k hk
      rw [sum_congr rfl fun l _ => hP i j k l]
      simp only [sum_add_distrib, sum_const, card_out_erase hj.2 hk, nsmul_eq_mul, ← mul_sum]
      ring
    rw [sum_congr rfl this]
    simp only [sum_add_distrib, sum_const, card_out hj.2, nsmul_eq_mul, ← mul_sum]
    ring
  have hF := levQ_sum_nonneg B x hx
  have hF' : ∑ i, ∑ j with j ≠ i, ∑ k, ∑ l with l ≠ k, levQ B (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l))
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

end HE.FP
