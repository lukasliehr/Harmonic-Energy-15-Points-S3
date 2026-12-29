module

public import HE.FrameKernel
public import HE.FrameSound
public import HE.Statement
public import CAP.Schema.LP.Gegenbauer4
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.NormNum

/-!
# From the penalty to the colours, and a point with three neighbours of one colour

`cells_sound`: if `W t = ∏ (t - v_a)² ≤ ω` for a number `t` of `[-1, 1]`, then `t` is close to one of the values `v_a`; the test
`cellsOk` is a computation with rational numbers.
`exists_three`: the averages of the Chebyshev polynomials `U₁, U₂, U₃` over all pairs are not negative; so one of the points has
three neighbours of a certain colour.
-/

@[expose] public section

namespace HE

open Finset

/-! ## The cells of the penalty -/

/-- `W t = ∏ (t - v)²` -/
noncomputable def pen (vs : List ℚ) (t : ℝ) : ℝ := (vs.map fun v : ℚ => (t - (v : ℝ)) ^ 2).prod

/-- The distance of `v` from the interval `[l, h]`. -/
def dst (l h v : ℚ) : ℚ := max 0 (max (l - v) (v - h))

def pdAll (l h : ℚ) : List ℚ → ℚ
  | [] => 1
  | v :: vs => dst l h v ^ 2 * pdAll l h vs

/-- A lower bound of `∏_{b ≠ a} (t - v_b)²` on `[l, h]`. -/
def pd (l h : ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 1
  | _ :: vs, 0 => pdAll l h vs
  | v :: vs, a + 1 => dst l h v ^ 2 * pd l h vs a

theorem dst_le {l h v : ℚ} {t : ℝ} (h1 : (l : ℝ) ≤ t) (h2 : t ≤ h) : ((dst l h v : ℚ) : ℝ) ^ 2 ≤ (t - v) ^ 2 := by
  have h0 : 0 ≤ dst l h v := le_max_left _ _
  have h0' : (0 : ℝ) ≤ (dst l h v : ℚ) := by exact_mod_cast h0
  have h3 : ((dst l h v : ℚ) : ℝ) ≤ |t - v| := by
    unfold dst
    push_cast
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs (t - v))
  calc ((dst l h v : ℚ) : ℝ) ^ 2 ≤ |t - v| ^ 2 := pow_le_pow_left₀ h0' h3 2
    _ = (t - v) ^ 2 := sq_abs _

theorem pdAll_nonneg (l h : ℚ) : ∀ vs : List ℚ, 0 ≤ pdAll l h vs
  | [] => zero_le_one
  | _ :: vs => mul_nonneg (sq_nonneg _) (pdAll_nonneg l h vs)

theorem pd_nonneg (l h : ℚ) : ∀ (vs : List ℚ) (a : ℕ), 0 ≤ pd l h vs a
  | [], _ => zero_le_one
  | _ :: vs, 0 => pdAll_nonneg l h vs
  | _ :: vs, a + 1 => mul_nonneg (sq_nonneg _) (pd_nonneg l h vs a)

theorem pen_nonneg (t : ℝ) : ∀ vs : List ℚ, 0 ≤ pen vs t
  | [] => by simp [pen]
  | v :: vs => by
    have := pen_nonneg t vs
    simp only [pen, List.map_cons, List.prod_cons] at this ⊢
    exact mul_nonneg (sq_nonneg _) this

theorem pdAll_le {l h : ℚ} {t : ℝ} (h1 : (l : ℝ) ≤ t) (h2 : t ≤ h) : ∀ vs : List ℚ, ((pdAll l h vs : ℚ) : ℝ) ≤ pen vs t
  | [] => by simp [pdAll, pen]
  | v :: vs => by
    have k := pdAll_le h1 h2 vs
    have k0 : (0 : ℝ) ≤ (pdAll l h vs : ℚ) := by exact_mod_cast pdAll_nonneg l h vs
    simp only [pen, List.map_cons, List.prod_cons, pdAll] at k ⊢
    push_cast
    exact mul_le_mul (dst_le h1 h2) k k0 (sq_nonneg _)

theorem pd_le {l h : ℚ} {t : ℝ} (h1 : (l : ℝ) ≤ t) (h2 : t ≤ h) : ∀ (vs : List ℚ) (a : ℕ), a < vs.length →
    (t - (vs.getD a 0 : ℚ)) ^ 2 * ((pd l h vs a : ℚ) : ℝ) ≤ pen vs t
  | [], _, ha => absurd ha (by simp)
  | v :: vs, 0, _ => by
    have k := pdAll_le h1 h2 vs
    simp only [pen, List.map_cons, List.prod_cons, pd, List.getD_cons_zero] at k ⊢
    exact mul_le_mul_of_nonneg_left k (sq_nonneg _)
  | v :: vs, a + 1, ha => by
    have k := pd_le h1 h2 vs a (by simpa using ha)
    have k0 : (0 : ℝ) ≤ (pd l h vs a : ℚ) := by exact_mod_cast pd_nonneg l h vs a
    simp only [pen, List.map_cons, List.prod_cons, pd, List.getD_cons_succ] at k ⊢
    push_cast
    have := mul_le_mul (dst_le (v := v) h1 h2) k (mul_nonneg (sq_nonneg _) k0) (sq_nonneg _)
    linarith

/-- One cell: `[l, h]` contains only points close to `v_a`; `ρ₁` and `ρ₂` are the tolerances after the first and the second step. -/
def cellOk (vs : List ℚ) (S : ℤ) (V r : List ℤ) (ω γ : ℚ) (a : ℕ) (l h ρ1 ρ2 : ℚ) : Bool :=
  decide (0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧ ω < ρ1 ^ 2 * pd l h vs a
    ∧ ω < ρ2 ^ 2 * pd (vs.getD a 0 - ρ1) (vs.getD a 0 + ρ1) vs a ∧ γ ≤ pd (vs.getD a 0 - ρ1) (vs.getD a 0 + ρ1) vs a
    ∧ S * ρ2 + |S * vs.getD a 0 - (Frame.nth V a : ℚ)| ≤ (Frame.nth r a : ℚ))

/-- The cells from `l` on; a cell is given by its upper end and the two tolerances. The last end is larger than `1`. -/
def cellsOk (vs : List ℚ) (S : ℤ) (V r : List ℤ) (ω γ : ℚ) : ℕ → ℚ → List (ℚ × ℚ × ℚ) → Bool
  | a, l, [] => decide (1 < l ∧ a = vs.length)
  | a, l, c :: cs => cellOk vs S V r ω γ a l c.1 c.2.1 c.2.2 && cellsOk vs S V r ω γ (a + 1) c.1 cs

theorem close_of {vs : List ℚ} {ω : ℚ} {l h ρ : ℚ} {a : ℕ} {t : ℝ} (ha : a < vs.length) (h1 : (l : ℝ) ≤ t) (h2 : t ≤ h)
    (hW : pen vs t ≤ ω) (hρ : 0 ≤ ρ) (hω : ω < ρ ^ 2 * pd l h vs a) : |t - (vs.getD a 0 : ℚ)| ≤ ρ := by
  have k := (pd_le h1 h2 vs a ha).trans hW
  have hω' : (ω : ℝ) < (ρ : ℝ) ^ 2 * (pd l h vs a : ℚ) := by exact_mod_cast hω
  have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h0 : (0 : ℝ) ≤ (pd l h vs a : ℚ) := by exact_mod_cast pd_nonneg l h vs a
  have h3 : (t - (vs.getD a 0 : ℚ)) ^ 2 < (ρ : ℝ) ^ 2 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) h0
    linarith
  exact abs_le_of_sq_le_sq h3.le hρ'

/-- **The cells**: a number with a small penalty is close to one of the values. -/
theorem cells_sound {vs : List ℚ} {S : ℤ} {V r : List ℤ} {ω γ : ℚ} (hS : 0 ≤ S) : ∀ (cs : List (ℚ × ℚ × ℚ)) (a : ℕ) (l : ℚ),
    cellsOk vs S V r ω γ a l cs = true → a + cs.length = vs.length ∧ ∀ t : ℝ, (l : ℝ) ≤ t → t ≤ 1 → pen vs t ≤ ω →
      ∃ b < vs.length, a ≤ b ∧ |t - (vs.getD b 0 : ℚ)| ≤ ((cs.map fun c => c.2.2).getD (b - a) 0 : ℚ) ∧
        (γ : ℝ) * (t - (vs.getD b 0 : ℚ)) ^ 2 ≤ pen vs t ∧
        |(S : ℝ) * t - ((Frame.nth V b : ℤ) : ℝ)| ≤ ((Frame.nth r b : ℤ) : ℝ)
  | [], a, l, h => by
    simp only [cellsOk, decide_eq_true_eq] at h
    refine ⟨by simpa using h.2, fun t h1 h2 _ => ?_⟩
    have h3 : ((1 : ℚ) : ℝ) < l := by exact_mod_cast h.1
    push_cast at h3
    linarith
  | c :: cs, a, l, h => by
    simp only [cellsOk, Bool.and_eq_true] at h
    obtain ⟨hc, hr⟩ := h
    obtain ⟨k1, k2⟩ := cells_sound hS cs (a + 1) c.1 hr
    refine ⟨by rw [List.length_cons]; omega, fun t h1 h2 hW => ?_⟩
    by_cases ht : (c.1 : ℝ) ≤ t
    · obtain ⟨b, hb, hab, m1, m2, m3⟩ := k2 t ht h2 hW
      refine ⟨b, hb, by omega, ?_, m2, m3⟩
      have e : b - a = (b - (a + 1)) + 1 := by omega
      rw [e, List.map_cons, List.getD_cons_succ]
      exact m1
    · have ha : a < vs.length := by omega
      simp only [cellOk, decide_eq_true_eq] at hc
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
      have n1 := close_of ha h1 (not_le.1 ht).le hW c1 c3
      have n2 := abs_le.1 n1
      have l1 : ((vs.getD a 0 - c.2.1 : ℚ) : ℝ) ≤ t := by push_cast; linarith [n2.1]
      have l2 : t ≤ ((vs.getD a 0 + c.2.1 : ℚ) : ℝ) := by push_cast; linarith [n2.2]
      have n3 := close_of ha l1 l2 hW c2 c4
      refine ⟨a, ha, le_refl _, ?_, ?_, ?_⟩
      · rw [Nat.sub_self, List.map_cons, List.getD_cons_zero]
        exact n3
      · have h5 := pd_le l1 l2 vs a ha
        have h6 : (γ : ℝ) ≤ (pd (vs.getD a 0 - c.2.1) (vs.getD a 0 + c.2.1) vs a : ℚ) := by exact_mod_cast c5
        have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (t - (vs.getD a 0 : ℚ)))
        linarith
      · have c6' : (S : ℝ) * c.2.2 + |(S : ℝ) * (vs.getD a 0 : ℚ) - ((Frame.nth V a : ℤ) : ℝ)| ≤ ((Frame.nth r a : ℤ) : ℝ) := by
          exact_mod_cast c6
        have hS' : (0 : ℝ) ≤ S := by exact_mod_cast hS
        have e : (S : ℝ) * t - ((Frame.nth V a : ℤ) : ℝ)
            = S * (t - (vs.getD a 0 : ℚ)) + (S * (vs.getD a 0 : ℚ) - ((Frame.nth V a : ℤ) : ℝ)) := by ring
        rw [e]
        refine (abs_add_le _ _).trans (le_trans (add_le_add_left ?_ _) c6')
        rw [abs_mul, abs_of_nonneg hS']
        exact mul_le_mul_of_nonneg_left n3 hS'

/-! ## A point with three neighbours of one colour -/

/-- `α₁ U₁ + α₂ U₂ + α₃ U₃` -/
def cheb (α : ℚ × ℚ × ℚ) (t : ℝ) : ℝ := α.1 * (2 * t) + α.2.1 * (4 * t ^ 2 - 1) + α.2.2 * (8 * t ^ 3 - 4 * t)

/-- The same for rational numbers. -/
def chebQ (α : ℚ × ℚ × ℚ) (t : ℚ) : ℚ := α.1 * (2 * t) + α.2.1 * (4 * t ^ 2 - 1) + α.2.2 * (8 * t ^ 3 - 4 * t)

theorem cheb_close {α : ℚ × ℚ × ℚ} (h1 : 0 ≤ α.1) (h2 : 0 ≤ α.2.1) (h3 : 0 ≤ α.2.2) {t v ρ : ℝ} (ht : |t| ≤ 1) (hv : |v| ≤ 1)
    (h : |t - v| ≤ ρ) : cheb α t ≤ cheb α v + (2 * α.1 + 8 * α.2.1 + 28 * α.2.2) * ρ := by
  have h1' : (0 : ℝ) ≤ α.1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ α.2.1 := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ α.2.2 := by exact_mod_cast h3
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have k1 : t - v ≤ ρ := (le_abs_self _).trans h
  have k2 : t ^ 2 - v ^ 2 ≤ 2 * ρ := by
    have e : t ^ 2 - v ^ 2 = (t - v) * (t + v) := by ring
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) h (abs_nonneg _) (by norm_num)
  have k3 : t ^ 3 - v ^ 3 ≤ 3 * ρ := by
    have e : t ^ 3 - v ^ 3 = (t - v) * (t ^ 2 + t * v + v ^ 2) := by ring
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) h (abs_nonneg _) (by norm_num)
    · nlinarith [sq_nonneg (t + v), sq_nonneg t, sq_nonneg v]
    · nlinarith [mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 v2), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 v1), sq_nonneg (t - v)]
  have k4 : v - t ≤ ρ := by rw [abs_sub_comm] at h; exact (le_abs_self _).trans h
  have m1 := mul_le_mul_of_nonneg_left k1 h1'
  have m2 := mul_le_mul_of_nonneg_left k2 h2'
  have m3 := mul_le_mul_of_nonneg_left k3 h3'
  have m4 := mul_le_mul_of_nonneg_left k4 h3'
  unfold cheb
  linarith

theorem cheb_sum_nonneg {N : ℕ} {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) {α : ℚ × ℚ × ℚ} (h1 : 0 ≤ α.1) (h2 : 0 ≤ α.2.1)
    (h3 : 0 ≤ α.2.2) : 0 ≤ ∑ i, ∑ j, cheb α (∑ k, x i k * x j k) := by
  have h1' : (0 : ℝ) ≤ α.1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ α.2.1 := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ α.2.2 := by exact_mod_cast h3
  have a1 := mul_nonneg h1' (CAP.LP.u_quad_nonneg_1 (fun _ : Fin N => (1 : ℝ)) (fun i => x i 0) (fun i => x i 1) (fun i => x i 2)
    (fun i => x i 3))
  have a2 := mul_nonneg h2' (CAP.LP.u_quad_nonneg_2 (fun _ : Fin N => (1 : ℝ)) (fun i => x i 0) (fun i => x i 1) (fun i => x i 2)
    (fun i => x i 3))
  have a3 := mul_nonneg h3' (CAP.LP.u_quad_nonneg_3 (fun _ : Fin N => (1 : ℝ)) (fun i => x i 0) (fun i => x i 1) (fun i => x i 2)
    (fun i => x i 3))
  refine le_of_le_of_eq (add_nonneg (add_nonneg a1 a2) a3) ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hi := hx i
  have hj := hx j
  rw [Fin.sum_univ_four] at hi hj
  rw [hi, hj, Fin.sum_univ_four]
  unfold cheb
  ring

/-- **A point with three neighbours of the colour `a`, or of the colour `a'`.** -/
theorem exists_three {N : ℕ} {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (hN : 0 < N) (col : Fin N → Fin N → ℕ) (a a' : ℕ)
    {α : ℚ × ℚ × ℚ} (h1 : 0 ≤ α.1) (h2 : 0 ≤ α.2.1) (h3 : 0 ≤ α.2.2) {g δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (h : ∀ i j, i ≠ j → cheb α (∑ k, x i k * x j k) ≤ g + (if col i j = a then δ else 0) + if col i j = a' then δ' else 0)
    (hs : cheb α 1 + (N - 1) * g + 2 * δ + 2 * δ' < 0) :
    ∃ b, (b = a ∨ b = a') ∧ ∃ x0 x1 x2 x3 : Fin N, x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      col x0 x1 = b ∧ col x0 x2 = b ∧ col x0 x3 = b := by
  by_contra hc
  have hc2 : ∀ b, b = a ∨ b = a' → ∀ i, ((univ.erase i).filter fun j => col i j = b).card ≤ 2 := by
    intro b hb i
    by_contra h4
    obtain ⟨p, hp, q, hq, r, hr, n1, n2, n3⟩ := two_lt_card.1 (not_le.1 h4)
    simp only [mem_filter, mem_erase, mem_univ, and_true] at hp hq hr
    exact hc ⟨b, hb, i, p, q, r, hp.1.symm, hq.1.symm, hr.1.symm, n1, n2, n3, hp.2, hq.2, hr.2⟩
  have row : ∀ i, ∑ j, cheb α (∑ k, x i k * x j k) ≤ cheb α 1 + (N - 1) * g + 2 * δ + 2 * δ' := by
    intro i
    rw [← add_sum_erase univ _ (mem_univ i)]
    have e1 : ∑ k, x i k * x i k = 1 := by rw [← hx i]; exact sum_congr rfl fun _ _ => (sq _).symm
    rw [e1]
    have e2 : ∑ j ∈ univ.erase i, cheb α (∑ k, x i k * x j k)
        ≤ ∑ j ∈ univ.erase i, (g + (if col i j = a then δ else 0) + if col i j = a' then δ' else 0) :=
      sum_le_sum fun j hj => h i j (ne_of_mem_erase hj).symm
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, ← sum_filter,
      ← sum_filter, sum_const, sum_const] at e2
    have e3 : (((univ.erase i).filter fun j => col i j = a).card : ℝ) ≤ 2 := by exact_mod_cast hc2 a (Or.inl rfl) i
    have e3' : (((univ.erase i).filter fun j => col i j = a').card : ℝ) ≤ 2 := by exact_mod_cast hc2 a' (Or.inr rfl) i
    have e4 := mul_le_mul_of_nonneg_right e3 hδ
    have e4' := mul_le_mul_of_nonneg_right e3' hδ'
    rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hN] at e2
    push_cast at e2
    linarith
  have h5 := cheb_sum_nonneg hx h1 h2 h3
  have h6 : ∑ i, ∑ j, cheb α (∑ k, x i k * x j k) < ∑ _i : Fin N, (0 : ℝ) :=
    sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, mem_univ _⟩ fun i _ => lt_of_le_of_lt (row i) hs
  simp only [sum_const_zero] at h6
  linarith

end HE
