module

public import HE.FourPointFast
public import HE.FourPointUnique
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The slot sums are the digits of one value

`digB` checks that all digits of a number are small. If the value of a polynomial at `t_p = B ^ e_p` has small digits and the sum of the
absolute values of its coefficients is below `B`, then the slot sums of the polynomial are these digits.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

theorem digB_spec (b d : ℕ) : ∀ (k T : ℕ), digB b d k T = true →
    ∃ f : ℕ → ℕ, (∀ w, f w ≤ d) ∧ T = ∑ w ∈ range (2 ^ k), f w * (2 ^ b) ^ w
  | 0, T, h => ⟨fun _ => T, fun _ => Nat.le_of_ble_eq_true h, by simp⟩
  | k + 1, T, h => by
    rw [digB, Bool.and_eq_true] at h
    obtain ⟨f, hf, h1⟩ := digB_spec b d k _ h.1
    obtain ⟨g, hg, h2⟩ := digB_spec b d k _ h.2
    change T % 2 ^ (b * 2 ^ k) = _ at h1
    change T >>> (b * 2 ^ k) = _ at h2
    refine ⟨fun w => if w < 2 ^ k then f w else g (w - 2 ^ k), fun w => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact hf w
      · exact hg _
    · rw [pow_succ, mul_two, sum_range_add]
      have e1 : ∑ w ∈ range (2 ^ k), (if w < 2 ^ k then f w else g (w - 2 ^ k)) * (2 ^ b) ^ w = T % 2 ^ (b * 2 ^ k) := by
        rw [h1]; exact sum_congr rfl fun w hw => by rw [if_pos (mem_range.1 hw)]
      have e2 : ∑ w ∈ range (2 ^ k), (if 2 ^ k + w < 2 ^ k then f (2 ^ k + w) else g (2 ^ k + w - 2 ^ k)) * (2 ^ b) ^ (2 ^ k + w)
          = 2 ^ (b * 2 ^ k) * (T / 2 ^ (b * 2 ^ k)) := by
        rw [← Nat.shiftRight_eq_div_pow, h2, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add, ← pow_mul]
        ring
      rw [e1, e2]
      exact (Nat.mod_add_div _ _).symm

/-- The digits of an integer are unique. -/
theorem digits_unique (B : ℤ) : ∀ (n : ℕ) (f : ℕ → ℤ), (∀ w, |f w| < B) → ∑ w ∈ range n, f w * B ^ w = 0 → ∀ w < n, f w = 0
  | 0, _, _, _, w, hw => absurd hw (Nat.not_lt_zero w)
  | n + 1, f, hf, h, w, hw => by
    have hB : 0 < B := (abs_nonneg _).trans_lt (hf 0)
    rw [sum_range_succ'] at h
    have e : ∑ w ∈ range n, f (w + 1) * B ^ (w + 1) = B * ∑ w ∈ range n, f (w + 1) * B ^ w := by
      rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    rw [e, pow_zero, mul_one] at h
    have h0 : f 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-∑ w ∈ range n, f (w + 1) * B ^ w, by linarith⟩ (hf 0)
    have h1 : ∑ w ∈ range n, f (w + 1) * B ^ w = 0 := by
      rw [h0, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hB.ne'
    cases w with
    | zero => exact h0
    | succ w => exact digits_unique B n (fun w => f (w + 1)) (fun w => hf (w + 1)) h1 w (by omega)

theorem digI_spec {b δ k : ℕ} {v : ℤ} (hb : 1 ≤ b) (h : digI b δ k v = true) :
    ∃ f : ℕ → ℤ, (∀ w, |f w| ≤ δ) ∧ (∀ w, 2 ^ k ≤ w → f w = 0) ∧ v = ∑ w ∈ range (2 ^ k), f w * (2 ^ b : ℤ) ^ w := by
  unfold digI at h
  split at h
  · rename_i T hT
    obtain ⟨g, hg, hT'⟩ := digB_spec b _ k T h
    refine ⟨fun w => if w < 2 ^ k then (g w : ℤ) - δ else 0, fun w => ?_, fun w hw => if_neg (by omega), ?_⟩
    · dsimp only; split_ifs
      · rw [abs_le]; have := hg w; constructor <;> omega
      · simp
    · have h2 : 2 ≤ 2 ^ b := by calc 2 = 2 ^ 1 := rfl
                                    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      rw [← Nat.geomSum_eq h2] at hT
      have hv : v = (T : ℤ) - δ * (∑ w ∈ range (2 ^ k), (2 ^ b) ^ w : ℕ) := by rw [← show Int.ofNat T = (T : ℤ) from rfl, ← hT]; ring
      rw [hv, hT', Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun w hw => ?_
      dsimp only
      rw [if_pos (mem_range.1 hw)]
      push_cast
      ring
  · simp at h

/-! ## The norm of a polynomial -/

theorem nrm_eq {p : P6} {S : Finset (Fin 6 →₀ ℕ)} (h : p.support ⊆ S) : nrm p = ∑ m ∈ S, |coeff m p| :=
  sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm, abs_zero]

theorem nrm_nonneg (p : P6) : 0 ≤ nrm p := sum_nonneg fun _ _ => abs_nonneg _

theorem nrm_add (p q : P6) : nrm (p + q) ≤ nrm p + nrm q := by
  classical
  rw [nrm_eq (support_add (p := p) (q := q)), nrm_eq (subset_union_left (s₂ := q.support)), nrm_eq (subset_union_right (s₁ := p.support)),
    ← sum_add_distrib]
  exact sum_le_sum fun m _ => by rw [coeff_add]; exact abs_add_le _ _

theorem nrm_neg (p : P6) : nrm (-p) = nrm p := by
  unfold nrm
  rw [support_neg]
  exact sum_congr rfl fun m _ => by rw [coeff_neg, abs_neg]

theorem nrm_monomial (m : Fin 6 →₀ ℕ) (c : ℤ) : nrm (monomial m c) ≤ |c| := by
  classical
  rw [nrm_eq (support_monomial_subset (s := m) (a := c)), sum_singleton, coeff_monomial, if_pos rfl]

theorem nrm_sum {ι : Type} (s : Finset ι) (f : ι → P6) : nrm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (nrm_add _ _).trans (by linarith)

theorem nrm_mul (p q : P6) : nrm (p * q) ≤ nrm p * nrm q := by
  have : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support, monomial (m + n) (coeff m p * coeff n q) := by
    conv_lhs => rw [p.as_sum, q.as_sum, sum_mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => monomial_mul
  rw [this]
  refine (nrm_sum _ _).trans ?_
  rw [nrm, nrm, sum_mul_sum]
  refine sum_le_sum fun m _ => (nrm_sum _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← abs_mul]
  exact nrm_monomial _ _

theorem nrm_C (c : ℤ) : nrm (C c) ≤ |c| := nrm_monomial 0 c

theorem nrm_eq_zero {p : P6} (h : nrm p ≤ 0) : p = 0 := by
  have h0 : ∀ m ∈ p.support, |coeff m p| = 0 := (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 (le_antisymm h (nrm_nonneg p))
  ext m
  rw [coeff_zero]
  by_contra hm
  exact hm (abs_eq_zero.1 (h0 m (mem_support_iff.2 hm)))

theorem intCast_eq_C (z : ℤ) : ((z : ℤ) : P6) = C z := (eq_intCast C z).symm

/-- The bounds of `Bd` are bounds of the coefficients and of the degree. -/
theorem Rl_bd : Rl (fun (p : P6) (x : Bd) => nrm p ≤ x.n ∧ p.totalDegree ≤ x.d) where
  add := fun {x y x' y'} h₁ h₂ => ⟨(nrm_add _ _).trans (by
    change _ ≤ ((x'.n + y'.n : ℕ) : ℤ); push_cast; linarith [h₁.1, h₂.1]), (totalDegree_add _ _).trans (max_le_max h₁.2 h₂.2)⟩
  sub := fun {x y x' y'} h₁ h₂ => ⟨by
    rw [sub_eq_add_neg]
    refine (nrm_add _ _).trans ?_
    rw [nrm_neg]
    change _ ≤ ((x'.n + y'.n : ℕ) : ℤ); push_cast; linarith [h₁.1, h₂.1], (totalDegree_sub _ _).trans (max_le_max h₁.2 h₂.2)⟩
  mul := fun {x y x' y'} h₁ h₂ => by
    have h : nrm (x * y) ≤ ((x'.n * y'.n : ℕ) : ℤ) := (nrm_mul _ _).trans (by
      push_cast; exact mul_le_mul h₁.1 h₂.1 (nrm_nonneg _) (Int.natCast_nonneg _))
    refine ⟨h, ?_⟩
    change _ ≤ bif Nat.beq (x'.n * y'.n) 0 then 0 else x'.d + y'.d
    cases h0 : Nat.beq (x'.n * y'.n) 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true h0] at h
      have h' : nrm (x * y) ≤ 0 := by exact_mod_cast h
      rw [nrm_eq_zero h', totalDegree_zero]
      exact Nat.zero_le _
    | false => exact (totalDegree_mul _ _).trans (Nat.add_le_add h₁.2 h₂.2)
  cst z := ⟨by
    rw [intCast_eq_C]; refine (nrm_C z).trans ?_
    change _ ≤ ((z.natAbs : ℕ) : ℤ); rw [Int.natCast_natAbs], by rw [intCast_eq_C, totalDegree_C]; exact Nat.zero_le _⟩

/-! ## The value at a power of the base -/

theorem eval_slot (e : E6) (R : P6) (B : ℤ) {M : ℕ} (hM : ∀ m ∈ R.support, slot e m < M) :
    eval (fun p => B ^ e.fn p) R = ∑ w ∈ range M, slotSum e R w * B ^ w := by
  have h1 : ∀ m : Fin 6 →₀ ℕ, ∏ i, (B ^ e.fn i) ^ m i = B ^ slot e m := by
    intro m
    rw [slot, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
  rw [eval_eq']
  simp only [h1, slotSum, sum_mul]
  have h2 : ∀ w ∈ range M, ∑ m ∈ R.support.filter (fun m : Fin 6 →₀ ℕ => slot e m = w), coeff m R * B ^ w
      = ∑ m ∈ R.support.filter (fun m : Fin 6 →₀ ℕ => slot e m = w), coeff m R * B ^ slot e m := by
    intro w _
    exact sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
  rw [sum_congr rfl h2]
  exact (sum_fiberwise_of_maps_to (fun m hm => mem_range.2 (hM m hm)) _).symm

theorem slotSum_abs_le (e : E6) (R : P6) (w : ℕ) : |slotSum e R w| ≤ nrm R :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)

/-- The slot sums are small if the digits of the value are small. -/
theorem slotSum_le {b δ k : ℕ} (hb : 1 ≤ b) (e : E6) (R : P6) (hR : nrm R + δ < 2 ^ b)
    (h : digI b δ k (eval (fun p => (2 ^ b : ℤ) ^ e.fn p) R) = true) (w : ℕ) : |slotSum e R w| ≤ δ := by
  obtain ⟨f, hf, hf0, hv⟩ := digI_spec hb h
  obtain ⟨M, hM⟩ : ∃ M, ∀ m ∈ R.support, slot e m < M := by
    refine ⟨(R.support.sup fun m : Fin 6 →₀ ℕ => slot e m) + 1, fun m hm => Nat.lt_succ_of_le ?_⟩
    exact le_sup (f := fun m : Fin 6 →₀ ℕ => slot e m) hm
  let n := max (max M (2 ^ k)) (w + 1)
  rw [eval_slot e R _ (M := n) fun m hm => (hM m hm).trans_le ((le_max_left _ _).trans (le_max_left _ _))] at hv
  have hv2 : ∑ w ∈ range (2 ^ k), f w * (2 ^ b : ℤ) ^ w = ∑ w ∈ range n, f w * (2 ^ b : ℤ) ^ w := by
    refine sum_subset (range_mono ((le_max_right _ _).trans (le_max_left _ _))) fun w _ hw => ?_
    rw [hf0 w (by simpa using hw), zero_mul]
  rw [hv2] at hv
  have := digits_unique (2 ^ b) n (fun w => slotSum e R w - f w) (fun w => ?_) ?_ w (lt_of_lt_of_le (Nat.lt_succ_self w) (le_max_right _ _))
  · have h3 : slotSum e R w = f w := by linarith
    rw [h3]; exact hf w
  · refine (abs_sub _ _).trans_lt ?_
    have := slotSum_abs_le e R w
    have := hf w
    linarith
  · simp only [sub_mul, sum_sub_distrib, hv, sub_self]

end HE.FP
