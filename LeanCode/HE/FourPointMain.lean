module

public import HE.FourPointDigits
public import HE.FourPointTotalRel
public import HE.FourPointWedgeSum
public import HE.FourPointLevel

/-!
# The four-point bound from one evaluation

`resid C` is the difference of the two sides of the identity, summed over all permutations of the four points, as a polynomial with integer
coefficients. Three finite checks show that all its coefficients are tiny: the list of lines (`orderOk`), the bounds for the
coefficients and the degree, and the digits of the value at one point. The sum over all choices of four points then gives a lower bound
for the sum of the target polynomial over all pairs.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

/-- The table of the variables. -/
noncomputable def Xt : Tb P6 := fun i j => if i = j then 1 else X (edge i j)

/-- The table of the powers of the base. -/
def Kt (b : ℕ) (e : E6) : Tb ℤ := fun i j => if i = j then 1 else (2 ^ b) ^ e.fn (edge i j)

/-- The difference of the two sides of the identity, summed over the permutations. -/
noncomputable def resid (C : Cert) : P6 := symm (total C) Xt

section

variable {A B : Type} [Add A] [Mul A] [Sub A] [IntCast A] [Add B] [Mul B] [Sub B] [IntCast B]

theorem Rl.symmT {r : A → B → Prop} (h : Rl r) {t : Tb A} {t' : Tb B} (ht : ∀ i j, r (t i j) (t' i j)) (C : Cert) :
    r (symm (FP.total C) t) (symm (FP.total C) t') := h.sum _ fun _ _ => h.total (fun _ _ => ht _ _) C

end

theorem resid_symm (C : Cert) {σ : Fin 4 → Fin 4} (hσ : σ ∈ S4) : rename (rho6 σ) (resid C) = resid C := by
  have h := (Rl.ofHom ((rename (rho6 σ) : P6 →ₐ[ℤ] P6) : P6 →+* P6)).symmT (t := Xt) (t' := act Xt σ) (fun i j => ?_) C
  · rw [symm_act _ _ hσ] at h
    exact h
  · change rename (rho6 σ) (Xt i j) = Xt (σ i) (σ j)
    unfold Xt
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (by rw [hij]), map_one]
    · rw [if_neg hij, if_neg fun h => hij (S4_injective σ hσ h), rename_X, edge_rho6 σ hσ i j hij]

theorem resid_eval (C : Cert) (b : ℕ) (e : E6) : eval (fun p => (2 ^ b : ℤ) ^ e.fn p) (resid C) = symm (total C) (Kt b e) := by
  refine (Rl.ofHom (eval fun p => (2 ^ b : ℤ) ^ e.fn p)).symmT (fun i j => ?_) C
  unfold Xt Kt
  split_ifs
  · exact map_one _
  · exact eval_X _

theorem resid_bound (C : Cert) : nrm (resid C) ≤ 24 * (bound C).n ∧ (resid C).totalDegree ≤ (bound C).d := by
  have h1 : ∀ σ ∈ S4, nrm (total C (act Xt σ)) ≤ (bound C).n ∧ (total C (act Xt σ)).totalDegree ≤ (bound C).d := by
    intro σ hσ
    refine Rl_bd.total (t := act Xt σ) (t' := tbB) (fun i j => ?_) C
    unfold act Xt tbB
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (by rw [hij])]
      have : (1 : P6) = MvPolynomial.C 1 := rfl
      exact ⟨by rw [this]; exact (nrm_C 1).trans (by norm_num), by rw [this, totalDegree_C]⟩
    · rw [if_neg hij, if_neg fun h => hij (S4_injective σ hσ h)]
      exact ⟨(nrm_monomial _ _).trans (by norm_num), by rw [totalDegree_X]⟩
  have h2 : ∀ l : List (Fin 4 → Fin 4), (∀ σ ∈ l, σ ∈ S4) → nrm (sumA (l.map fun σ => total C (act Xt σ))) ≤ l.length * (bound C).n ∧
      (sumA (l.map fun σ => total C (act Xt σ))).totalDegree ≤ (bound C).d := by
    intro l
    induction l with
    | nil => simp [sumA, nrm]
    | cons σ l ih =>
      intro hl
      have i1 := ih fun τ hτ => hl τ (by simp [hτ])
      have i2 := h1 σ (hl σ (by simp))
      simp only [List.map_cons, sumA]
      refine ⟨(nrm_add _ _).trans ?_, (totalDegree_add _ _).trans (max_le i2.2 i1.2)⟩
      rw [List.length_cons]
      push_cast
      linarith [i1.1, i2.1]
  exact h2 S4 fun _ h => h

/-- All coefficients of the difference are tiny. -/
theorem resid_small {C : Cert} {D r h A b δ k : ℕ} {e : E6} {L : List Ln} (hok : orderOk D r h e L A = true) (hb : 1 ≤ b)
    (hd : (bound C).d ≤ D) (hn : 24 * (bound C).n + δ < 2 ^ b) (hdig : digI b δ k (symm (total C) (Kt b e)) = true) :
    nrm (resid C) ≤ A * δ := by
  refine nrm_le hok (fun σ hσ => resid_symm C hσ) ((resid_bound C).2.trans hd) fun w => ?_
  refine slotSum_le hb e _ ?_ (by rw [resid_eval]; exact hdig) w
  have h1 := (resid_bound C).1
  have h2 : ((24 * (bound C).n + δ : ℕ) : ℤ) < (2 ^ b : ℕ) := by exact_mod_cast hn
  push_cast at h2
  linarith

/-- The same with other bounds for the coefficients and the degree. -/
theorem resid_small' {C : Cert} {D r h A b δ k n : ℕ} {e : E6} {L : List Ln} (hok : orderOk D r h e L A = true) (hb : 1 ≤ b)
    (hd : (resid C).totalDegree ≤ D) (h1 : nrm (resid C) ≤ n) (hn : n + δ < 2 ^ b) (hdig : digI b δ k (symm (total C) (Kt b e)) = true) :
    nrm (resid C) ≤ A * δ := by
  refine nrm_le hok (fun σ hσ => resid_symm C hσ) hd fun w => ?_
  refine slotSum_le hb e _ ?_ (by rw [resid_eval]; exact hdig) w
  have h2 : ((n + δ : ℕ) : ℤ) < (2 ^ b : ℕ) := by exact_mod_cast hn
  push_cast at h2
  linarith

/-- The value of a polynomial at a point of the cube is at most the sum of the absolute values of the coefficients. -/
theorem abs_aeval_le (R : P6) (τ : Fin 6 → ℝ) (hτ : ∀ p, |τ p| ≤ 1) : |aeval τ R| ≤ nrm R := by
  rw [aeval_def, eval₂_eq', nrm]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  have h1 : |∏ i, τ i ^ m i| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hτ i)
  refine (mul_le_of_le_one_right (abs_nonneg _) h1).trans (le_of_eq ?_)
  simp

theorem symm_total_eq (C : Cert) {t : Tb ℝ} (ht : IsTb t) : aeval (fun p => t (fstP p) (sndP p)) (resid C) = symm (total C) t := by
  refine (Rl.ofHom ((aeval fun p => t (fstP p) (sndP p) : P6 →ₐ[ℤ] ℝ) : P6 →+* ℝ)).symmT (fun i j => ?_) C
  change aeval (fun p => t (fstP p) (sndP p)) (Xt i j) = t i j
  unfold Xt
  split_ifs with h
  · rw [map_one, h, ht.one]
  · rw [aeval_X]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl | exact ht.symm _ _

variable {N : ℕ}

/-- The sum over four points of a function of the first two points. -/
theorem Q4_pairs (g : Fin N → Fin N → ℝ) (h : ℝ → ℝ) :
    Q4 g (fun t => h (t 0 1)) = ((N - 2 : ℕ) * (N - 3 : ℕ) : ℝ) * ∑ i, ∑ j with j ≠ i, h (g i j) := by
  rw [Q4_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_filter] at hj
  have : ∀ k ∈ out i j, ∑ l ∈ (out i j).erase k, h (tb g (tup i j k l) 0 1) = (N - 3 : ℕ) * h (g i j) := by
    intro k hk
    change ∑ l ∈ (out i j).erase k, h (g i j) = _
    rw [sum_const, card_out_erase hj.2 hk, nsmul_eq_mul]
  rw [sum_congr rfl this, sum_const, card_out hj.2, nsmul_eq_mul]
  ring

theorem Q4_const (g : Fin N → Fin N → ℝ) (c : ℝ) :
    Q4 g (fun _ => c) = ((N - 2 : ℕ) * (N - 3 : ℕ) : ℝ) * (N * (N - 1 : ℕ) * c) := by
  rw [Q4_pairs g fun _ => c]
  congr 1
  have : ∀ i : Fin N, ∑ j with j ≠ i, c = (N - 1 : ℕ) * c := by
    intro i
    rw [sum_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem bil_self_nonneg (w : ℕ) (off : ℤ) : ∀ (Ps : List ℕ) (F : List ℝ), 0 ≤ bil w off F F Ps
  | [], F => by simp [bil]
  | P :: Ps, F => by simp only [bil]; exact add_nonneg (mul_self_nonneg _) (bil_self_nonneg w off Ps F.tail)

/-- **The four-point bound for the target polynomial**, from a bound for the coefficients of the difference of the two sides. -/
theorem target_sum_ge' {C : Cert} (hN : 4 ≤ C.N) (hcl : ∀ B ∈ C.lev, B.Closed) (hwed : ∀ B ∈ C.wed, B.ok = true) {A δ : ℕ}
    (hres : nrm (resid C) ≤ A * δ) (x : Fin C.N → E4) (hx : ∀ i, ‖x i‖ = 1) :
    (C.N * (C.N - 1 : ℕ) : ℝ) * (C.lam - A * δ / 24) ≤ ∑ i, ∑ j with j ≠ i, pev C.tgt (inner ℝ (x i) (x j)) := by
  set g : Fin C.N → Fin C.N → ℝ := fun i j => inner ℝ (x i) (x j) with hg
  have hT : ∀ φ, IsTb (tb g φ) := fun φ => ⟨fun a b => real_inner_comm _ _, fun a => by
    simp only [tb, hg]; rw [real_inner_self_eq_norm_sq, hx]; norm_num⟩
  have h1 : Q4 g (fun _ => -(A * δ : ℝ)) ≤ 24 * Q4 g (total C) := by
    rw [← Q4_symm]
    refine sum_le_sum fun φ _ => ?_
    rw [← symm_total_eq C (hT φ)]
    have a := abs_aeval_le (resid C) (fun p => tb g φ (fstP p) (sndP p)) fun p => by
      have := abs_real_inner_le_norm (x (φ (fstP p))) (x (φ (sndP p)))
      rwa [hx, hx, one_mul] at this
    have b : (nrm (resid C) : ℝ) ≤ A * δ := by exact_mod_cast hres
    exact neg_le_of_abs_le (a.trans b)
  have h2 : Q4 g (total C) ≤ Q4 g (fun t => pev C.tgt (t 0 1)) - Q4 g (fun _ => (C.lam : ℝ)) := by
    have e : Q4 g (total C) = Q4 g (fun t => pev C.tgt (t 0 1)) - Q4 g (fun _ => (C.lam : ℝ)) - (C.pair.map fun B => Q4 g (pairP C.N B)).sum
        - (C.lev.map fun B => Q4 g (levP C.N B)).sum - (C.sq.map fun B => Q4 g (sqP B)).sum
        - Q4 g (fun t => gd t * sumA (C.dsq.map fun B => sqP B t)) - (C.wed.map fun B => Q4 g (wedP C.N B)).sum := by
      rw [← Q4_sumA g (fun B => pairP C.N B), ← Q4_sumA g (fun B => levP C.N B), ← Q4_sumA g (fun B => sqP B), ← Q4_sumA g (fun B => wedP C.N B),
        ← Q4_sub, ← Q4_sub, ← Q4_sub, ← Q4_sub, ← Q4_sub, ← Q4_sub]
      rfl
    have e1 : 0 ≤ (C.pair.map fun B => Q4 g (pairP C.N B)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨B, -, rfl⟩ := List.mem_map.1 hy; exact Q4_pair x hx B
    have e2 : 0 ≤ (C.lev.map fun B => Q4 g (levP C.N B)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hy; exact Q4_lev x hx B (hcl B hB)
    have e3 : 0 ≤ (C.sq.map fun B => Q4 g (sqP B)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨B, -, rfl⟩ := List.mem_map.1 hy
      exact sum_nonneg fun φ _ => bil_self_nonneg _ _ _ _
    have e4 : 0 ≤ Q4 g (fun t => gd t * sumA (C.dsq.map fun B => sqP B t)) := sum_nonneg fun φ _ => by
      refine mul_nonneg (gd_nonneg x hx _) ?_
      rw [sumA_eq]
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨B, -, rfl⟩ := List.mem_map.1 hy
      exact bil_self_nonneg _ _ _ _
    have e5 : 0 ≤ (C.wed.map fun B => Q4 g (wedP C.N B)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hy; exact Q4_wed x hx (hwed B hB)
    rw [e]
    linarith
  rw [Q4_const] at h1
  rw [Q4_pairs g fun s => pev C.tgt s, Q4_const] at h2
  have h3 : (0 : ℝ) < (C.N - 2 : ℕ) * (C.N - 3 : ℕ) := by
    have a : 0 < C.N - 2 := by omega
    have b : 0 < C.N - 3 := by omega
    exact mul_pos (by exact_mod_cast a) (by exact_mod_cast b)
  refine le_of_mul_le_mul_left ?_ h3
  linarith

/-- **The four-point bound for the target polynomial.** -/
theorem target_sum_ge {C : Cert} (hN : 4 ≤ C.N) (hcl : ∀ B ∈ C.lev, B.Closed) (hwed : ∀ B ∈ C.wed, B.ok = true) {D r h A b δ k : ℕ} {e : E6}
    {L : List Ln} (hok : orderOk D r h e L A = true) (hb : 1 ≤ b) (hd : (bound C).d ≤ D) (hn : 24 * (bound C).n + δ < 2 ^ b)
    (hdig : digI b δ k (symm (total C) (Kt b e)) = true) (x : Fin C.N → E4) (hx : ∀ i, ‖x i‖ = 1) :
    (C.N * (C.N - 1 : ℕ) : ℝ) * (C.lam - A * δ / 24) ≤ ∑ i, ∑ j with j ≠ i, pev C.tgt (inner ℝ (x i) (x j)) :=
  target_sum_ge' hN hcl hwed (resid_small hok hb hd hn hdig) x hx

end HE.FP
