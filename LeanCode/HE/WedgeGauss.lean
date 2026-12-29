module

public import HE.FourPointHarmonic
public import HE.FourPointWedge
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The Gaussian functional

`Lg` is the linear functional on the polynomials in `X₀, X₁, X₂, X₃` over `ℂ` with `Lg (X₀^a X₁^b X₂^c X₃^d) = a! b!` for `(a, b) = (c, d)` and
`0` otherwise. It is the mean with respect to the Gaussian measure on `ℂ²`, if `X₂, X₃` are the conjugates of `X₀, X₁`. For a quadratic form
`q = ∑ A_cd X₍₂₊c₎ X_d` one has `Lg (q^k) = k! h_k`, `h₍ₖ₊₂₎ = tr A h₍ₖ₊₁₎ - det A h_k`. Hence `Lg (∏ q_i^β_i) = ∏ β_i! V_β`.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

abbrev C4 := MvPolynomial (Fin 4) ℂ

/-- The weights of the monomials. -/
noncomputable def wg (m : Fin 4 →₀ ℕ) : ℂ := if m 0 = m 2 ∧ m 1 = m 3 then ((m 0).factorial * (m 1).factorial : ℕ) else 0

/-- The functional. -/
noncomputable def Lg : C4 →ₗ[ℂ] ℂ := (basisMonomials (Fin 4) ℂ).constr ℂ wg

theorem Lg_mono (m : Fin 4 →₀ ℕ) (c : ℂ) : Lg (monomial m c) = c * wg m := by
  have h : (monomial m c : C4) = c • basisMonomials (Fin 4) ℂ m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, Lg, Module.Basis.constr_basis, smul_eq_mul]

theorem Lg_C_mul (c : ℂ) (f : C4) : Lg (C c * f) = c * Lg f := by
  rw [C_mul', map_smul, smul_eq_mul]

theorem Lg_X2 (f : C4) : Lg (X 2 * f) = Lg (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [show (X 2 : C4) = monomial (Finsupp.single 2 1) 1 from rfl, monomial_mul, one_mul, pderiv_monomial, Lg_mono, Lg_mono, mul_assoc]
    congr 1
    unfold wg
    have e1 : (Finsupp.single 2 1 + m : Fin 4 →₀ ℕ) 0 = m 0 := by simp
    have e2 : (Finsupp.single 2 1 + m : Fin 4 →₀ ℕ) 1 = m 1 := by simp
    have e3 : (Finsupp.single 2 1 + m : Fin 4 →₀ ℕ) 2 = m 2 + 1 := by simp [add_comm]
    have e4 : (Finsupp.single 2 1 + m : Fin 4 →₀ ℕ) 3 = m 3 := by simp
    have e5 : (m - Finsupp.single 0 1 : Fin 4 →₀ ℕ) 0 = m 0 - 1 := by simp
    have e6 : (m - Finsupp.single 0 1 : Fin 4 →₀ ℕ) 1 = m 1 := by simp
    have e7 : (m - Finsupp.single 0 1 : Fin 4 →₀ ℕ) 2 = m 2 := by simp
    have e8 : (m - Finsupp.single 0 1 : Fin 4 →₀ ℕ) 3 = m 3 := by simp
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    rcases h : m 0 with _ | a
    · simp
    · by_cases h1 : a = m 2 ∧ m 1 = m 3
      · rw [if_pos ⟨by rw [h1.1], h1.2⟩, if_pos ⟨by simpa using h1.1, h1.2⟩, Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        ring
      · rw [if_neg fun e => h1 ⟨by simpa using e.1, e.2⟩, if_neg fun e => h1 ⟨by simpa using e.1, e.2⟩, mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add]

theorem Lg_X3 (f : C4) : Lg (X 3 * f) = Lg (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [show (X 3 : C4) = monomial (Finsupp.single 3 1) 1 from rfl, monomial_mul, one_mul, pderiv_monomial, Lg_mono, Lg_mono, mul_assoc]
    congr 1
    unfold wg
    have e1 : (Finsupp.single 3 1 + m : Fin 4 →₀ ℕ) 0 = m 0 := by simp
    have e2 : (Finsupp.single 3 1 + m : Fin 4 →₀ ℕ) 1 = m 1 := by simp
    have e3 : (Finsupp.single 3 1 + m : Fin 4 →₀ ℕ) 2 = m 2 := by simp
    have e4 : (Finsupp.single 3 1 + m : Fin 4 →₀ ℕ) 3 = m 3 + 1 := by simp [add_comm]
    have e5 : (m - Finsupp.single 1 1 : Fin 4 →₀ ℕ) 0 = m 0 := by simp
    have e6 : (m - Finsupp.single 1 1 : Fin 4 →₀ ℕ) 1 = m 1 - 1 := by simp
    have e7 : (m - Finsupp.single 1 1 : Fin 4 →₀ ℕ) 2 = m 2 := by simp
    have e8 : (m - Finsupp.single 1 1 : Fin 4 →₀ ℕ) 3 = m 3 := by simp
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    rcases h : m 1 with _ | a
    · simp
    · by_cases h1 : m 0 = m 2 ∧ a = m 3
      · rw [if_pos ⟨h1.1, by rw [h1.2]⟩, if_pos ⟨h1.1, by simpa using h1.2⟩, Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        ring
      · rw [if_neg fun e => h1 ⟨e.1, by simpa using e.2⟩, if_neg fun e => h1 ⟨e.1, by simpa using e.2⟩, mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add]

/-- The quadratic form of the matrix `(a, b; c, d)`. -/
noncomputable def qf (a b c d : ℂ) : C4 := X 2 * (C a * X 0 + C b * X 1) + X 3 * (C c * X 0 + C d * X 1)

theorem pd0_qf (a b c d : ℂ) : pderiv 0 (qf a b c d) = C a * X 2 + C c * X 3 := by
  unfold qf
  simp only [map_add, pderiv_mul, pderiv_C, pderiv_X_self, pderiv_X_of_ne (show (2 : Fin 4) ≠ 0 by decide),
    pderiv_X_of_ne (show (3 : Fin 4) ≠ 0 by decide), pderiv_X_of_ne (show (1 : Fin 4) ≠ 0 by decide)]
  ring

theorem pd1_qf (a b c d : ℂ) : pderiv 1 (qf a b c d) = C b * X 2 + C d * X 3 := by
  unfold qf
  simp only [map_add, pderiv_mul, pderiv_C, pderiv_X_self, pderiv_X_of_ne (show (2 : Fin 4) ≠ 1 by decide),
    pderiv_X_of_ne (show (3 : Fin 4) ≠ 1 by decide), pderiv_X_of_ne (show (0 : Fin 4) ≠ 1 by decide)]
  ring

/-- The square of the length. -/
theorem Lg_len (a b c d : ℂ) (k : ℕ) : Lg ((X 2 * X 0 + X 3 * X 1) * qf a b c d ^ k) = (k + 2) * Lg (qf a b c d ^ k) := by
  have e : ((k : ℕ) : C4) * qf a b c d ^ (k - 1) * qf a b c d = (k : C4) * qf a b c d ^ k := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  have h : pderiv 0 (X 0 * qf a b c d ^ k) + pderiv 1 (X 1 * qf a b c d ^ k) = C ((k : ℂ) + 2) * qf a b c d ^ k := by
    rw [pderiv_mul, pderiv_mul, pderiv_X_self, pderiv_X_self, pderiv_pow, pderiv_pow, pd0_qf, pd1_qf]
    have e2 : X 0 * (C a * X 2 + C c * X 3) + X 1 * (C b * X 2 + C d * X 3) = qf a b c d := by unfold qf; ring
    rw [map_add, map_natCast, show (C 2 : C4) = 2 from map_ofNat _ 2, add_mul, ← e]
    linear_combination ((k : C4) * qf a b c d ^ (k - 1)) * e2
  rw [add_mul, mul_assoc, mul_assoc, map_add, Lg_X2, Lg_X3, ← map_add, h, Lg_C_mul]

/-- The recursion for the powers of a quadratic form. -/
theorem Lg_rec (a b c d : ℂ) (k : ℕ) : Lg (qf a b c d ^ (k + 2))
    = (k + 2) * (a + d) * Lg (qf a b c d ^ (k + 1)) - (k + 1) * (k + 2) * (a * d - b * c) * Lg (qf a b c d ^ k) := by
  have e1 : qf a b c d ^ (k + 2) = X 2 * ((C a * X 0 + C b * X 1) * qf a b c d ^ (k + 1)) + X 3 * ((C c * X 0 + C d * X 1) * qf a b c d ^ (k + 1)) := by
    rw [pow_succ' _ (k + 1)]
    conv_lhs => arg 1; unfold qf
    ring
  have h : pderiv 0 ((C a * X 0 + C b * X 1) * qf a b c d ^ (k + 1)) + pderiv 1 ((C c * X 0 + C d * X 1) * qf a b c d ^ (k + 1))
      = C (((k : ℂ) + 2) * (a + d)) * qf a b c d ^ (k + 1) - C (((k : ℂ) + 1) * (a * d - b * c)) * ((X 2 * X 0 + X 3 * X 1) * qf a b c d ^ k) := by
    rw [pderiv_mul, pderiv_mul, pderiv_pow, pderiv_pow, pd0_qf, pd1_qf]
    simp only [map_add, pderiv_mul, pderiv_C, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      pderiv_X_of_ne (show (0 : Fin 4) ≠ 1 by decide), Nat.add_sub_cancel, pow_succ, map_mul, map_sub, map_natCast, map_one,
      show (C 2 : C4) = 2 from map_ofNat _ 2]
    have e2 : (C a * X 0 + C b * X 1) * (C a * X 2 + C c * X 3) + (C c * X 0 + C d * X 1) * (C b * X 2 + C d * X 3)
        = (C a + C d) * qf a b c d - (C a * C d - C b * C c) * (X 2 * X 0 + X 3 * X 1) := by unfold qf; ring
    push_cast
    linear_combination (((k : C4) + 1) * qf a b c d ^ k) * e2
  rw [e1, map_add, Lg_X2, Lg_X3, ← map_add, h, map_sub, Lg_C_mul, Lg_C_mul, Lg_len]
  ring

/-- The values on the powers of a quadratic form. -/
theorem Lg_pow (a b c d : ℂ) (k : ℕ) : Lg (qf a b c d ^ k) = k.factorial * (sV (a + d) (a * d - b * c) k).1 ∧
    Lg (qf a b c d ^ (k + 1)) = (k + 1).factorial * (sV (a + d) (a * d - b * c) k).2 := by
  have h0 : Lg 1 = 1 := by
    have : (1 : C4) = monomial 0 1 := rfl
    rw [this, Lg_mono]
    simp [wg]
  induction k with
  | zero =>
    refine ⟨by simp [sV, h0], ?_⟩
    have h : pderiv 0 (C a * X 0 + C b * X 1 : C4) + pderiv 1 (C c * X 0 + C d * X 1 : C4) = C (a + d) * 1 := by
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 4) ≠ 0 by decide),
        pderiv_X_of_ne (show (0 : Fin 4) ≠ 1 by decide)]
      ring
    rw [zero_add, pow_one, qf, map_add, Lg_X2, Lg_X3, ← map_add, h, Lg_C_mul, h0]
    simp [sV]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [Lg_rec, ih.1, ih.2, sV, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    ring

end HE.FP
