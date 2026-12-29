module

public import HE.WedgeGauss
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# The Gaussian functional on products of four quadratic forms

`Lg (∏ q_i^β_i) = ∏ β_i! V_β`, where `V_β` is the coefficient of `s^β` in the series `1 / (1 - tr A + det A)`, `A = ∑ s_i A_i`. The numbers
`wV` of `HE.FourPointWedge` are these coefficients.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

/-- The four matrices. -/
structure Mats where
  /-- the entry `(0, 0)` -/
  a : Fin 4 → ℂ
  /-- the entry `(0, 1)` -/
  b : Fin 4 → ℂ
  /-- the entry `(1, 0)` -/
  c : Fin 4 → ℂ
  /-- the entry `(1, 1)` -/
  d : Fin 4 → ℂ

namespace Mats

variable (Z : Mats)

/-- The quadratic forms. -/
noncomputable def H (i : Fin 4) : C4 := qf (Z.a i) (Z.b i) (Z.c i) (Z.d i)

/-- The trace and the determinant of `∑ X_i A_i`. -/
noncomputable def tr : C4 := ∑ i, C (Z.a i + Z.d i) * X i
noncomputable def dt : C4 := (∑ i, C (Z.a i) * X i) * (∑ i, C (Z.d i) * X i) - (∑ i, C (Z.b i) * X i) * (∑ i, C (Z.c i) * X i)

theorem sum_H (s : Fin 4 → ℂ) : ∑ i, C (s i) * Z.H i
    = qf (∑ i, Z.a i * s i) (∑ i, Z.b i * s i) (∑ i, Z.c i * s i) (∑ i, Z.d i * s i) := by
  simp only [H, qf, Fin.sum_univ_four, map_add, map_mul]
  ring

theorem Lg_sum (s : Fin 4 → ℂ) (k : ℕ) : Lg ((∑ i, C (s i) * Z.H i) ^ k) = k.factorial * eval s (sV Z.tr Z.dt k).1 := by
  rw [sum_H, (Lg_pow _ _ _ _ k).1]
  congr 1
  refine (((Rl.ofHom (eval s)).sV ?_ ?_ k).1).symm
  · simp only [tr, map_sum, map_mul, eval_C, eval_X]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp only [dt, map_sub, map_sum, map_mul, eval_C, eval_X]

/-- The product of the powers. -/
theorem Lg_prod (β : Fin 4 → ℕ) : Lg (∏ i, Z.H i ^ β i)
    = (∏ i, (β i).factorial : ℕ) * coeff (Finsupp.equivFunOnFinite.symm β) (sV Z.tr Z.dt (∑ i, β i)).1 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = ∑ i, β i := ⟨_, rfl⟩
  rw [← hk]
  let N : C4 := ∑ f ∈ piAntidiag univ k, monomial (Finsupp.equivFunOnFinite.symm f) (Nat.multinomial univ f * Lg (∏ i, Z.H i ^ f i))
  have h1 : N = C (k.factorial : ℂ) * (sV Z.tr Z.dt k).1 := by
    refine MvPolynomial.funext fun s => ?_
    rw [map_mul, eval_C, ← Lg_sum, sum_pow_eq_sum_piAntidiag, map_sum, map_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    have e : ((Nat.multinomial univ f : ℕ) : C4) * ∏ i, (C (s i) * Z.H i) ^ f i
        = C ((Nat.multinomial univ f : ℂ) * ∏ i, s i ^ f i) * ∏ i, Z.H i ^ f i := by
      simp only [mul_pow, prod_mul_distrib, map_mul, map_natCast, map_prod, map_pow]
      ring
    rw [e, Lg_C_mul]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    ring
  have h2 := congrArg (coeff (Finsupp.equivFunOnFinite.symm β)) h1
  rw [coeff_C_mul, coeff_sum, sum_eq_single β] at h2
  · rw [coeff_monomial, if_pos rfl] at h2
    have h3 := Nat.multinomial_spec univ β
    rw [← hk] at h3
    have h4 : ((∏ i, (β i).factorial : ℕ) : ℂ) * (Nat.multinomial univ β : ℕ) = (k.factorial : ℕ) := by exact_mod_cast h3
    have h5 : ((Nat.multinomial univ β : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos univ β).ne'
    refine mul_left_cancel₀ h5 ?_
    rw [h2, ← h4]
    ring
  · intro f _ hf
    rw [coeff_monomial, if_neg fun e => hf (Finsupp.equivFunOnFinite.symm.injective e)]
  · intro h
    exact absurd (mem_piAntidiag.2 ⟨hk.symm, fun _ _ => mem_univ _⟩) h

end Mats

/-! ## The recursion for the coefficients -/

/-- The exponents `(x₀, x₁, x₂, x₃)`. -/
noncomputable def fs (x0 x1 x2 x3 : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x0, x1, x2, x3]

/-- A family of pairs `(r, s)`, read as `r + s e`, gives the coefficients of a polynomial. -/
def Rep (e : ℂ) (f : Fam ℂ) (P : C4) : Prop := ∀ x0 x1 x2 x3, (f x0 x1 x2 x3).1 + e * (f x0 x1 x2 x3).2 = coeff (fs x0 x1 x2 x3) P

variable {e : ℂ}

theorem zP_val : (zP : ℂ × ℂ).1 + e * (zP : ℂ × ℂ).2 = 0 := by simp [zP]

theorem coeff_shift (i : Fin 4) (m : Fin 4 →₀ ℕ) (P : C4) : (m i = 0 → coeff m (X i * P) = 0) ∧
    ∀ m', m = Finsupp.single i 1 + m' → coeff m (X i * P) = coeff m' P := by
  refine ⟨fun h => ?_, fun m' h => ?_⟩
  · rw [coeff_X_mul', if_neg]
    rw [Finsupp.mem_support_iff]
    exact fun h' => h' h
  · rw [h, coeff_X_mul]

theorem Rep.sh0 {f : Fam ℂ} {P : C4} (h : Rep e f P) : Rep e (sh0 f) (X 0 * P) := fun x0 x1 x2 x3 => by
  cases x0 with
  | zero => rw [(coeff_shift 0 _ P).1 rfl]; exact zP_val
  | succ x =>
    rw [(coeff_shift 0 _ P).2 (fs x x1 x2 x3) (by ext i; fin_cases i <;> simp [fs, add_comm])]
    exact h _ _ _ _

theorem Rep.sh1 {f : Fam ℂ} {P : C4} (h : Rep e f P) : Rep e (sh1 f) (X 1 * P) := fun x0 x1 x2 x3 => by
  cases x1 with
  | zero => rw [(coeff_shift 1 _ P).1 rfl]; exact zP_val
  | succ x =>
    rw [(coeff_shift 1 _ P).2 (fs x0 x x2 x3) (by ext i; fin_cases i <;> simp [fs, add_comm])]
    exact h _ _ _ _

theorem Rep.sh2 {f : Fam ℂ} {P : C4} (h : Rep e f P) : Rep e (sh2 f) (X 2 * P) := fun x0 x1 x2 x3 => by
  cases x2 with
  | zero => rw [(coeff_shift 2 _ P).1 rfl]; exact zP_val
  | succ x =>
    rw [(coeff_shift 2 _ P).2 (fs x0 x1 x x3) (by ext i; fin_cases i <;> simp [fs, add_comm])]
    exact h _ _ _ _

theorem Rep.sh3 {f : Fam ℂ} {P : C4} (h : Rep e f P) : Rep e (sh3 f) (X 3 * P) := fun x0 x1 x2 x3 => by
  cases x3 with
  | zero => rw [(coeff_shift 3 _ P).1 rfl]; exact zP_val
  | succ x =>
    rw [(coeff_shift 3 _ P).2 (fs x0 x1 x2 x) (by ext i; fin_cases i <;> simp [fs, add_comm])]
    exact h _ _ _ _

/-- The polynomials for the trace and the determinant. -/
noncomputable def wtr (w : Wd ℂ) : C4 := C 2 * (C w.l0 * X 0 + C w.l1 * X 1 + C w.l2 * X 2 + C w.l3 * X 3)
noncomputable def wdt (w : Wd ℂ) (e : ℂ) : C4 := X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3
  + C 2 * (C w.T * (X 0 * X 1 + X 2 * X 3) + C w.S * (X 0 * X 2 + X 1 * X 3) + C (w.F + e) * (X 0 * X 3) + C (w.G - e) * (X 1 * X 2))

theorem Rep.step {w : Wd ℂ} (he : e * e = w.D) {f g : Fam ℂ} {P Q : C4} (hf : Rep e f P) (hg : Rep e g Q) :
    Rep e (wstep w f g) (wtr w * P - wdt w e * Q) := fun x0 x1 x2 x3 => by
  have h : wtr w * P - wdt w e * Q = C 2 * (C w.l0 * (X 0 * P) + C w.l1 * (X 1 * P) + C w.l2 * (X 2 * P) + C w.l3 * (X 3 * P))
      - (X 0 * (X 0 * Q) + X 1 * (X 1 * Q) + X 2 * (X 2 * Q) + X 3 * (X 3 * Q))
      - C 2 * (C w.T * (X 0 * (X 1 * Q) + X 2 * (X 3 * Q)) + C w.S * (X 0 * (X 2 * Q) + X 1 * (X 3 * Q))
        + C (w.F + e) * (X 0 * (X 3 * Q)) + C (w.G - e) * (X 1 * (X 2 * Q))) := by unfold wtr wdt; ring
  rw [h]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  rw [← hf.sh0, ← hf.sh1, ← hf.sh2, ← hf.sh3, ← hg.sh0.sh0, ← hg.sh1.sh1, ← hg.sh2.sh2, ← hg.sh3.sh3, ← hg.sh1.sh0, ← hg.sh3.sh2,
    ← hg.sh2.sh0, ← hg.sh3.sh1, ← hg.sh3.sh0, ← hg.sh2.sh1]
  simp only [wstep, wst]
  push_cast
  linear_combination (2 * ((FP.sh0 (FP.sh3 g) x0 x1 x2 x3).2 - (FP.sh1 (FP.sh2 g) x0 x1 x2 x3).2)) * he

theorem Rep.zero : Rep e (fun _ _ _ _ => zP) 0 := fun _ _ _ _ => by rw [coeff_zero]; exact zP_val

theorem Rep.one : Rep e wV0 1 := fun x0 x1 x2 x3 => by
  classical
  rw [coeff_one]
  by_cases h : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [if_pos (by ext i; fin_cases i <;> rfl)]
    simp [wV0]
  · rw [if_neg fun h' => h ⟨(DFunLike.congr_fun h' 0).symm, (DFunLike.congr_fun h' 1).symm, (DFunLike.congr_fun h' 2).symm,
      (DFunLike.congr_fun h' 3).symm⟩]
    have : (wV0 x0 x1 x2 x3 : ℂ × ℂ) = zP := by
      unfold wV0
      split
      · exact absurd ⟨rfl, rfl, rfl, rfl⟩ h
      · rfl
    rw [this]
    exact zP_val

/-- The families `wV` are the coefficients of the polynomials `Vₙ`. -/
theorem Rep.wV {w : Wd ℂ} (he : e * e = w.D) (k : ℕ) :
    Rep e (wV w k).1 (sV (wtr w) (wdt w e) k).1 ∧ Rep e (wV w k).2 (sV (wtr w) (wdt w e) k).2 := by
  induction k with
  | zero =>
    refine ⟨by have : (sV (wtr w) (wdt w e) 0).1 = 1 := by simp [sV]
               rw [this]; exact Rep.one, ?_⟩
    have := Rep.step he (w := w) Rep.one Rep.zero
    rw [mul_one, mul_zero, sub_zero] at this
    exact this
  | succ k ih => exact ⟨ih.2, ih.2.step he ih.1⟩

/-- The relations between the matrices and the table. -/
structure Mats.Fits (Z : Mats) (w : Wd ℂ) (e : ℂ) : Prop where
  /-- the square of `e` -/
  sq : e * e = w.D
  /-- the traces -/
  tr : wtr w = Z.tr
  /-- the determinants -/
  dt : wdt w e = Z.dt

/-- **The values of the functional.** -/
theorem Mats.Fits.val {Z : Mats} {w : Wd ℂ} (h : Z.Fits w e) (x0 x1 x2 x3 : ℕ) :
    Lg (Z.H 0 ^ x0 * Z.H 1 ^ x1 * Z.H 2 ^ x2 * Z.H 3 ^ x3) = ((x0.factorial * x1.factorial * x2.factorial * x3.factorial : ℕ) : ℂ) *
      (((HE.FP.wV w (x0 + x1 + x2 + x3)).1 x0 x1 x2 x3).1 + e * ((HE.FP.wV w (x0 + x1 + x2 + x3)).1 x0 x1 x2 x3).2) := by
  have h1 := Z.Lg_prod ![x0, x1, x2, x3]
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four] at h1
  rw [(Rep.wV h.sq _).1, h.tr, h.dt]
  exact h1

end HE.FP
