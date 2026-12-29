module

public import HE.FourPointSum
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The kernels `Vₙ` are positive definite

`Vₙ` is defined by `V₀ = 1`, `V₁ = l`, `V₍ₙ₊₂₎ = l V₍ₙ₊₁₎ - g Vₙ`. With `l = 2 ⟨Y, U⟩` and `g = |Y|² |U|²` this is a positive definite
kernel on `ℝ⁴`. The proof uses the inner product `fis p q = ∑ₘ m! pₘ qₘ` of polynomials in four variables: the
multiplication by a variable is adjoint to the derivative, `Vₙ` is harmonic in `U`, and hence
`fis (Vₙ (Y, ·)) (Vₙ (U, ·)) = 2ⁿ n! Vₙ (Y, U)`.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

abbrev P4 := MvPolynomial (Fin 4) ℝ

/-- The product of the factorials of the exponents. -/
def fac (m : Fin 4 →₀ ℕ) : ℝ := ∏ i, ((m i).factorial : ℝ)

theorem fac_pos (m : Fin 4 →₀ ℕ) : 0 < fac m := prod_pos fun i _ => by exact_mod_cast (m i).factorial_pos

/-- The inner product of two polynomials. -/
noncomputable def fis (p q : P4) : ℝ := ∑ m ∈ p.support, coeff m p * coeff m q * fac m

theorem fis_eq {p : P4} {S : Finset (Fin 4 →₀ ℕ)} (h : p.support ⊆ S) (q : P4) : fis p q = ∑ m ∈ S, coeff m p * coeff m q * fac m :=
  sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm, zero_mul, zero_mul]

theorem fis_comm (p q : P4) : fis p q = fis q p := by
  classical
  rw [fis_eq (subset_union_left (s₂ := q.support)), fis_eq (subset_union_right (s₁ := p.support))]
  exact sum_congr rfl fun m _ => by ring

theorem fis_add (p q r : P4) : fis p (q + r) = fis p q + fis p r := by
  unfold fis
  rw [← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [coeff_add]; ring

theorem fis_mul (p q : P4) (c : ℝ) : fis p (C c * q) = c * fis p q := by
  unfold fis
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by rw [coeff_C_mul]; ring

theorem fis_sum {ι : Type} (s : Finset ι) (p : P4) (f : ι → P4) : fis p (∑ i ∈ s, f i) = ∑ i ∈ s, fis p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fis]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, fis_add, ih]

theorem fis_add_left (p q r : P4) : fis (q + r) p = fis q p + fis r p := by
  rw [fis_comm, fis_add, fis_comm p q, fis_comm p r]

theorem fis_sum_left {ι : Type} (s : Finset ι) (p : P4) (f : ι → P4) : fis (∑ i ∈ s, f i) p = ∑ i ∈ s, fis (f i) p := by
  rw [fis_comm, fis_sum]
  exact sum_congr rfl fun i _ => fis_comm _ _

theorem fis_mul_left (p q : P4) (c : ℝ) : fis (C c * q) p = c * fis q p := by rw [fis_comm, fis_mul, fis_comm]

theorem fis_self_nonneg (p : P4) : 0 ≤ fis p p :=
  sum_nonneg fun m _ => mul_nonneg (mul_self_nonneg _) (fac_pos m).le

theorem fis_X (i : Fin 4) (p q : P4) : fis (X i * p) q = fis p (pderiv i q) := by
  unfold fis
  rw [support_X_mul, sum_map]
  refine sum_congr rfl fun m _ => ?_
  rw [addLeftEmbedding_apply, coeff_X_mul, coeff_pderiv, add_comm (Finsupp.single i 1) m]
  have : fac (m + Finsupp.single i 1) = (m i + 1) * fac m := by
    unfold fac
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => ((m j).factorial : ℝ)) (mem_univ i), ← mul_assoc]
    congr 1
    · simp [Nat.factorial_succ]
    · refine prod_congr rfl fun j hj => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
  rw [this]
  ring

/-- The derivative in the direction `Y`. -/
noncomputable def dir (Y : Fin 4 → ℝ) (q : P4) : P4 := ∑ i, C (Y i) * pderiv i q

/-- The Laplace operator. -/
noncomputable def lap (q : P4) : P4 := ∑ i, pderiv i (pderiv i q)

/-- The linear form `⟨Y, ·⟩`. -/
noncomputable def lin (Y : Fin 4 → ℝ) : P4 := ∑ i, C (Y i) * X i

/-- The square of the length. -/
noncomputable def rho : P4 := ∑ i, X i * X i

theorem fis_lin (Y : Fin 4 → ℝ) (p q : P4) : fis (lin Y * p) q = fis p (dir Y q) := by
  unfold lin dir
  rw [sum_mul, fis_sum_left, fis_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, fis_mul_left, fis_X, fis_mul]

theorem fis_rho (p q : P4) : fis (rho * p) q = fis p (lap q) := by
  unfold rho lap
  rw [sum_mul, fis_sum_left, fis_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, fis_X, fis_X]

theorem pderiv_lin (Y : Fin 4 → ℝ) (i : Fin 4) : pderiv i (lin Y) = C (Y i) := by
  unfold lin
  rw [map_sum, sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
  · simp

theorem pderiv_rho (i : Fin 4) : pderiv i rho = 2 * X i := by
  unfold rho
  rw [map_sum, sum_eq_single i]
  · rw [pderiv_mul, pderiv_X_self]; ring
  · intro j _ hj; rw [pderiv_mul, pderiv_X_of_ne hj]; ring
  · simp

theorem isHomogeneous_lin (Y : Fin 4 → ℝ) : (lin Y).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C (Fin 4) (Y i)).mul (isHomogeneous_X ℝ i)

theorem isHomogeneous_rho : rho.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

theorem isHomogeneous_dir (Y : Fin 4 → ℝ) {q : P4} {n : ℕ} (h : q.IsHomogeneous (n + 1)) : (dir Y q).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C (Fin 4) (Y i)).mul h.pderiv

/-- A power of a linear form gives the value at the point. -/
theorem fis_lin_pow (Y : Fin 4 → ℝ) : ∀ (n : ℕ) (q : P4), q.IsHomogeneous n → fis (lin Y ^ n) q = n.factorial * eval Y q
  | 0, q, h => by
    rw [(totalDegree_eq_zero_iff_eq_C (p := q)).1 (Nat.le_zero.1 h.totalDegree_le)]
    rw [pow_zero, show (1 : P4) = monomial 0 1 from rfl]
    simp [fis, fac]
  | n + 1, q, h => by
    have e : eval Y (dir Y q) = (n + 1 : ℕ) * eval Y q := by
      have := congrArg (eval Y) h.sum_X_mul_pderiv
      rw [map_sum, map_nsmul, nsmul_eq_mul] at this
      rw [← this, dir, map_sum]
      exact sum_congr rfl fun i _ => by simp
    rw [pow_succ', fis_lin, fis_lin_pow Y n _ (isHomogeneous_dir Y h), e, Nat.factorial_succ]
    push_cast
    ring

/-! ## The polynomials `Vₙ` -/

/-- `Vₙ` as a polynomial in the second point. -/
noncomputable def vP (Y : Fin 4 → ℝ) (y : ℝ) (n : ℕ) : P4 := (sV (C 2 * lin Y) (C y * rho) n).1

theorem sV_snd {A : Type} [Add A] [Mul A] [Sub A] [IntCast A] (l g : A) (n : ℕ) : (sV l g n).2 = (sV l g (n + 1)).1 := rfl

theorem vP_zero (Y : Fin 4 → ℝ) (y : ℝ) : vP Y y 0 = 1 := by simp [vP, sV]

theorem vP_one (Y : Fin 4 → ℝ) (y : ℝ) : vP Y y 1 = C 2 * lin Y := rfl

theorem vP_succ (Y : Fin 4 → ℝ) (y : ℝ) (n : ℕ) :
    vP Y y (n + 2) = C 2 * lin Y * vP Y y (n + 1) - C y * rho * vP Y y n := rfl

theorem vP_hom (Y : Fin 4 → ℝ) (y : ℝ) (n : ℕ) : (vP Y y n).IsHomogeneous n ∧ (vP Y y (n + 1)).IsHomogeneous (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by rw [vP_zero]; exact isHomogeneous_one _ _, ?_⟩
    rw [vP_one]; simpa using (isHomogeneous_C (Fin 4) (2 : ℝ)).mul (isHomogeneous_lin Y)
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [vP_succ]
    refine IsHomogeneous.sub ?_ ?_
    · have := ((isHomogeneous_C (Fin 4) (2 : ℝ)).mul (isHomogeneous_lin Y)).mul ih.2
      rwa [show 0 + 1 + (n + 1) = n + 1 + 1 by ring] at this
    · have := ((isHomogeneous_C (Fin 4) y).mul isHomogeneous_rho).mul ih.1
      rwa [show 0 + 2 + n = n + 1 + 1 by ring] at this

theorem dir_mul (Y : Fin 4 → ℝ) (p q : P4) : dir Y (p * q) = dir Y p * q + p * dir Y q := by
  unfold dir
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [pderiv_mul]; ring

theorem dir_sub (Y : Fin 4 → ℝ) (p q : P4) : dir Y (p - q) = dir Y p - dir Y q := by
  unfold dir
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [map_sub]; ring

theorem dir_C (Y : Fin 4 → ℝ) (c : ℝ) : dir Y (C c) = 0 := by simp [dir]

theorem dir_lin (Y : Fin 4 → ℝ) : dir Y (lin Y) = C (∑ i, Y i ^ 2) := by
  unfold dir
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [pderiv_lin, ← C_mul, sq]

theorem dir_rho (Y : Fin 4 → ℝ) : dir Y rho = C 2 * lin Y := by
  unfold dir lin
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [pderiv_rho, show (C 2 : P4) = 2 from rfl]; ring

theorem dir_vP (Y : Fin 4 → ℝ) (y : ℝ) (hy : ∑ i, Y i ^ 2 = y) (n : ℕ) :
    dir Y (vP Y y (n + 1)) = C ((n + 2) * y) * vP Y y n ∧ dir Y (vP Y y (n + 2)) = C ((n + 3) * y) * vP Y y (n + 1) := by
  induction n with
  | zero =>
    have h1 : dir Y (vP Y y 1) = C (2 * y) * vP Y y 0 := by
      rw [vP_one, vP_zero, dir_mul, dir_C, dir_lin, hy, mul_one, zero_mul, zero_add, ← C_mul]
    refine ⟨by simpa using h1, ?_⟩
    rw [vP_succ, dir_sub, dir_mul, h1, dir_mul, dir_mul, dir_mul, dir_C, dir_C, dir_rho, dir_lin, hy, vP_zero, vP_one,
      show dir Y (1 : P4) = 0 from by simpa using dir_C Y 1]
    simp only [C_mul, C_add, map_ofNat, Nat.cast_zero, map_zero]
    ring
  | succ n ih =>
    refine ⟨by have := ih.2; push_cast at this ⊢; convert this using 3; ring, ?_⟩
    rw [vP_succ, dir_sub, dir_mul _ (C 2 * lin Y), ih.2, dir_mul _ (C y * rho), ih.1, dir_mul, dir_mul, dir_C, dir_C, dir_rho, dir_lin, hy]
    rw [vP_succ Y y n]
    push_cast
    simp only [C_mul, C_add, map_ofNat, map_natCast, map_one]
    ring

theorem lap_sub (p q : P4) : lap (p - q) = lap p - lap q := by
  unfold lap
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [map_sub, map_sub]

theorem lap_C_mul (c : ℝ) (p : P4) : lap (C c * p) = C c * lap p := by
  unfold lap
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [pderiv_C_mul, pderiv_C_mul]

theorem lap_lin_mul (Y : Fin 4 → ℝ) (p : P4) : lap (lin Y * p) = lin Y * lap p + C 2 * dir Y p := by
  unfold lap dir
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, pderiv_lin, pderiv_C, show (C 2 : P4) = 2 from rfl]
  ring

theorem lap_rho_mul {p : P4} {n : ℕ} (h : p.IsHomogeneous n) : lap (rho * p) = rho * lap p + C (4 * (n : ℝ) + 8) * p := by
  have e := h.sum_X_mul_pderiv
  have : lap (rho * p) = rho * lap p + 4 * ∑ i, X i * pderiv i p + 8 * p := by
    have h8 : (8 : P4) * p = ∑ _i : Fin 4, 2 * p := by simp; ring
    unfold lap
    rw [h8, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, pderiv_rho, pderiv_mul, pderiv_X_self,
      show pderiv i (2 : P4) = 0 from pderiv_C (R := ℝ) (i := i) (a := 2)]
    ring
  rw [this, e]
  simp only [C_mul, C_add, map_ofNat, map_natCast, nsmul_eq_mul]
  ring

theorem lap_vP (Y : Fin 4 → ℝ) (y : ℝ) (hy : ∑ i, Y i ^ 2 = y) (n : ℕ) : lap (vP Y y n) = 0 ∧ lap (vP Y y (n + 1)) = 0 := by
  induction n with
  | zero =>
    refine ⟨by rw [vP_zero]; simp [lap], ?_⟩
    rw [vP_one, lap_C_mul]
    simp [lap, pderiv_lin]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [vP_succ, lap_sub, mul_assoc, lap_C_mul, lap_lin_mul, ih.2, mul_assoc, lap_C_mul, lap_rho_mul (vP_hom Y y n).1, ih.1,
      (dir_vP Y y hy n).1]
    simp only [C_mul, C_add, map_ofNat, map_natCast]
    ring

/-- `Vₙ` is a power of the linear form plus a multiple of the square of the length. -/
theorem vP_eq (Y : Fin 4 → ℝ) (y : ℝ) (n : ℕ) :
    (∃ p, vP Y y n = C (2 ^ n) * lin Y ^ n + rho * p) ∧ ∃ p, vP Y y (n + 1) = C (2 ^ (n + 1)) * lin Y ^ (n + 1) + rho * p := by
  induction n with
  | zero => exact ⟨⟨0, by simp [vP_zero]⟩, ⟨0, by simp [vP_one]⟩⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨p, hp⟩ := ih.2
    refine ⟨C 2 * lin Y * p - C y * vP Y y n, ?_⟩
    rw [vP_succ, hp]
    simp only [pow_succ, C_mul]
    ring

/-- The reproducing property. -/
theorem fis_vP (Y U : Fin 4 → ℝ) (y u : ℝ) (hu : ∑ i, U i ^ 2 = u) (n : ℕ) :
    fis (vP Y y n) (vP U u n) = 2 ^ n * n.factorial * eval Y (vP U u n) := by
  obtain ⟨p, hp⟩ := (vP_eq Y y n).1
  rw [hp, fis_add_left, fis_mul_left, fis_rho, (lap_vP U u hu n).1, fis_lin_pow Y n _ (vP_hom U u n).1]
  simp [fis, mul_assoc]

/-- A ring homomorphism is a relation compatible with the operations. -/
theorem Rl.ofHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Rl (fun x y => f x = y) where
  add h₁ h₂ := by rw [map_add, h₁, h₂]
  sub h₁ h₂ := by rw [map_sub, h₁, h₂]
  mul h₁ h₂ := by rw [map_mul, h₁, h₂]
  cst z := map_intCast f z

theorem eval_vP (Y U : Fin 4 → ℝ) (u : ℝ) (n : ℕ) :
    eval Y (vP U u n) = (sV (2 * ∑ i, Y i * U i) ((∑ i, Y i ^ 2) * u) n).1 := by
  refine ((Rl.ofHom (eval Y)).sV ?_ ?_ n).1
  · simp only [lin, map_mul, map_sum, eval_C, eval_X]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm _ _
  · simp only [rho, map_mul, map_sum, eval_C, eval_X]
    rw [mul_comm]
    congr 1
    exact sum_congr rfl fun i _ => (sq _).symm

/-- `Vₙ (2 ⟨Y, U⟩, |Y|² |U|²)` is a positive definite kernel on `ℝ⁴`. -/
theorem sV_nonneg {ι : Type} (s : Finset ι) (Y : ι → Fin 4 → ℝ) (c : ι → ℝ) (n : ℕ) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, c k * c l * (sV (2 * ∑ i, Y k i * Y l i) ((∑ i, Y k i ^ 2) * ∑ i, Y l i ^ 2) n).1 := by
  let P : P4 := ∑ k ∈ s, C (c k) * vP (Y k) (∑ i, Y k i ^ 2) n
  have h : fis P P = 2 ^ n * n.factorial *
      ∑ k ∈ s, ∑ l ∈ s, c k * c l * (sV (2 * ∑ i, Y k i * Y l i) ((∑ i, Y k i ^ 2) * ∑ i, Y l i ^ 2) n).1 := by
    simp only [P]
    rw [fis_sum_left, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [fis_mul_left, fis_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [fis_mul, fis_vP _ _ _ _ rfl, eval_vP]
    ring
  have h2 : (0 : ℝ) < 2 ^ n * n.factorial := by positivity
  have h3 := fis_self_nonneg P
  rw [h] at h3
  exact nonneg_of_mul_nonneg_right h3 h2

end HE.FP
