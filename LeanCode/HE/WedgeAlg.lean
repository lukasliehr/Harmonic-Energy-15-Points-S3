module

public import HE.FourPointWedge
public import HE.FourPointSum
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Antidiag.Nat

/-!
# The kernels of the wedge blocks: algebra

The sum with the coefficients `wcf` is a product of a power of `H₀ H₃ - H₁ H₂` and a coefficient of a power of a bilinear form. If the `H_i`
are inner products of vectors with two components, then both are sums of products of functions of the two pairs.
-/

@[expose] public section

namespace HE.FP

open Finset Polynomial

theorem fct_eq : ∀ n, fct n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [fct, fct_eq n, Nat.factorial_succ]

theorem chs_eq : ∀ n k, chs n k = n.choose k
  | 0, 0 => rfl
  | n + 1, 0 => rfl
  | 0, k + 1 => rfl
  | n + 1, k + 1 => by rw [chs, chs_eq n k, chs_eq n (k + 1), Nat.choose_succ_succ]

theorem sumA_range {A : Type} [CommRing A] (f : ℕ → A) : ∀ n, sumA ((List.range n).map f) = ∑ i ∈ range n, f i
  | 0 => by simp [sumA]
  | n + 1 => by
    rw [sumA_eq, List.range_succ, List.map_append, List.sum_append, ← sumA_eq, sumA_range f n, sum_range_succ]
    simp

/-- The multinomial coefficient. -/
theorem multi_eq {n a b i : ℕ} (h1 : i ≤ a) (h2 : i ≤ b) (h3 : a + b ≤ n + i) :
    n.factorial / (i.factorial * ((a - i).factorial * (b - i).factorial) * (n + i - (a + b)).factorial)
      = n.choose b * ((n - b).choose (a - i) * b.choose i) := by
  have e1 := Nat.choose_mul_factorial_mul_factorial (show b ≤ n by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show a - i ≤ n - b by omega)
  have e3 := Nat.choose_mul_factorial_mul_factorial h2
  rw [show n - b - (a - i) = n + i - (a + b) by omega] at e2
  refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
  rw [← e1, ← e2, ← e3]
  ring

section ring

variable {R : Type} [CommRing R]

/-- The coefficients of the power of a linear polynomial. -/
theorem coeff_lin (p q : R) (n b : ℕ) : ((C p + X * C q) ^ n).coeff b = n.choose b * (p ^ (n - b) * q ^ b) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have h : ∀ m ∈ range (n + 1), ((X * C q) ^ m * C p ^ (n - m) * ((n.choose m : ℕ) : R[X])).coeff b
      = if b = m then n.choose m * (p ^ (n - m) * q ^ m) else 0 := by
    intro m _
    have : (X * C q) ^ m * C p ^ (n - m) * ((n.choose m : ℕ) : R[X]) = C (n.choose m * (p ^ (n - m) * q ^ m)) * X ^ m := by
      simp only [mul_pow, map_mul, map_pow, map_natCast]
      ring
    rw [this, coeff_C_mul_X_pow]
  rw [sum_congr rfl h, sum_ite_eq]
  split_ifs with h1
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using h1)]
    simp

/-- The functions of one pair. -/
noncomputable def ca (n r a : ℕ) (y0 y1 z0 z1 : R) : R := ((C y1 + X * C z1) ^ r * (C y0 + X * C z0) ^ (n - r)).coeff a

theorem ca_map {S : Type} [CommRing S] (f : R →+* S) (n r a : ℕ) (y0 y1 z0 z1 : R) :
    f (ca n r a y0 y1 z0 z1) = ca n r a (f y0) (f y1) (f z0) (f z1) := by
  unfold ca
  rw [← Polynomial.coeff_map]
  simp

/-- The coefficient of a power of the bilinear form. -/
def bf (n a b : ℕ) (H0 H1 H2 H3 : R) : R :=
  ∑ i ∈ range (n + 1), if i ≤ a ∧ i ≤ b ∧ a + b ≤ n + i then
    ((n.choose b * ((n - b).choose (a - i) * b.choose i) : ℕ) : R) * (H0 ^ (n + i - (a + b)) * H1 ^ (b - i) * H2 ^ (a - i) * H3 ^ i) else 0

theorem bf_eq (n a b : ℕ) (H0 H1 H2 H3 : R) :
    bf n a b H0 H1 H2 H3 = n.choose b * ((C H0 + X * C H2) ^ (n - b) * (C H1 + X * C H3) ^ b).coeff a := by
  have hA : ∑ x ∈ antidiagonal a, ((C H1 + X * C H3 : R[X]) ^ b).coeff x.1 * ((C H0 + X * C H2 : R[X]) ^ (n - b)).coeff x.2
      = ∑ i ∈ range (a + 1), ((C H1 + X * C H3 : R[X]) ^ b).coeff i * ((C H0 + X * C H2 : R[X]) ^ (n - b)).coeff (a - i) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((C H1 + X * C H3 : R[X]) ^ b).coeff i * ((C H0 + X * C H2 : R[X]) ^ (n - b)).coeff j) a
  rw [mul_comm ((C H0 + X * C H2) ^ (n - b)), coeff_mul, hA, mul_sum]
  let f : ℕ → R := fun i => if i ≤ a ∧ i ≤ b ∧ a + b ≤ n + i then
    ((n.choose b * ((n - b).choose (a - i) * b.choose i) : ℕ) : R) * (H0 ^ (n + i - (a + b)) * H1 ^ (b - i) * H2 ^ (a - i) * H3 ^ i) else 0
  have h1 : bf n a b H0 H1 H2 H3 = ∑ i ∈ range (n + a + 1), f i := by
    refine sum_subset (range_subset_range.2 (by omega)) fun i _ h => if_neg fun h' => h ?_
    rw [mem_range]
    omega
  have h2 : ∑ i ∈ range (a + 1), f i = ∑ i ∈ range (n + a + 1), f i := by
    refine sum_subset (range_subset_range.2 (by omega)) fun i _ h => if_neg fun h' => h ?_
    rw [mem_range]
    omega
  rw [h1, ← h2]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [coeff_lin, coeff_lin]
  simp only [f]
  split_ifs with h
  · rw [show n - b - (a - i) = n + i - (a + b) by omega]
    push_cast
    ring
  · by_cases h3 : b ≤ n
    · by_cases h4 : i ≤ b
      · rw [Nat.choose_eq_zero_of_lt (show n - b < a - i by omega)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (show b < i by omega)]
        simp
    · rw [Nat.choose_eq_zero_of_lt (show n < b by omega)]
      simp

/-- If the `H_i` are inner products of vectors with two components, then the coefficient is a sum of products. -/
theorem bf_split (n a b : ℕ) (y0 y1 z0 z1 u0 u1 v0 v1 : R) :
    bf n a b (y0 * u0 + y1 * u1) (y0 * v0 + y1 * v1) (z0 * u0 + z1 * u1) (z0 * v0 + z1 * v1)
      = ∑ r ∈ range (n + 1), n.choose r * (ca n r a y0 y1 z0 z1 * ca n r b u0 u1 v0 v1) := by
  let p0 : R[X] := C y0 + X * C z0
  let p1 : R[X] := C y1 + X * C z1
  let q0 : R[X] := C u0 + X * C v0
  let q1 : R[X] := C u1 + X * C v1
  let A0 : R[X] := C (y0 * u0 + y1 * u1) + X * C (z0 * u0 + z1 * u1)
  let A1 : R[X] := C (y0 * v0 + y1 * v1) + X * C (z0 * v0 + z1 * v1)
  have h1 : (C A0 + X * C A1 : R[X][X]) = C p1 * q1.map C + C p0 * q0.map C := by
    simp only [A0, A1, p0, p1, q0, q1, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_add, map_mul]
    ring
  have h2 := congrArg (fun P : R[X][X] => ((P ^ n).coeff b).coeff a) h1
  simp only [coeff_lin] at h2
  rw [bf_eq]
  have h3 : ((((n.choose b : ℕ) : R[X]) * (A0 ^ (n - b) * A1 ^ b)).coeff a) = n.choose b * (A0 ^ (n - b) * A1 ^ b).coeff a := by
    rw [← C_eq_natCast, coeff_C_mul]
  rw [h3] at h2
  refine h2.trans ?_
  rw [add_pow, finsetSum_coeff, finsetSum_coeff]
  refine sum_congr rfl fun r _ => ?_
  have h4 : (C p1 * q1.map C) ^ r * (C p0 * q0.map C) ^ (n - r) * ((n.choose r : ℕ) : R[X][X])
      = C (((n.choose r : ℕ) : R[X]) * (p1 ^ r * p0 ^ (n - r))) * (q1 ^ r * q0 ^ (n - r)).map C := by
    simp only [mul_pow, map_mul, map_pow, map_natCast, Polynomial.map_mul, Polynomial.map_pow]
    ring
  rw [h4, coeff_C_mul, Polynomial.coeff_map, coeff_mul_C, ← C_eq_natCast, coeff_C_mul]
  simp only [ca, p0, p1, q0, q1]
  ring

/-- The power of the determinant. -/
theorem det_pow (m : ℕ) (H0 H1 H2 H3 : R) : (H0 * H3 - H1 * H2) ^ m
    = ∑ j ∈ range (m + 1), ((-1 : ℤ) ^ j * (m.choose j : ℕ) : ℤ) * ((H0 * H3) ^ (m - j) * (H1 * H2) ^ j) := by
  rw [show H0 * H3 - H1 * H2 = -(H1 * H2) + H0 * H3 by ring, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [neg_pow]
  push_cast
  ring

/-- The sum with the coefficients `wcf` for a function that is the product of the factorials and `L (H^β)`. -/
theorem wcf_sum {S : Type} [CommRing S] (L : R →+ S) (hL : ∀ (z : ℤ) x, L (z * x) = z * L x) (n m a b : ℕ) (H0 H1 H2 H3 : R)
    (G : ℕ → ℕ → ℕ → ℕ → S)
    (hG : ∀ x0 x1 x2 x3, x0 + x1 + x2 + x3 = n + 2 * m → L (H0 ^ x0 * H1 ^ x1 * H2 ^ x2 * H3 ^ x3)
      = ((x0.factorial * x1.factorial * x2.factorial * x3.factorial : ℕ) : S) * G x0 x1 x2 x3) :
    sumA ((List.range (n + 1)).map fun i => sumA ((List.range (m + 1)).map fun j =>
      ((wcf n m a b i j : ℤ) : S) * G (n + i - (a + b) + (m - j)) (b - i + j) (a - i + j) (i + (m - j))))
      = L ((H0 * H3 - H1 * H2) ^ m * bf n a b H0 H1 H2 H3) := by
  rw [sumA_range, bf, mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sumA_range]
  by_cases h : i ≤ a ∧ i ≤ b ∧ a + b ≤ n + i
  · rw [if_pos h, det_pow, sum_mul, map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [wcf, if_pos h]
    simp only [fct_eq, chs_eq]
    rw [multi_eq h.1 h.2.1 h.2.2]
    have e : ((-1 : ℤ) ^ j * (m.choose j : ℕ) : ℤ) * ((H0 * H3) ^ (m - j) * (H1 * H2) ^ j)
        * (((n.choose b * ((n - b).choose (a - i) * b.choose i) : ℕ) : R) * (H0 ^ (n + i - (a + b)) * H1 ^ (b - i) * H2 ^ (a - i) * H3 ^ i))
        = (((-1 : ℤ) ^ j * (m.choose j : ℕ) * (n.choose b * ((n - b).choose (a - i) * b.choose i) : ℕ) : ℤ) : R)
          * (H0 ^ (n + i - (a + b) + (m - j)) * H1 ^ (b - i + j) * H2 ^ (a - i + j) * H3 ^ (i + (m - j))) := by
      simp only [pow_add, mul_pow]
      push_cast
      ring
    rw [e, hL, hG _ _ _ _ (by omega)]
    push_cast
    ring
  · rw [if_neg h, mul_zero, map_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [wcf, if_neg h]
    simp

end ring

end HE.FP
