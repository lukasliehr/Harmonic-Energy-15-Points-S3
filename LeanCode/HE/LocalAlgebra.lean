module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# The local theorem, first part: matrix algebra

Let `X` be the matrix with the rows `x_i` (the minimizer) and `Y` the matrix with the rows `y_i` (another configuration
with almost the same Gram matrix). Instead of an alignment of the two configurations by an orthogonal map (polar
decomposition), we use the following identities. Let `Xh` be a matrix with `Xhᵀ X = 1`, and

`A = Xhᵀ Y`, `Z = Y - X A`, `S = A Aᵀ - 1`, `U = Z Aᵀ`, `V = U + X S / 2`.

Then `Y Yᵀ - X Xᵀ = X Vᵀ + V Xᵀ + Z Zᵀ` exactly, `Xhᵀ V = S / 2` is symmetric, and `V` is small if the difference of the Gram
matrices is small. Only finite sums and the inequality of Cauchy and Schwarz are needed.

`local_core`: if a quadratic form is positive definite, then `½ tr (Ω Δ) + ∑ b_ij Δ_ij²` is at least a positive multiple of
`|V|²`, where `Δ = Y Yᵀ - X Xᵀ`.
-/

@[expose] public section

namespace HE.Local

open Finset Matrix

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- The square of the Frobenius norm. -/
def fr (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- The inner product that belongs to the Frobenius norm. -/
def ipr (A B : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

theorem fr_nonneg (A : Matrix m n ℝ) : 0 ≤ fr A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem fr_transpose (A : Matrix m n ℝ) : fr Aᵀ = fr A := by
  unfold fr
  rw [sum_comm]
  rfl

theorem fr_eq_ipr (A : Matrix m n ℝ) : fr A = ipr A A := by
  unfold fr ipr
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sq _

theorem ipr_comm (A B : Matrix m n ℝ) : ipr A B = ipr B A :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem ipr_eq_trace (A B : Matrix m n ℝ) : ipr A B = trace (Aᵀ * B) := by
  unfold ipr
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  rw [sum_comm]

theorem ipr_add (A B C : Matrix m n ℝ) : ipr A (B + C) = ipr A B + ipr A C := by
  simp only [ipr, Matrix.add_apply, mul_add, sum_add_distrib]

theorem ipr_smul (r : ℝ) (A B : Matrix m n ℝ) : ipr A (r • B) = r * ipr A B := by
  simp only [ipr, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem fr_add (A B : Matrix m n ℝ) : fr (A + B) = fr A + 2 * ipr A B + fr B := by
  simp only [fr, ipr, Matrix.add_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem fr_smul (r : ℝ) (A : Matrix m n ℝ) : fr (r • A) = r ^ 2 * fr A := by
  simp only [fr, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The inequality of Cauchy and Schwarz. -/
theorem ipr_sq_le (A B : Matrix m n ℝ) : ipr A B ^ 2 ≤ fr A * fr B := by
  have h := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ) (fun q : m × n => A q.1 q.2) (fun q => B q.1 q.2)
  rwa [sum_product, sum_product, sum_product] at h

theorem abs_ipr_le (A B : Matrix m n ℝ) {r : ℝ} (hr : 0 ≤ r) (h : fr A * fr B ≤ r ^ 2) : |ipr A B| ≤ r :=
  abs_le_of_sq_le_sq ((ipr_sq_le A B).trans h) hr

theorem fr_mul_le (A : Matrix m n ℝ) (B : Matrix n p ℝ) : fr (A * B) ≤ fr A * fr B := by
  have h : ∀ i j, (A * B) i j ^ 2 ≤ (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 := fun i j => by
    rw [mul_apply]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  calc fr (A * B) ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = fr A * fr B := by
        unfold fr
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
        congr 1
        exact sum_comm

theorem eq_zero_of_fr (A : Matrix m n ℝ) (h : fr A ≤ 0) : A = 0 := by
  have h0 : fr A = 0 := le_antisymm h (fr_nonneg A)
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun _ _ => sq_nonneg _).1 h0
  ext i j
  have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 (h1 i (mem_univ i)) j (mem_univ j)
  exact (pow_eq_zero_iff two_ne_zero).1 h2

variable [DecidableEq n]

/-- For a square matrix, `AᵀA - 1` and `AAᵀ - 1` have the same norm. -/
theorem fr_gram_comm (A : Matrix n n ℝ) : fr (Aᵀ * A - 1) = fr (A * Aᵀ - 1) := by
  have e1 : fr (Aᵀ * A - 1) = trace (Aᵀ * A * (Aᵀ * A)) - 2 * trace (Aᵀ * A) + trace (1 : Matrix n n ℝ) := by
    rw [fr_eq_ipr, ipr_eq_trace, transpose_sub, transpose_mul, transpose_transpose, transpose_one]
    have : (Aᵀ * A - 1) * (Aᵀ * A - 1) = Aᵀ * A * (Aᵀ * A) - (Aᵀ * A + Aᵀ * A) + 1 := by noncomm_ring
    rw [this, trace_add, trace_sub, trace_add]
    ring
  have e2 : fr (A * Aᵀ - 1) = trace (A * Aᵀ * (A * Aᵀ)) - 2 * trace (A * Aᵀ) + trace (1 : Matrix n n ℝ) := by
    rw [fr_eq_ipr, ipr_eq_trace, transpose_sub, transpose_mul, transpose_transpose, transpose_one]
    have : (A * Aᵀ - 1) * (A * Aᵀ - 1) = A * Aᵀ * (A * Aᵀ) - (A * Aᵀ + A * Aᵀ) + 1 := by noncomm_ring
    rw [this, trace_add, trace_sub, trace_add]
    ring
  rw [e1, e2, trace_mul_comm Aᵀ A]
  congr 2
  have e3 : Aᵀ * A * (Aᵀ * A) = Aᵀ * (A * Aᵀ * A) := by simp only [Matrix.mul_assoc]
  rw [e3, trace_mul_comm]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **The core of the local theorem.** `Δ = Y Yᵀ - X Xᵀ` is the difference of two Gram matrices, `Xhᵀ X = 1`, and `Ω X = 0`. If
the quadratic form `½ tr (Ω V Vᵀ) + (1 - ν) ∑ b_ij (X Vᵀ + V Xᵀ)_ij² + κ |Xhᵀ V - Vᵀ Xh|²` is at least `lam |V|²`, and if `Δ` is
small, then `½ tr (Ω Δ) + ∑ b_ij Δ_ij²` is not negative, and it is zero only if `Y = X A` with an orthogonal matrix `A`. -/
theorem local_core (X Xh Y : Matrix m n ℝ) (G : Matrix n n ℝ) (Om b : Matrix m m ℝ) (hX : Xhᵀ * X = 1) (hG : X = Xh * G)
    (hOs : Omᵀ = Om) (hOX : Om * X = 0) {lam ν κ h P0 τ w β : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hb0 : ∀ i j, 0 ≤ b i j) (hbβ : ∀ i j, b i j ≤ β) (hh : fr Xh ≤ h) (hP : fr (Y * Yᵀ - X * Xᵀ) * h ≤ P0)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) (hτ : 4 * h * P0 ≤ τ ^ 2) (hw0 : 0 ≤ w) (hw : fr Om ≤ w ^ 2)
    (hlam : w * τ + 4 * β / ν * P0 < lam)
    (hQ : ∀ V : Matrix m n ℝ, lam * fr V ≤ 1 / 2 * ipr Om (V * Vᵀ)
      + ∑ i, ∑ j, (1 - ν) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 + κ * fr (Xhᵀ * V - (Xhᵀ * V)ᵀ)) :
    0 ≤ 1 / 2 * ipr Om (Y * Yᵀ - X * Xᵀ) + ∑ i, ∑ j, b i j * (Y * Yᵀ - X * Xᵀ) i j ^ 2 ∧
    (1 / 2 * ipr Om (Y * Yᵀ - X * Xᵀ) + ∑ i, ∑ j, b i j * (Y * Yᵀ - X * Xᵀ) i j ^ 2 ≤ 0 →
      ∃ A : Matrix n n ℝ, A * Aᵀ = 1 ∧ Y = X * A) := by
  obtain ⟨A, hA⟩ : ∃ A, A = Xhᵀ * Y := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y - X * A := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = A * Aᵀ - 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Z * Aᵀ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = U + (1 / 2 : ℝ) • (X * S) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Y * Yᵀ - X * Xᵀ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Aᵀ * A - 1 := ⟨_, rfl⟩
  have hSs : Sᵀ = S := by rw [hS]; simp
  have hTs : Tᵀ = T := by rw [hT]; simp
  have hY : Y = Z + X * A := by rw [hZ]; abel
  have hAA : A * Aᵀ = S + 1 := by rw [hS]; abel
  have hAA' : Aᵀ * A = T + 1 := by rw [hT]; abel
  -- the orthogonality relations
  have hXhZ : Xhᵀ * Z = 0 := by
    rw [hZ, Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, hA, sub_self]
  have hZXh : Zᵀ * Xh = 0 := by
    have := congrArg transpose hXhZ
    simpa using this
  have hXZ : Xᵀ * Z = 0 := by
    rw [hG, transpose_mul, Matrix.mul_assoc, hXhZ, Matrix.mul_zero]
  have hXU : Xᵀ * U = 0 := by rw [hU, ← Matrix.mul_assoc, hXZ, Matrix.zero_mul]
  have hXXh : Xᵀ * Xh = 1 := by
    have := congrArg transpose hX
    simpa using this
  have hXhU : Xhᵀ * U = 0 := by rw [hU, ← Matrix.mul_assoc, hXhZ, Matrix.zero_mul]
  have hXhV : Xhᵀ * V = (1 / 2 : ℝ) • S := by
    rw [hV, Matrix.mul_add, hXhU, zero_add, Matrix.mul_smul, ← Matrix.mul_assoc, hX, Matrix.one_mul]
  -- the difference of the Gram matrices
  have hDV : D = X * Vᵀ + V * Xᵀ + Z * Zᵀ := by
    rw [hD, hY, hV, hU]
    simp only [transpose_add, transpose_mul, transpose_smul, transpose_transpose, hSs, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have e : X * A * (Aᵀ * Xᵀ) = X * (S * Xᵀ) + X * Xᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAA, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
    have e2 : X * S * Xᵀ = X * (S * Xᵀ) := Matrix.mul_assoc _ _ _
    have e3 : X * A * Zᵀ = X * (A * Zᵀ) := Matrix.mul_assoc _ _ _
    have e4 : Z * Aᵀ * Xᵀ = Z * (Aᵀ * Xᵀ) := Matrix.mul_assoc _ _ _
    rw [e, e2, e3, e4]
    have e5 : (1 / 2 : ℝ) • (X * (S * Xᵀ)) + (1 / 2 : ℝ) • (X * (S * Xᵀ)) = X * (S * Xᵀ) := by
      rw [← add_smul]; norm_num
    calc _ = Z * Zᵀ + X * (A * Zᵀ) + Z * (Aᵀ * Xᵀ) + X * (S * Xᵀ) := by abel
      _ = Z * Zᵀ + X * (A * Zᵀ) + Z * (Aᵀ * Xᵀ)
          + ((1 / 2 : ℝ) • (X * (S * Xᵀ)) + (1 / 2 : ℝ) • (X * (S * Xᵀ))) := by rw [e5]
      _ = _ := by abel
  have hDXh : D * Xh = U + X * S := by
    rw [hDV, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc Z, hZXh, Matrix.mul_zero, add_zero, Matrix.mul_assoc V, hXXh,
      Matrix.mul_one, Matrix.mul_assoc X]
    have e : Vᵀ * Xh = (1 / 2 : ℝ) • S := by
      have := congrArg transpose hXhV
      simpa [hSs] using this
    rw [e, hV, Matrix.mul_smul]
    have e5 : (1 / 2 : ℝ) • (X * S) + (1 / 2 : ℝ) • (X * S) = X * S := by
      rw [← add_smul]; norm_num
    calc _ = U + ((1 / 2 : ℝ) • (X * S) + (1 / 2 : ℝ) • (X * S)) := by abel
      _ = _ := by rw [e5]
  -- the norms
  have hUS : ipr U (X * S) = 0 := by
    rw [ipr_comm, ipr_eq_trace, transpose_mul, Matrix.mul_assoc, hXU, Matrix.mul_zero, trace_zero]
  have hfV : fr V = fr U + 1 / 4 * fr (X * S) := by
    rw [hV, fr_add, ipr_smul, hUS, fr_smul]
    ring
  have hfD : fr (D * Xh) = fr U + fr (X * S) := by
    rw [hDXh, fr_add, hUS]
    ring
  have hXS0 := fr_nonneg (X * S)
  have hU0 := fr_nonneg U
  have hZ0 := fr_nonneg Z
  have hS0 := fr_nonneg S
  have hV0 : 0 ≤ fr V := fr_nonneg V
  have hh0 : 0 ≤ h := (fr_nonneg Xh).trans hh
  have hVP : fr V ≤ P0 := by
    have h1 : fr (D * Xh) ≤ fr D * h := (fr_mul_le D Xh).trans (mul_le_mul_of_nonneg_left hh (fr_nonneg D))
    rw [← hD] at hP
    linarith
  have hUV : fr U ≤ fr V := by linarith
  have hSV : fr S ≤ 4 * h * fr V := by
    have h1 : fr (Xhᵀ * V) ≤ h * fr V :=
      (fr_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by rw [fr_transpose]; exact hh) hV0)
    rw [hXhV, fr_smul] at h1
    linarith
  have hTS : fr T = fr S := by rw [hT, hS]; exact fr_gram_comm A
  have hTτ : fr T ≤ τ ^ 2 := by
    rw [hTS]
    refine hSV.trans (le_trans ?_ hτ)
    exact mul_le_mul_of_nonneg_left hVP (by positivity)
  -- `Z` is bounded by `U`
  have hZT : fr (Z * T) ≤ fr Z * τ ^ 2 := (fr_mul_le Z T).trans (mul_le_mul_of_nonneg_left hTτ hZ0)
  have hUZ : fr U = fr Z + ipr Z (Z * T) := by
    rw [fr_eq_ipr U, ipr_eq_trace, hU, transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, hAA', Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, trace_add, ← ipr_eq_trace,
      ← ipr_eq_trace, ← fr_eq_ipr]
    ring
  have hZU : fr Z ≤ 2 * fr U := by
    have h1 : |ipr Z (Z * T)| ≤ fr Z * τ := abs_ipr_le _ _ (by positivity) (by
      calc fr Z * fr (Z * T) ≤ fr Z * (fr Z * τ ^ 2) := mul_le_mul_of_nonneg_left hZT hZ0
        _ = _ := by ring)
    have h2 := (abs_le.1 h1).1
    nlinarith
  have hZV : fr Z ≤ 2 * fr V := by linarith
  -- the linear terms
  have hOm1 : ipr Om (V * Vᵀ) = ipr Om (U * Uᵀ) := by
    have e : Om * V = Om * U := by
      rw [hV, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hOX, Matrix.zero_mul, smul_zero, add_zero]
    have e' : ∀ W : Matrix m n ℝ, ipr Om (W * Wᵀ) = trace (Wᵀ * (Om * W)) := fun W => by
      rw [ipr_eq_trace, hOs, ← Matrix.mul_assoc, trace_mul_comm]
    have e2 : Vᵀ * (Om * U) = Uᵀ * (Om * U) := by
      have e3 : Xᵀ * Om = 0 := by
        have := congrArg transpose hOX
        simpa [hOs] using this
      rw [hV, transpose_add, transpose_smul, transpose_mul, hSs, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc S,
        ← Matrix.mul_assoc Xᵀ, e3, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero]
    rw [e', e', e, e2]
  have hOm2 : ipr Om (U * Uᵀ) = ipr Om (Z * Zᵀ) + ipr Om (Z * T * Zᵀ) := by
    have e : U * Uᵀ = Z * Zᵀ + Z * T * Zᵀ := by
      rw [hU, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hAA', Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc Z T]
      abel
    rw [e, ipr_add]
  have hOm3 : ipr Om D = ipr Om (Z * Zᵀ) := by
    have e1 : ipr Om (X * Vᵀ) = 0 := by
      rw [ipr_eq_trace, hOs, ← Matrix.mul_assoc, hOX, Matrix.zero_mul, trace_zero]
    have e2 : ipr Om (V * Xᵀ) = 0 := by
      have e3 : Xᵀ * Om = 0 := by
        have := congrArg transpose hOX
        simpa [hOs] using this
      rw [ipr_eq_trace, hOs, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, e3, Matrix.zero_mul, trace_zero]
    rw [hDV, ipr_add, ipr_add, e1, e2]
    ring
  have hOm4 : |ipr Om (Z * T * Zᵀ)| ≤ w * τ * fr Z := by
    refine abs_ipr_le _ _ (by positivity) ?_
    have h1 : fr (Z * T * Zᵀ) ≤ fr Z * τ ^ 2 * fr Z :=
      (fr_mul_le _ _).trans (by rw [fr_transpose]; exact mul_le_mul_of_nonneg_right hZT hZ0)
    calc fr Om * fr (Z * T * Zᵀ) ≤ w ^ 2 * (fr Z * τ ^ 2 * fr Z) :=
          mul_le_mul hw h1 (fr_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  -- the quadratic terms
  have hquad : ∑ i, ∑ j, (1 - ν) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 - β / ν * fr Z ^ 2
      ≤ ∑ i, ∑ j, b i j * D i j ^ 2 := by
    have h1 : ∀ i j, (1 - ν) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 - β / ν * (Z * Zᵀ) i j ^ 2 ≤ b i j * D i j ^ 2 := by
      intro i j
      have e : D i j = (X * Vᵀ + V * Xᵀ) i j + (Z * Zᵀ) i j := by rw [hDV, ← Matrix.add_apply]
      rw [e]
      generalize (X * Vᵀ + V * Xᵀ) i j = a
      generalize (Z * Zᵀ) i j = c
      have hb := hb0 i j
      have hb' := hbβ i j
      have k1 : (1 - ν) * a ^ 2 - 1 / ν * c ^ 2 ≤ (a + c) ^ 2 := by
        have : (a + c) ^ 2 - ((1 - ν) * a ^ 2 - 1 / ν * c ^ 2) = (ν * a + c) ^ 2 / ν + c ^ 2 := by
          field_simp
          ring
        have h2 : 0 ≤ (ν * a + c) ^ 2 / ν + c ^ 2 := by positivity
        linarith
      have k2 : b i j / ν * c ^ 2 ≤ β / ν * c ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb' hν0.le) (sq_nonneg _)
      calc _ ≤ (1 - ν) * b i j * a ^ 2 - b i j / ν * c ^ 2 := by linarith
        _ = b i j * ((1 - ν) * a ^ 2 - 1 / ν * c ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left k1 hb
    have h2 : β / ν * fr (Z * Zᵀ) ≤ β / ν * fr Z ^ 2 := by
      by_cases hm : Nonempty m
      · obtain ⟨i⟩ := hm
        have hβ : 0 ≤ β := (hb0 i i).trans (hbβ i i)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (fr_mul_le _ _).trans ?_
        rw [fr_transpose, sq]
      · have : IsEmpty m := not_nonempty_iff.1 hm
        simp [fr]
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => h1 i j
    have h4 : ∑ i, ∑ j, ((1 - ν) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 - β / ν * (Z * Zᵀ) i j ^ 2)
        = ∑ i, ∑ j, (1 - ν) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 - β / ν * fr (Z * Zᵀ) := by
      simp only [sum_sub_distrib, fr, mul_sum]
    rw [h4] at h3
    linarith
  -- together
  have hgauge : fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) = 0 := by
    rw [hXhV, transpose_smul, hSs, sub_self]
    simp [fr]
  have hQV := hQ V
  rw [hgauge, mul_zero, add_zero, hOm1, hOm2] at hQV
  have hOm5 := (abs_le.1 hOm4).2
  have hwt : w * τ * fr Z ≤ w * τ * (2 * fr V) := mul_le_mul_of_nonneg_left hZV (by positivity)
  have hβZ : β / ν * fr Z ^ 2 ≤ 4 * β / ν * P0 * fr V := by
    by_cases hm : Nonempty m
    · obtain ⟨i⟩ := hm
      have hβ : 0 ≤ β / ν := div_nonneg ((hb0 i i).trans (hbβ i i)) hν0.le
      have : fr Z ^ 2 ≤ 4 * (P0 * fr V) := by
        have k1 : fr Z ≤ 2 * P0 := by linarith
        have k2 := mul_le_mul k1 hZV hZ0 (by linarith : (0 : ℝ) ≤ 2 * P0)
        calc fr Z ^ 2 = fr Z * fr Z := sq _
          _ ≤ 2 * P0 * (2 * fr V) := k2
          _ = _ := by ring
      calc β / ν * fr Z ^ 2 ≤ β / ν * (4 * (P0 * fr V)) := mul_le_mul_of_nonneg_left this hβ
        _ = _ := by ring
    · have : IsEmpty m := not_nonempty_iff.1 hm
      simp [fr]
  have hmain : (lam - (w * τ + 4 * β / ν * P0)) * fr V ≤ 1 / 2 * ipr Om D + ∑ i, ∑ j, b i j * D i j ^ 2 := by
    rw [hOm3]
    linarith
  rw [← hD]
  refine ⟨(mul_nonneg (by linarith) hV0).trans hmain, fun hle => ⟨A, ?_⟩⟩
  have hV1 : fr V ≤ 0 := by
    by_contra hc
    have : 0 < (lam - (w * τ + 4 * β / ν * P0)) * fr V := mul_pos (by linarith) (not_le.1 hc)
    linarith
  have hS1 : S = 0 := eq_zero_of_fr S (by nlinarith)
  have hZ1 : Z = 0 := eq_zero_of_fr Z (by linarith)
  refine ⟨by rw [hAA, hS1, zero_add], by rw [hY, hZ1, zero_add]⟩

end HE.Local
