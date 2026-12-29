module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A point is determined by its inner products with four others: the real inequality

Four vectors `x_0, …, x_3` of `ℝ⁴` have inner products close to the entries of an integer matrix `G`, with bounds `E` for the
errors, and `A G = D` with an integer matrix `A`. If the errors are small compared with `D`, then the vectors are a basis, and
the inner product of two further vectors `y`, `y'` is determined up to a small error by their inner products with the `x_i`.
All inner products are multiplied by the scale `S`.
-/

@[expose] public section

namespace HE.Frame

open Finset

/-- The inner product of two vectors with four coordinates. -/
def ip (a b : Fin 4 → ℝ) : ℝ := ∑ k, a k * b k

theorem ip_comm (a b : Fin 4 → ℝ) : ip a b = ip b a := sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_sum_right (a : Fin 4 → ℝ) (μ : Fin 4 → ℝ) (x : Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ)
    (h : ∀ k, y k = ∑ i, μ i * x i k) : ip a y = ∑ i, ip a (x i) * μ i := by
  simp only [ip, h, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- The data of a frame: `A G = D`, the errors `E` are small, `Dm` is positive. -/
structure Good (S : ℝ) (x : Fin 4 → Fin 4 → ℝ) (G A E : Fin 4 → Fin 4 → ℝ) (D Dm : ℝ) : Prop where
  inv : ∀ j k, ∑ i, A j i * G i k = if j = k then D else 0
  symm : ∀ i j, A i j = A j i
  err : ∀ i k, |S * ip (x i) (x k) - G i k| ≤ E i k
  pos : 0 < Dm
  small : ∀ k, ∑ j, ∑ i, |A j i| * E i k ≤ D - Dm

variable {S D Dm : ℝ} {x : Fin 4 → Fin 4 → ℝ} {G A E : Fin 4 → Fin 4 → ℝ}

/-- `D μ = A (G μ)`, where `G` is replaced by the exact Gram matrix. -/
theorem Good.key (h : Good S x G A E D Dm) (μ : Fin 4 → ℝ) (j : Fin 4) :
    D * μ j = ∑ i, A j i * (∑ k, S * ip (x i) (x k) * μ k) + ∑ k, (∑ i, A j i * (G i k - S * ip (x i) (x k))) * μ k := by
  have e : D * μ j = ∑ k, (∑ i, A j i * G i k) * μ k := by
    simp only [h.inv, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [e]
  simp only [mul_sum, sum_mul]
  rw [sum_comm (f := fun i k => A j i * (S * ip (x i) (x k) * μ k)), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem Good.bound (h : Good S x G A E D Dm) (μ : Fin 4 → ℝ) :
    ∑ j, |∑ k, (∑ i, A j i * (G i k - S * ip (x i) (x k))) * μ k| ≤ (D - Dm) * ∑ k, |μ k| := by
  calc _ ≤ ∑ j, ∑ k, (∑ i, |A j i| * E i k) * |μ k| := by
        refine sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) (abs_nonneg _)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_sub_comm]
        exact h.err i k
    _ = ∑ k, (∑ j, ∑ i, |A j i| * E i k) * |μ k| := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => (sum_mul _ _ _).symm
    _ ≤ ∑ k, (D - Dm) * |μ k| :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h.small k) (abs_nonneg _)
    _ = _ := (mul_sum _ _ _).symm

/-- The frame is a basis: every vector is a combination of its vectors, with bounded coefficients. -/
theorem Good.exists_coeff (h : Good S x G A E D Dm) (hD : 0 ≤ D) (y : Fin 4 → ℝ) :
    ∃ μ : Fin 4 → ℝ, (∀ k, y k = ∑ i, μ i * x i k) ∧ ∀ u e : Fin 4 → ℝ, (∀ i, |S * ip (x i) y - u i| ≤ e i) →
      Dm * ∑ i, |μ i| ≤ ∑ j, |∑ i, A j i * u i| + ∑ j, ∑ i, |A j i| * e i := by
  -- the vectors are linearly independent
  have hdet : (Matrix.of x).det ≠ 0 := by
    intro h0
    obtain ⟨ν, hν, hν0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hz : ∀ i, ∑ k, S * ip (x i) (x k) * ν k = 0 := by
      intro i
      have e : (0 : ℝ) = ∑ k, ip (x i) (x k) * ν k := by
        have := ip_sum_right (x i) ν x 0 (fun k => by
          have := congrFun hν0 k
          simpa [Matrix.vecMul, dotProduct] using this.symm)
        rw [← this]
        simp [ip]
      have : ∑ k, S * ip (x i) (x k) * ν k = S * ∑ k, ip (x i) (x k) * ν k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [this, ← e, mul_zero]
    have h1 : ∑ j, |D * ν j| ≤ (D - Dm) * ∑ k, |ν k| := by
      refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (h.bound ν)
      rw [h.key ν j]
      simp only [hz, mul_zero, sum_const_zero, zero_add]
    have h2 : ∑ j, |D * ν j| = D * ∑ k, |ν k| := by
      simp only [abs_mul, abs_of_nonneg hD, mul_sum]
    have h3 : 0 < ∑ k, |ν k| := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hν
      exact sum_pos' (fun _ _ => abs_nonneg _) ⟨k, mem_univ k, abs_pos.2 hk⟩
    have := h.pos
    nlinarith
  -- the coefficients
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin 4 → ℝ, Matrix.vecMul μ (Matrix.of x) = y := by
    refine ⟨Matrix.vecMul y (Matrix.of x)⁻¹, ?_⟩
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.vecMul_one]
  have hy : ∀ k, y k = ∑ i, μ i * x i k := fun k => by
    rw [← hμ]
    simp [Matrix.vecMul, dotProduct]
  refine ⟨μ, hy, fun u e hu => ?_⟩
  have hs : ∀ i, ∑ k, S * ip (x i) (x k) * μ k = S * ip (x i) y := fun i => by
    rw [ip_sum_right (x i) μ x y hy, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have h1 : ∀ j, |D * μ j| ≤ |∑ i, A j i * u i| + ∑ i, |A j i| * e i
      + |∑ k, (∑ i, A j i * (G i k - S * ip (x i) (x k))) * μ k| := by
    intro j
    rw [h.key μ j]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    have e1 : ∑ i, A j i * (∑ k, S * ip (x i) (x k) * μ k) = ∑ i, A j i * u i + ∑ i, A j i * (S * ip (x i) y - u i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [hs i]; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
  have h2 := sum_le_sum fun j (_ : j ∈ univ) => h1 j
  rw [sum_add_distrib, sum_add_distrib] at h2
  have h3 : ∑ j, |D * μ j| = D * ∑ k, |μ k| := by
    simp only [abs_mul, abs_of_nonneg hD, mul_sum]
  have h4 := h.bound μ
  rw [h3] at h2
  linarith

/-- **The inner product of two further points.** Here `l = A u`. -/
theorem Good.product (h : Good S x G A E D Dm) (hD : 0 ≤ D) (y y' : Fin 4 → ℝ) (u e u' e' l : Fin 4 → ℝ) (W N' : ℝ)
    (hu : ∀ i, |S * ip (x i) y - u i| ≤ e i) (hu' : ∀ i, |S * ip (x i) y' - u' i| ≤ e' i)
    (hl : ∀ j, l j = ∑ i, A j i * u i) (hW : ∀ j, ∑ i, |l i| * E i j + D * e j ≤ W)
    (hN : ∑ j, |∑ i, A j i * u' i| + ∑ j, ∑ i, |A j i| * e' i ≤ N') :
    |D * (S * ip y y') - ∑ i, l i * u' i| * Dm ≤ W * N' + Dm * ∑ i, |l i| * e' i := by
  obtain ⟨μ, hy, hμ⟩ := h.exists_coeff hD y'
  have hμ' := (hμ u' e' hu').trans hN
  have hW0 : 0 ≤ W := by
    refine le_trans ?_ (hW 0)
    have h1 : ∀ i, 0 ≤ E i 0 := fun i => (abs_nonneg _).trans (h.err i 0)
    have h2 : 0 ≤ e 0 := (abs_nonneg _).trans (hu 0)
    exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (h1 i)) (mul_nonneg hD h2)
  have hlG : ∀ k, ∑ i, l i * G i k = D * u k := by
    intro k
    simp only [hl, sum_mul]
    rw [sum_comm]
    have : ∀ j, ∑ i, A i j * u j * G i k = u j * if j = k then D else 0 := by
      intro j
      rw [← h.inv j k, mul_sum]
      exact sum_congr rfl fun i _ => by rw [h.symm i j]; ring
    simp only [this, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    ring
  have hyy : S * ip y y' = ∑ k, S * ip (x k) y * μ k := by
    rw [ip_sum_right y μ x y' hy, mul_sum]
    exact sum_congr rfl fun k _ => by rw [ip_comm y]; ring
  have hxy : ∀ i, S * ip (x i) y' = ∑ k, S * ip (x i) (x k) * μ k := fun i => by
    rw [ip_sum_right (x i) μ x y' hy, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  -- the exact identity
  have hid : D * (S * ip y y') - ∑ i, l i * u' i
      = ∑ k, (D * (S * ip (x k) y - u k) - ∑ i, l i * (S * ip (x i) (x k) - G i k)) * μ k
        + ∑ i, l i * (S * ip (x i) y' - u' i) := by
    have e1 : ∑ i, l i * (S * ip (x i) y' - u' i) = ∑ i, l i * (S * ip (x i) y') - ∑ i, l i * u' i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, l i * (S * ip (x i) y') = ∑ k, (∑ i, l i * (S * ip (x i) (x k))) * μ k := by
      simp only [hxy, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    have e3 : ∑ k, (D * (S * ip (x k) y - u k) - ∑ i, l i * (S * ip (x i) (x k) - G i k)) * μ k
        = D * (S * ip y y') - ∑ k, (∑ i, l i * (S * ip (x i) (x k))) * μ k := by
      rw [hyy, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have : ∑ i, l i * (S * ip (x i) (x k) - G i k) = ∑ i, l i * (S * ip (x i) (x k)) - D * u k := by
        rw [← hlG k, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this]
      ring
    rw [e1, e2, e3]
    ring
  have hb : |D * (S * ip y y') - ∑ i, l i * u' i| ≤ W * ∑ i, |μ i| + ∑ i, |l i| * e' i := by
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hW k)) (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [add_comm]
      refine add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h.err i k) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg hD]
        exact mul_le_mul_of_nonneg_left (hu k) hD
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hu' i) (abs_nonneg _)
  have hDm := h.pos
  calc _ ≤ (W * ∑ i, |μ i| + ∑ i, |l i| * e' i) * Dm := mul_le_mul_of_nonneg_right hb hDm.le
    _ = W * (Dm * ∑ i, |μ i|) + Dm * ∑ i, |l i| * e' i := by ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hμ' hW0
        linarith

end HE.Frame
