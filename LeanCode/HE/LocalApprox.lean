module

public import HE.LocalAlgebra
public import HE.Statement
public import Mathlib.Algebra.BigOperators.Field

/-!
# The local theorem: rational approximations, and the energy

`form_approx`: an inequality for the quadratic form with integer matrices gives one for real matrices close to them.
`energy_ge`: the energy of points close to a configuration, up to the second order.
-/

@[expose] public section

namespace HE.Local

open Finset Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem fr_add_transpose_le (A : Matrix n n ℝ) : fr (A + Aᵀ) ≤ 4 * fr A := by
  have h : ∀ i j, (A + Aᵀ) i j ^ 2 ≤ 2 * A i j ^ 2 + 2 * A j i ^ 2 := fun i j => by
    rw [Matrix.add_apply, transpose_apply]
    nlinarith [sq_nonneg (A i j - A j i)]
  have e : 4 * fr A = 2 * fr A + 2 * fr Aᵀ := by rw [fr_transpose]; ring
  rw [e]
  unfold fr
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => h i j

theorem fr_sub_transpose_le (A : Matrix n n ℝ) : fr (A - Aᵀ) ≤ 4 * fr A := by
  have h : ∀ i j, (A - Aᵀ) i j ^ 2 ≤ 2 * A i j ^ 2 + 2 * A j i ^ 2 := fun i j => by
    rw [Matrix.sub_apply, transpose_apply]
    nlinarith [sq_nonneg (A i j + A j i)]
  have e : 4 * fr A = 2 * fr A + 2 * fr Aᵀ := by rw [fr_transpose]; ring
  rw [e]
  unfold fr
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => h i j

/-- `(a - e)² ≤ a² / (1 - s) + e² / s` -/
theorem sq_sub_le {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (a e : ℝ) : (a - e) ^ 2 ≤ a ^ 2 / (1 - s) + e ^ 2 / s := by
  have h2 : 0 < 1 - s := by linarith
  rw [div_add_div _ _ h2.ne' h0.ne', le_div_iff₀ (mul_pos h2 h0)]
  nlinarith [sq_nonneg (s * a - e + s * e - 2 * s * a + 0), sq_nonneg (s * a + (1 - s) * e)]

variable [DecidableEq m]

/-- **From integers to real numbers.** -/
theorem form_approx (X Xh A Ah : Matrix m n ℝ) (Om O B : Matrix m m ℝ) {lam κ Bm e1 e2 e3 s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hB0 : ∀ i j, 0 ≤ B i j) (hBm : ∀ i j, B i j ≤ Bm) (hκ : 0 ≤ κ) (h1 : fr (X - A) ≤ e1) (h2 : fr (Xh - Ah) ≤ e2)
    (he3 : 0 ≤ e3) (h3 : fr (Om - O) ≤ e3 ^ 2)
    (h : ∀ V : Matrix m n ℝ, lam * fr V ≤ ∑ i, ∑ j, O i j * (V * Vᵀ) i j + ∑ i, ∑ j, B i j * (A * Vᵀ + V * Aᵀ) i j ^ 2
      + κ * fr (Ahᵀ * V - (Ahᵀ * V)ᵀ)) (V : Matrix m n ℝ) :
    (lam - e3 - 4 * (Bm * e1 + κ * e2) / s) * fr V ≤ ipr Om (V * Vᵀ)
      + (∑ i, ∑ j, B i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 + κ * fr (Xhᵀ * V - (Xhᵀ * V)ᵀ)) / (1 - s) := by
  have hV := fr_nonneg V
  have hs2 : 0 < 1 - s := by linarith
  -- the matrix `Ω`
  have a1 : ∑ i, ∑ j, O i j * (V * Vᵀ) i j ≤ ipr Om (V * Vᵀ) + e3 * fr V := by
    have h4 : ipr (Om - O) (V * Vᵀ) = ipr Om (V * Vᵀ) - ∑ i, ∑ j, O i j * (V * Vᵀ) i j := by
      unfold ipr
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [Matrix.sub_apply]; ring
    have h5 := abs_ipr_le (Om - O) (V * Vᵀ) (r := e3 * fr V) (mul_nonneg he3 hV) (by
      have h6 := fr_mul_le V Vᵀ
      rw [fr_transpose] at h6
      calc fr (Om - O) * fr (V * Vᵀ) ≤ e3 ^ 2 * (fr V * fr V) := mul_le_mul h3 h6 (fr_nonneg _) (sq_nonneg _)
        _ = (e3 * fr V) ^ 2 := by ring)
    have h6 := neg_abs_le (ipr (Om - O) (V * Vᵀ))
    linarith
  -- the squares
  have a2 : ∑ i, ∑ j, B i j * (A * Vᵀ + V * Aᵀ) i j ^ 2
      ≤ (∑ i, ∑ j, B i j * (X * Vᵀ + V * Xᵀ) i j ^ 2) / (1 - s) + 4 * (Bm * e1) / s * fr V := by
    have h4 : A * Vᵀ + V * Aᵀ = (X * Vᵀ + V * Xᵀ) - ((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) := by
      rw [transpose_mul, transpose_transpose, transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have h5 : fr ((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) ≤ 4 * (e1 * fr V) := by
      refine (fr_add_transpose_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (fr_mul_le _ _).trans ?_
      rw [fr_transpose]
      exact mul_le_mul_of_nonneg_right h1 hV
    have hBm0 : 0 ≤ Bm ∨ IsEmpty m := by
      by_cases hm : IsEmpty m
      · exact Or.inr hm
      · rw [not_isEmpty_iff] at hm
        exact Or.inl ((hB0 hm.some hm.some).trans (hBm _ _))
    rcases hBm0 with hBm0 | hm
    · have h6 : ∑ i, ∑ j, B i j * (A * Vᵀ + V * Aᵀ) i j ^ 2 ≤ ∑ i, ∑ j, (B i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 / (1 - s)
          + Bm / s * ((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) i j ^ 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [h4, Matrix.sub_apply]
        refine (mul_le_mul_of_nonneg_left (sq_sub_le hs0 hs1 _ _) (hB0 i j)).trans ?_
        rw [mul_add, mul_div_assoc]
        have h7 := mul_le_mul_of_nonneg_right (hBm i j)
          (div_nonneg (sq_nonneg (((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) i j)) hs0.le)
        have h8 : Bm / s * ((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) i j ^ 2 = Bm * (((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) i j ^ 2 / s) := by
          ring
        rw [h8]
        linarith
      have h9 : ∑ i, ∑ j, (B i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 / (1 - s)
          + Bm / s * ((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) i j ^ 2)
          = (∑ i, ∑ j, B i j * (X * Vᵀ + V * Xᵀ) i j ^ 2) / (1 - s) + Bm / s * fr ((X - A) * Vᵀ + ((X - A) * Vᵀ)ᵀ) := by
        unfold fr
        simp only [sum_add_distrib, sum_div, mul_sum]
      rw [h9] at h6
      have h10 := mul_le_mul_of_nonneg_left h5 (div_nonneg hBm0 hs0.le)
      have h11 : Bm / s * (4 * (e1 * fr V)) = 4 * (Bm * e1) / s * fr V := by ring
      linarith
    · have : fr V = 0 := by unfold fr; simp
      rw [this]
      simp
  -- the antisymmetric part
  have a3 : κ * fr (Ahᵀ * V - (Ahᵀ * V)ᵀ) ≤ κ * fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) / (1 - s) + 4 * (κ * e2) / s * fr V := by
    have h4 : Ahᵀ * V - (Ahᵀ * V)ᵀ = (Xhᵀ * V - (Xhᵀ * V)ᵀ) - ((Xh - Ah)ᵀ * V - ((Xh - Ah)ᵀ * V)ᵀ) := by
      rw [transpose_sub, Matrix.sub_mul, transpose_sub]
      abel
    have h5 : fr ((Xh - Ah)ᵀ * V - ((Xh - Ah)ᵀ * V)ᵀ) ≤ 4 * (e2 * fr V) := by
      refine (fr_sub_transpose_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (fr_mul_le _ _).trans ?_
      rw [fr_transpose]
      exact mul_le_mul_of_nonneg_right h2 hV
    have h6 : fr (Ahᵀ * V - (Ahᵀ * V)ᵀ) ≤ fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) / (1 - s)
        + fr ((Xh - Ah)ᵀ * V - ((Xh - Ah)ᵀ * V)ᵀ) / s := by
      rw [h4]
      unfold fr
      rw [sum_div, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [sum_div, sum_div, ← sum_add_distrib]
      exact sum_le_sum fun j _ => sq_sub_le hs0 hs1 _ _
    have h7 := mul_le_mul_of_nonneg_left h6 hκ
    have h8 := mul_le_mul_of_nonneg_left h5 (div_nonneg hκ hs0.le)
    have h9 : κ / s * (4 * (e2 * fr V)) = 4 * (κ * e2) / s * fr V := by ring
    have h10 : κ * (fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) / (1 - s) + fr ((Xh - Ah)ᵀ * V - ((Xh - Ah)ᵀ * V)ᵀ) / s)
        = κ * fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) / (1 - s) + κ / s * fr ((Xh - Ah)ᵀ * V - ((Xh - Ah)ᵀ * V)ᵀ) := by ring
    linarith
  have h0 := h V
  have e : (lam - e3 - 4 * (Bm * e1 + κ * e2) / s) * fr V
      = lam * fr V - e3 * fr V - 4 * (Bm * e1) / s * fr V - 4 * (κ * e2) / s * fr V := by ring
  rw [e, add_div]
  linarith

/-! ## The energy -/

/-- `1 / |x - y|²` as a function of the inner product. -/
theorem dist_eq {x y : Fin 4 → ℝ} (hx : ∑ k, x k ^ 2 = 1) (hy : ∑ k, y k ^ 2 = 1) :
    ∑ k, (x k - y k) ^ 2 = 2 * (1 - ∑ k, x k * y k) := by
  have : ∑ k, (x k - y k) ^ 2 = ∑ k, x k ^ 2 + ∑ k, y k ^ 2 - 2 * ∑ k, x k * y k := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [this, hx, hy]
  ring

/-- The energy of one pair, up to the second order. -/
theorem pair_ge {t t0 β r : ℝ} (h0 : t0 < 1) (h : t < 1) (hr : t0 - t ≤ r) (hβ0 : 0 ≤ β)
    (hβ : β * (2 * (1 - t0) ^ 2 * (1 - t0 + r)) ≤ 1) :
    1 / (2 * (1 - t0) ^ 2) * (t - t0) + β * (t - t0) ^ 2 ≤ 1 / (2 * (1 - t)) - 1 / (2 * (1 - t0)) := by
  have ha : 0 < 1 - t0 := by linarith
  have hb : 0 < 1 - t := by linarith
  have e : 1 / (2 * (1 - t)) - 1 / (2 * (1 - t0)) - 1 / (2 * (1 - t0) ^ 2) * (t - t0)
      = (t - t0) ^ 2 / (2 * (1 - t0) ^ 2 * (1 - t)) := by
    field_simp
    ring
  have h1 : β ≤ 1 / (2 * (1 - t0) ^ 2 * (1 - t)) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hβ0) hβ
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (t - t0))
  have h3 : 1 / (2 * (1 - t0) ^ 2 * (1 - t)) * (t - t0) ^ 2 = (t - t0) ^ 2 / (2 * (1 - t0) ^ 2 * (1 - t)) := by ring
  linarith

/-- The sum over all pairs of a symmetric function. -/
theorem sum_pairs {N : ℕ} (g : Fin N → Fin N → ℝ) (hs : ∀ i j, g i j = g j i) (h0 : ∀ i, g i i = 0) :
    ∑ i, ∑ j, g i j = 2 * ∑ i, ∑ j with i < j, g i j := by
  have h1 : ∀ i j, g i j = (if i < j then g i j else 0) + if j < i then g j i else 0 := fun i j => by
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg h.asymm, add_zero]
    · subst h
      rw [if_neg (lt_irrefl _), h0, add_zero]
    · rw [if_neg h.asymm, if_pos h, zero_add, hs]
  have h2 : ∑ i, ∑ j, g i j = ∑ i, ∑ j, (if i < j then g i j else 0) + ∑ i, ∑ j, if j < i then g j i else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => h1 i j
  rw [h2, sum_comm (f := fun i j => if j < i then g j i else 0)]
  simp only [sum_filter]
  ring

theorem energy_eq {N : ℕ} (x : Fin N → Fin 4 → ℝ) (hx : OnSphere x) :
    energy x = ∑ i, ∑ j with i < j, 1 / (2 * (1 - ∑ k, x i k * x j k)) := by
  unfold energy
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dist_eq (hx i) (hx j)]

/-- **The local theorem**: if the inner products of the points `Y` are close to those of `X`, then `Y` has at least the energy
of `X`, and if the energies are equal, then `Y` arises from `X` by an orthogonal map. -/
theorem local_min {N : ℕ} (X Y Xh : Matrix (Fin N) (Fin 4) ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (Om b r : Matrix (Fin N) (Fin N) ℝ)
    (hXs : OnSphere X) (hYs : OnSphere Y) (hX1 : ∀ i j, i ≠ j → ∑ k, X i k * X j k < 1)
    (hY1 : ∀ i j, i ≠ j → ∑ k, Y i k * Y j k < 1) (hX : Xhᵀ * X = 1) (hG : X = Xh * G)
    (hO : ∀ i j, i ≠ j → Om i j = 1 / (2 * (1 - ∑ k, X i k * X j k) ^ 2)) (hOX : Om * X = 0)
    (hbs : ∀ i j, b i j = b j i)
    (hr : ∀ i j, i ≠ j → ∑ k, X i k * X j k - ∑ k, Y i k * Y j k ≤ r i j)
    (hβ : ∀ i j, i ≠ j → 2 * b i j * (2 * (1 - ∑ k, X i k * X j k) ^ 2 * (1 - ∑ k, X i k * X j k + r i j)) ≤ 1)
    {lam ν κ h P0 τ w β : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hb0 : ∀ i j, 0 ≤ b i j) (hbβ : ∀ i j, b i j ≤ β) (hh : fr Xh ≤ h) (hP : fr (Y * Yᵀ - X * Xᵀ) * h ≤ P0)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) (hτ : 4 * h * P0 ≤ τ ^ 2) (hw0 : 0 ≤ w) (hw : fr Om ≤ w ^ 2)
    (hlam : w * τ + 4 * β / ν * P0 < lam)
    (hQ : ∀ V : Matrix (Fin N) (Fin 4) ℝ, lam * fr V ≤ 1 / 2 * ipr Om (V * Vᵀ)
      + ∑ i, ∑ j, (1 - ν) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 + κ * fr (Xhᵀ * V - (Xhᵀ * V)ᵀ)) :
    energy X ≤ energy Y ∧ (energy Y ≤ energy X → ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A * Aᵀ = 1 ∧ Y = X * A) := by
  have gX : ∀ i j, (X * Xᵀ) i j = ∑ k, X i k * X j k := fun i j => by simp only [mul_apply, transpose_apply]
  have gY : ∀ i j, (Y * Yᵀ) i j = ∑ k, Y i k * Y j k := fun i j => by simp only [mul_apply, transpose_apply]
  have sX : ∀ i j, (X * Xᵀ) i j = (X * Xᵀ) j i := fun i j => by
    rw [gX, gX]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have sY : ∀ i j, (Y * Yᵀ) i j = (Y * Yᵀ) j i := fun i j => by
    rw [gY, gY]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have hOs' : ∀ i j, Om i j = Om j i := fun i j => by
    by_cases e : i = j
    · rw [e]
    · rw [hO i j e, hO j i (Ne.symm e), ← gX, ← gX, sX]
  have hOs : Omᵀ = Om := by
    ext i j
    rw [transpose_apply, hOs']
  have core := local_core X Xh Y G Om b hX hG hOs hOX hν0 hν1 hb0 hbβ hh hP hτ0 hτ1 hτ hw0 hw hlam hQ
  set Δ := Y * Yᵀ - X * Xᵀ with hΔ
  have dΔ : ∀ i j, Δ i j = ∑ k, Y i k * Y j k - ∑ k, X i k * X j k := fun i j => by rw [hΔ, Matrix.sub_apply, gX, gY]
  have hsum : 1 / 2 * ipr Om Δ + ∑ i, ∑ j, b i j * Δ i j ^ 2
      = ∑ i, ∑ j with i < j, (Om i j * Δ i j + 2 * b i j * Δ i j ^ 2) := by
    have h1 := sum_pairs (fun i j => Om i j * Δ i j + 2 * b i j * Δ i j ^ 2) (fun i j => by
      have : Δ i j = Δ j i := by rw [hΔ, Matrix.sub_apply, Matrix.sub_apply, sX, sY]
      simp only [this, hOs' i j, hbs i j]) (fun i => by
      have : Δ i i = 0 := by
        rw [dΔ]
        have e1 : ∑ k, Y i k * Y i k = 1 := by rw [← hYs i]; exact sum_congr rfl fun _ _ => (sq _).symm
        have e2 : ∑ k, X i k * X i k = 1 := by rw [← hXs i]; exact sum_congr rfl fun _ _ => (sq _).symm
        rw [e1, e2, sub_self]
      simp [this])
    have h2 : ∑ i, ∑ j, (Om i j * Δ i j + 2 * b i j * Δ i j ^ 2) = ipr Om Δ + 2 * ∑ i, ∑ j, b i j * Δ i j ^ 2 := by
      unfold ipr
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    linarith
  have hE : 1 / 2 * ipr Om Δ + ∑ i, ∑ j, b i j * Δ i j ^ 2 ≤ energy Y - energy X := by
    rw [hsum, energy_eq _ hXs, energy_eq _ hYs, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (mem_filter.1 hj).2.ne
    rw [dΔ, hO i j hij]
    exact pair_ge (hX1 i j hij) (hY1 i j hij) (hr i j hij) (mul_nonneg (by norm_num) (hb0 i j)) (hβ i j hij)
  exact ⟨by linarith [core.1], fun h => core.2 (by linarith)⟩

end HE.Local
