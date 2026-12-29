module

public import HE.FormKernel
public import HE.LocalAlgebra
public import HE.FrameSound
public import CAP.PSD.GramSound

/-!
# The quadratic form of the local theorem: soundness of the checker

`form_nonneg`: if the packed matrix is positive definite and its entries are those of `hEnt`, then the quadratic form of the
integer data is at least `λ |V|²`.
-/

@[expose] public section

namespace HE.Form

open Finset Matrix HE.Local HE.Frame

/-! ## The matrix of the form -/

section Algebra

variable {N : ℕ} (Om b : Matrix (Fin N) (Fin N) ℝ) (X Xh : Matrix (Fin N) (Fin 4) ℝ) (κ lam : ℝ)

/-- The matrix of the form. -/
def hR (i : Fin N) (c : Fin 4) (j : Fin N) (d : Fin 4) : ℝ :=
  (if c = d then Om i j + 2 * κ * ∑ e, Xh i e * Xh j e else 0) + 2 * (b i j * (X j c * X i d))
    + (if i = j then 2 * ∑ k, b k i * (X k c * X k d) - (if c = d then lam else 0) else 0) - 2 * κ * (Xh i d * Xh j c)

theorem sum_diag (f : Fin N → Fin N → ℝ) (V : Matrix (Fin N) (Fin 4) ℝ) :
    ∑ i, ∑ c, ∑ j, ∑ d, (if c = d then f i j else 0) * V i c * V j d = ∑ i, ∑ j, f i j * ∑ c, V i c * V j c := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  ring

theorem hR_eq (hb : ∀ i j, b i j = b j i) (V : Matrix (Fin N) (Fin 4) ℝ) :
    ∑ i, ∑ c, ∑ j, ∑ d, hR Om b X Xh κ lam i c j d * V i c * V j d
      = ∑ i, ∑ j, Om i j * (V * Vᵀ) i j + ∑ i, ∑ j, b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2
        + κ * fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) - lam * fr V := by
  -- the matrix `Ω`
  have e1 : ∑ i, ∑ j, Om i j * (V * Vᵀ) i j = ∑ i, ∑ c, ∑ j, ∑ d, (if c = d then Om i j else 0) * V i c * V j d := by
    refine Eq.trans ?_ (sum_diag (fun i j => Om i j) V).symm
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [mul_apply, transpose_apply]
  -- the norm of `V`
  have e2 : lam * fr V = ∑ i, ∑ c, ∑ j, ∑ d, (if i = j then (if c = d then lam else 0) else 0) * V i c * V j d := by
    unfold fr
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single i (fun j _ h => sum_eq_zero fun d _ => by rw [if_neg (Ne.symm h)]; ring) (fun h => absurd (mem_univ i) h),
      sum_eq_single c (fun d _ h => by rw [if_pos rfl, if_neg (Ne.symm h)]; ring) (fun h => absurd (mem_univ c) h), if_pos rfl,
      if_pos rfl]
    ring
  -- the antisymmetric part
  have e3 : κ * fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) = ∑ i, ∑ c, ∑ j, ∑ d,
      ((if c = d then 2 * κ * ∑ e, Xh i e * Xh j e else 0) - 2 * κ * (Xh i d * Xh j c)) * V i c * V j d := by
    have h1 : fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) = 2 * fr (Xhᵀ * V) - 2 * ∑ c, ∑ d, (Xhᵀ * V) c d * (Xhᵀ * V) d c := by
      have h2 : ∀ G : Matrix (Fin 4) (Fin 4) ℝ, fr (G - Gᵀ) = 2 * fr G - 2 * ∑ c, ∑ d, G c d * G d c := fun G => by
        have h3 : fr G = ∑ c, ∑ d, G d c ^ 2 := by unfold fr; rw [sum_comm]
        have h4 : 2 * fr G = ∑ c, ∑ d, G c d ^ 2 + ∑ c, ∑ d, G d c ^ 2 := by rw [← h3]; unfold fr; ring
        rw [h4, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        unfold fr
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun d _ => by rw [Matrix.sub_apply, transpose_apply]; ring
      exact h2 _
    have h5 : fr (Xhᵀ * V) = ∑ i, ∑ j, (∑ e, Xh i e * Xh j e) * ∑ c, V i c * V j c := by
      have h6 : fr (Xhᵀ * V) = ∑ e, ∑ c, ∑ i, ∑ j, Xh i e * Xh j e * (V i c * V j c) := by
        unfold fr
        refine sum_congr rfl fun e _ => sum_congr rfl fun c _ => ?_
        rw [mul_apply, sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [transpose_apply]; ring
      rw [h6]
      have h7 : ∀ e, ∑ c, ∑ i, ∑ j, Xh i e * Xh j e * (V i c * V j c)
          = ∑ i, ∑ j, Xh i e * Xh j e * ∑ c, V i c * V j c := fun e => by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      simp only [h7]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm
    have h8 : ∑ c, ∑ d, (Xhᵀ * V) c d * (Xhᵀ * V) d c = ∑ i, ∑ c, ∑ j, ∑ d, Xh i d * Xh j c * V i c * V j d := by
      have h9 : ∀ c d, (Xhᵀ * V) c d * (Xhᵀ * V) d c = ∑ j, ∑ i, Xh i d * Xh j c * V i c * V j d := fun c d => by
        rw [mul_apply, mul_apply, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [transpose_apply]; ring
      simp only [h9]
      calc ∑ c, ∑ d, ∑ j, ∑ i, Xh i d * Xh j c * V i c * V j d
          = ∑ c, ∑ j, ∑ d, ∑ i, Xh i d * Xh j c * V i c * V j d := sum_congr rfl fun c _ => sum_comm
        _ = ∑ c, ∑ j, ∑ i, ∑ d, Xh i d * Xh j c * V i c * V j d := sum_congr rfl fun c _ => sum_congr rfl fun j _ => sum_comm
        _ = ∑ c, ∑ i, ∑ j, ∑ d, Xh i d * Xh j c * V i c * V j d := sum_congr rfl fun c _ => sum_comm
        _ = _ := sum_comm
    have h10 := sum_diag (fun i j => 2 * κ * ∑ e, Xh i e * Xh j e) V
    have h11 : ∑ i, ∑ c, ∑ j, ∑ d, ((if c = d then 2 * κ * ∑ e, Xh i e * Xh j e else 0) - 2 * κ * (Xh i d * Xh j c)) * V i c * V j d
        = ∑ i, ∑ c, ∑ j, ∑ d, (if c = d then 2 * κ * ∑ e, Xh i e * Xh j e else 0) * V i c * V j d
          - 2 * κ * ∑ i, ∑ c, ∑ j, ∑ d, Xh i d * Xh j c * V i c * V j d := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun j _ => sum_congr rfl fun d _ => by ring
    rw [h11, h10, h1, h5, h8]
    have h12 : ∑ i, ∑ j, (fun i j => 2 * κ * ∑ e, Xh i e * Xh j e) i j * ∑ c, V i c * V j c
        = 2 * κ * ∑ i, ∑ j, (∑ e, Xh i e * Xh j e) * ∑ c, V i c * V j c := by
      refine Eq.trans (sum_congr rfl fun i _ => ?_) (mul_sum _ _ _).symm
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (mul_sum _ _ _).symm
      ring
    rw [h12]
    ring
  -- the squares
  have e4 : ∑ i, ∑ j, b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 = ∑ i, ∑ c, ∑ j, ∑ d,
      (2 * (b i j * (X j c * X i d)) + (if i = j then 2 * ∑ k, b k i * (X k c * X k d) else 0)) * V i c * V j d := by
    have p1 : ∀ i j, (X * Vᵀ) i j = ∑ c, X i c * V j c := fun i j => by simp only [mul_apply, transpose_apply]
    have p2 : ∀ i j, (V * Xᵀ) i j = ∑ c, X j c * V i c := fun i j => by
      simp only [mul_apply, transpose_apply]
      exact sum_congr rfl fun c _ => mul_comm _ _
    have h1 : ∑ i, ∑ j, b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2
        = 2 * ∑ i, ∑ j, b i j * ((∑ c, X i c * V j c) * ∑ d, X i d * V j d)
          + 2 * ∑ i, ∑ j, b i j * ((∑ c, X j c * V i c) * ∑ d, X i d * V j d) := by
      have h2 : ∑ i, ∑ j, b i j * ((∑ c, X i c * V j c) * ∑ d, X i d * V j d)
          = ∑ i, ∑ j, b i j * ((∑ c, X j c * V i c) * ∑ d, X j d * V i d) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hb]
      have h3 : 2 * ∑ i, ∑ j, b i j * ((∑ c, X i c * V j c) * ∑ d, X i d * V j d)
          = ∑ i, ∑ j, b i j * ((∑ c, X i c * V j c) * ∑ d, X i d * V j d)
            + ∑ i, ∑ j, b i j * ((∑ c, X j c * V i c) * ∑ d, X j d * V i d) := by rw [← h2]; ring
      rw [h3, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [Matrix.add_apply, p1, p2]; ring
    have h4 : ∑ i, ∑ j, b i j * ((∑ c, X i c * V j c) * ∑ d, X i d * V j d)
        = ∑ i, ∑ c, ∑ j, ∑ d, (if i = j then ∑ k, b k i * (X k c * X k d) else 0) * V i c * V j d := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have h5 : ∀ c, ∑ j', ∑ d, (if j = j' then ∑ k, b k j * (X k c * X k d) else 0) * V j c * V j' d
          = ∑ d, (∑ k, b k j * (X k c * X k d)) * V j c * V j d := fun c => by
        rw [sum_eq_single j (fun j' _ h => sum_eq_zero fun d _ => by rw [if_neg (Ne.symm h)]; ring) (fun h => absurd (mem_univ j) h)]
        simp only [if_true]
      refine Eq.trans ?_ (sum_congr rfl fun c _ => (h5 c).symm)
      have h6 : ∀ i, b i j * ((∑ c, X i c * V j c) * ∑ d, X i d * V j d)
          = ∑ c, ∑ d, b i j * (X i c * X i d) * V j c * V j d := fun i => by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun d _ => by ring
      refine (sum_congr rfl fun i _ => h6 i).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun d _ => by rw [sum_mul, sum_mul]
    have h7 : ∑ i, ∑ j, b i j * ((∑ c, X j c * V i c) * ∑ d, X i d * V j d)
        = ∑ i, ∑ c, ∑ j, ∑ d, b i j * (X j c * X i d) * V i c * V j d := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul_sum, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by ring
    rw [h1, h4, h7]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
    simp only [← mul_sum]
    split <;> ring
  rw [e1, e2, e3, e4]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
  unfold hR
  split <;> split <;> ring

end Algebra

end HE.Form
