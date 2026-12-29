module

public import HE.CloseModel
public import HE.FormCheck
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# From the four-point bound to the unique minimizer

`unique_of`: the theorem for one number of points, from the lower bound `B + C ∑_{i<j} ∏_v (t_ij - v)² ≤ E`, from tests with
integers and rational numbers, and from facts about the minimizer `X`.
-/

@[expose] public section

namespace HE

open Finset HE.Frame Form Matrix

/-- The lower bound with the penalty. -/
def PenaltyBound (N : ℕ) (B C : ℚ) (vs : List ℚ) : Prop :=
  ∀ x : Fin N → Fin 4 → ℝ, OnSphere x → Function.Injective x →
    (B : ℝ) + C * ∑ i, ∑ j with i < j, pen vs (∑ k, x i k * x j k) ≤ energy x

/-- The rational numbers of the local theorem. -/
structure Num where
  /-- the scale of the coordinates -/
  σ : ℚ
  /-- the scale of the weights -/
  βs : ℚ
  s : ℚ
  ν : ℚ
  /-- the error of the values of the inner products -/
  η : ℚ
  /-- the error of `Ω` -/
  eO : ℚ
  /-- the largest weight -/
  Bm : ℚ
  h : ℚ
  P0 : ℚ
  τ : ℚ
  w : ℚ
  /-- the smallest eigenvalue -/
  Λ : ℚ

/-- `∑_{i, j < N} (|O_ij| + 1)²`, up to the error -/
def frO (D : Data) (P : Par) (e : ℤ) : ℤ := sumBelow (fun i => sumBelow (fun j => (|omE D P i j| + e) ^ 2) D.N) D.N

/-- `∑_{i < N, c < 4} (|Xh_ic| + 1)²` -/
def frH (D : Data) : ℤ := sumBelow (fun i => sumBelow (fun c => (|ent D.Xh i c| + 1) ^ 2) 4) D.N

/-- The inequalities between the rational numbers. -/
def numOk (D : Data) (P : Par) (vs ρ : List ℚ) (ω γ : ℚ) (n : Num) : Bool :=
  decide (0 < n.σ ∧ 0 < n.βs ∧ 0 < n.s ∧ n.s < 1 ∧ 0 < n.ν ∧ n.ν < 1 ∧ 0 ≤ n.η ∧ 0 ≤ n.eO ∧ 0 ≤ D.κ ∧ 0 < γ ∧ 0 ≤ n.h) &&
  decide ((2 * ω / γ / (1 - n.s) + D.N * D.N * n.η ^ 2 / n.s) * n.h ≤ n.P0) &&
  decide (0 ≤ n.τ ∧ n.τ ≤ 1 / 2 ∧ 4 * n.h * n.P0 ≤ n.τ ^ 2 ∧ 0 ≤ n.w) &&
  decide (4 * (frO D P ⌈n.eO⌉ : ℚ) ≤ n.w ^ 2 * (n.σ ^ 2 * n.βs) ^ 2) && decide ((frH D : ℚ) ≤ n.h * n.σ ^ 2) &&
  decide (n.Λ * (n.σ ^ 2 * n.βs) ≤ D.lam - D.N * n.eO - 4 * (n.Bm * (4 * D.N) + D.κ * (4 * D.N)) / n.s) &&
  decide (n.w * n.τ + 4 * (n.Bm / (n.βs * (1 - n.s) * (1 - n.ν))) / n.ν * n.P0 < n.Λ) &&
  decide (0 ≤ D.mu ∧ (D.mu : ℚ) ≤ n.Bm) &&
  allBelow (fun b => decide (0 ≤ nth D.b b ∧ (nth D.b b : ℚ) ≤ n.Bm ∧ 0 ≤ ρ.getD b 0 ∧
    2 * (nth D.b b / (n.βs * (1 - n.s) * (1 - n.ν))) * (2 * (1 - vs.getD b 0 + n.η) ^ 2 *
      (1 - vs.getD b 0 + n.η + (ρ.getD b 0 + n.η))) ≤ 1)) vs.length

section

variable {N : ℕ}

/-- The energy does not depend on the order of the points. -/
theorem energy_perm (x : Fin N → Fin 4 → ℝ) (π : Equiv.Perm (Fin N)) : energy (fun i => x (π i)) = energy x := by
  have h : ∀ x : Fin N → Fin 4 → ℝ, 2 * energy x = ∑ i, ∑ j, 1 / ∑ k, (x i k - x j k) ^ 2 := fun x => by
    refine (Local.sum_pairs (fun i j => 1 / ∑ k, (x i k - x j k) ^ 2) (fun i j => ?_) fun i => ?_).symm
    · congr 1
      exact sum_congr rfl fun k _ => by ring
    · simp
  have h1 := h fun i => x (π i)
  rw [Equiv.sum_comp π (fun i => ∑ j, 1 / ∑ k, (x i k - x (π j) k) ^ 2)] at h1
  have h2 : ∑ i, ∑ j, 1 / ∑ k, (x i k - x (π j) k) ^ 2 = ∑ i, ∑ j, 1 / ∑ k, (x i k - x j k) ^ 2 :=
    sum_congr rfl fun i _ => Equiv.sum_comp π (fun j => 1 / ∑ k, (x i k - x j k) ^ 2)
  rw [h2, ← h x] at h1
  linarith

theorem fr_smul_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (e : ℝ) (h : ∀ i j, |A i j - B i j| ≤ e) :
    Local.fr (A - B) ≤ m * n * e ^ 2 := by
  have h1 : ∀ i j, (A - B) i j ^ 2 ≤ e ^ 2 := fun i j => by
    rw [Matrix.sub_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  calc Local.fr (A - B) ≤ ∑ _i : Fin m, ∑ _j : Fin n, e ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = m * n * e ^ 2 := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem fr_le_of_close {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : ℕ → ℕ → ℤ) (e : ℤ)
    (h : ∀ i j, |A i j - ((f i j : ℤ) : ℝ)| ≤ e) :
    Local.fr A ≤ ((sumBelow (fun i => sumBelow (fun j => (|f i j| + e) ^ 2) n) m : ℤ) : ℝ) := by
  rw [sumBelow_eq]
  refine sum_le_sum fun i _ => ?_
  rw [sumBelow_eq]
  refine sum_le_sum fun j _ => ?_
  push_cast
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have h1 := h i j
  have h2 : A i j = (A i j - ((f i j : ℤ) : ℝ)) + ((f i j : ℤ) : ℝ) := by ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem scale1 {σ β s ν : ℝ} (hβ : 0 < β) (hs : 0 < 1 - s) (hν : 0 < 1 - ν) (B M : ℝ) :
    B * (σ * M) ^ 2 = σ ^ 2 * (β * (1 - s)) * ((1 - ν) * (B / (β * (1 - s) * (1 - ν))) * M ^ 2) := by
  field_simp

theorem scale2 {σ β s κ Λ l f I T F : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hs : 0 < 1 - s) (hf : 0 ≤ f) (h1 : Λ * (σ ^ 2 * β) ≤ l)
    (h2 : l * f ≤ σ ^ 2 * β / 2 * I + (σ ^ 2 * (β * (1 - s)) * T + κ * (σ ^ 2 * F)) / (1 - s)) :
    Λ * f ≤ 1 / 2 * I + T + κ / (β * (1 - s)) * F := by
  have h3 := (mul_le_mul_of_nonneg_right h1 hf).trans h2
  have h4 : σ ^ 2 * β / 2 * I + (σ ^ 2 * (β * (1 - s)) * T + κ * (σ ^ 2 * F)) / (1 - s)
      = σ ^ 2 * β * (1 / 2 * I + T + κ / (β * (1 - s)) * F) := by
    field_simp
    ring
  rw [h4] at h3
  have h5 : Λ * (σ ^ 2 * β) * f = σ ^ 2 * β * (Λ * f) := by ring
  rw [h5] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

set_option maxHeartbeats 800000 in
/-- **From the lower bound with the penalty to the unique minimizer.** -/
theorem unique_of {P : Par} {D : Data} {Q : CAP.PSD.Params} {rows cols : ℕ} {vs : List ℚ} {B C ω γ : ℚ} {cs : List (ℚ × ℚ × ℚ)}
    {a a' : ℕ} {α : ℚ × ℚ × ℚ} {g δ δ' : ℚ} {n : Num} (hDN : D.N = N) (hPN : P.N = N) (hN0 : 0 < N) (hS : 0 ≤ P.S)
    (hV : P.V.length = vs.length) (h1 : cellsOk vs P.S P.V P.r ω γ 0 (-1) cs = true)
    (h2 : chebOk vs (cs.map fun c => c.2.2) N a a' α g δ δ' = true) (h3 : ∀ c12 < P.V.length, ∃ l, checkAll P a c12 l = true)
    (h3' : ∀ c12 < P.V.length, ∃ l, checkAll P a' c12 l = true)
    (hC : 0 < C) (hf : formOk D P Q rows = true) (hp : CAP.PSD.check Q rows cols = true)
    (hn : numOk D P vs (cs.map fun c => c.2.2) ω γ n = true)
    (X Xh : Matrix (Fin N) (Fin 4) ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (Om : Matrix (Fin N) (Fin N) ℝ)
    (hXs : OnSphere X) (hXi : Function.Injective X)
    (hgram : ∀ i j : Fin N, i ≠ j → |∑ k, X i k * X j k - (vs.getD (modelCol P i j) 0 : ℚ)| ≤ n.η)
    (hO : ∀ i j, i ≠ j → Om i j = 1 / (2 * (1 - ∑ k, X i k * X j k) ^ 2)) (hOX : Om * X = 0) (hX : Xhᵀ * X = 1) (hG : X = Xh * G)
    (aX : ∀ (i : Fin N) (c : Fin 4), |(n.σ : ℝ) * X i c - ((ent D.X i c : ℤ) : ℝ)| ≤ 1)
    (aH : ∀ (i : Fin N) (c : Fin 4), |(n.σ : ℝ) * Xh i c - ((ent D.Xh i c : ℤ) : ℝ)| ≤ 1)
    (aO : ∀ i j : Fin N, |(n.σ : ℝ) ^ 2 * n.βs / 2 * Om i j - ((omE D P i j : ℤ) : ℝ)| ≤ (n.eO : ℝ))
    (hE : energy X ≤ B + C * ω) (h4 : PenaltyBound N B C vs) : UniqueMinimizer X := by
  refine ⟨hXs, hXi, fun x hx hxi => ?_⟩
  by_cases hEx : energy x ≤ energy X
  swap
  · exact ⟨(not_le.1 hEx).le, fun h => absurd h.le hEx⟩
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hW : ∑ i, ∑ j with i < j, pen vs (∑ k, x i k * x j k) ≤ ω := by
    have := (h4 x hx hxi).trans (hEx.trans hE)
    exact le_of_mul_le_mul_left (by linarith) hC'
  obtain ⟨π, m1, m2⟩ := close_model hPN hN0 hS hV h1 h2 h3 h3' hx hW
  have hmN : 0 < P.V.length := by
    by_contra h0
    obtain rfl : vs = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨k1, -⟩ := cells_sound hS cs 0 (-1) h1
    obtain rfl : cs = [] := List.length_eq_zero_iff.1 (by simp only [List.length_nil] at k1; omega)
    simp [cellsOk] at h1
    norm_num at h1
  have hs : ∀ i j, i < P.N → j < P.N → modelCol P i j = modelCol P j i := by
    obtain ⟨l, hl⟩ := h3 0 hmN
    exact (parOk_iff (checkAll_spec hl).1).2
  set ρ := cs.map fun c => c.2.2 with hρ
  subst hDN
  -- the numbers
  simp only [numOk, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩ := hn
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := q1
  obtain ⟨w1, w2, w3, w4⟩ := q3
  have u1' : (0 : ℝ) < n.σ := by exact_mod_cast u1
  have u2' : (0 : ℝ) < n.βs := by exact_mod_cast u2
  have u3' : (0 : ℝ) < n.s := by exact_mod_cast u3
  have u4' : (n.s : ℝ) < 1 := by exact_mod_cast u4
  have u5' : (0 : ℝ) < n.ν := by exact_mod_cast u5
  have u6' : (n.ν : ℝ) < 1 := by exact_mod_cast u6
  have u7' : (0 : ℝ) ≤ n.η := by exact_mod_cast u7
  have u8' : (0 : ℝ) ≤ n.eO := by exact_mod_cast u8
  have u9' : (0 : ℝ) ≤ D.κ := by exact_mod_cast u9
  have u10' : (0 : ℝ) < γ := by exact_mod_cast u10
  have u11' : (0 : ℝ) ≤ n.h := by exact_mod_cast u11
  have t1 : (0 : ℝ) < 1 - n.s := by linarith
  have t2 : (0 : ℝ) < 1 - n.ν := by linarith
  have t3 : (0 : ℝ) < n.βs * (1 - n.s) * (1 - n.ν) := by positivity
  have hSS : (0 : ℝ) < n.σ ^ 2 * n.βs := by positivity
  -- the weights
  have hBs : ∀ i j : Fin D.N, bE D P i j = bE D P j i := fun i j => by
    unfold bE
    rw [beq_fin, beq_fin, hs i j (by rw [hPN]; exact i.2) (by rw [hPN]; exact j.2)]
    by_cases e : i = j
    · subst e; rfl
    · rw [decide_eq_false e, decide_eq_false (Ne.symm e)]
  have hBne : ∀ i j : Fin D.N, i ≠ j → bE D P i j = nth D.b (modelCol P i j) := fun i j hij => by
    unfold bE
    rw [beq_fin, decide_eq_false hij]
  have hB : ∀ i j : Fin D.N, 0 ≤ bE D P i j ∧ (bE D P i j : ℚ) ≤ n.Bm := fun i j => by
    by_cases e : i = j
    · subst e
      unfold bE
      rw [beq_fin, decide_eq_true rfl]
      exact q8
    · rw [hBne i j e]
      have := allBelow_of q9 (m1 i j e).1
      simp only [decide_eq_true_eq] at this
      exact ⟨this.1, this.2.1⟩
  have hB0 : ∀ i j : Fin D.N, (0 : ℝ) ≤ mB D P i j := fun i j => by
    have := (hB i j).1
    unfold mB
    exact_mod_cast this
  have hBm : ∀ i j : Fin D.N, mB D P i j ≤ (n.Bm : ℝ) := fun i j => by
    have := (hB i j).2
    unfold mB
    exact_mod_cast this
  -- the quadratic form
  have hform := form_nonneg hPN hs hf hp
  have a1 : Local.fr ((n.σ : ℝ) • X - mX D.N D.X) ≤ 4 * D.N := by
    refine (fr_smul_sub_le _ _ 1 fun i c => ?_).trans (le_of_eq (by push_cast; ring))
    rw [Matrix.smul_apply, smul_eq_mul]
    exact aX i c
  have a2 : Local.fr ((n.σ : ℝ) • Xh - mX D.N D.Xh) ≤ 4 * D.N := by
    refine (fr_smul_sub_le _ _ 1 fun i c => ?_).trans (le_of_eq (by push_cast; ring))
    rw [Matrix.smul_apply, smul_eq_mul]
    exact aH i c
  have a3 : Local.fr (((n.σ : ℝ) ^ 2 * n.βs / 2) • Om - mO D P) ≤ (D.N * n.eO) ^ 2 := by
    refine (fr_smul_sub_le _ _ n.eO fun i j => ?_).trans (le_of_eq (by ring))
    rw [Matrix.smul_apply, smul_eq_mul]
    exact aO i j
  have happ := Local.form_approx ((n.σ : ℝ) • X) ((n.σ : ℝ) • Xh)
    (mX D.N D.X) (mX D.N D.Xh) (((n.σ : ℝ) ^ 2 * n.βs / 2) • Om) (mO D P) (mB D P) u3' u4' hB0 hBm u9' a1 a2
    (mul_nonneg (Nat.cast_nonneg _) u8') a3 hform
  let b : Matrix (Fin D.N) (Fin D.N) ℝ := fun i j => mB D P i j / (n.βs * (1 - n.s) * (1 - n.ν))
  have hQ : ∀ V : Matrix (Fin D.N) (Fin 4) ℝ, (n.Λ : ℝ) * Local.fr V ≤ 1 / 2 * Local.ipr Om (V * Vᵀ)
      + ∑ i, ∑ j, (1 - (n.ν : ℝ)) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2
      + D.κ / (n.βs * (1 - n.s)) * Local.fr (Xhᵀ * V - (Xhᵀ * V)ᵀ) := by
    intro V
    have k1 := happ V
    have k2 : Local.ipr (((n.σ : ℝ) ^ 2 * n.βs / 2) • Om) (V * Vᵀ) = (n.σ : ℝ) ^ 2 * n.βs / 2 * Local.ipr Om (V * Vᵀ) := by
      rw [Local.ipr_comm, Local.ipr_smul, Local.ipr_comm]
    have k3 : ((n.σ : ℝ) • X) * Vᵀ + V * ((n.σ : ℝ) • X)ᵀ = (n.σ : ℝ) • (X * Vᵀ + V * Xᵀ) := by
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    have k4 : ((n.σ : ℝ) • Xh)ᵀ * V - (((n.σ : ℝ) • Xh)ᵀ * V)ᵀ = (n.σ : ℝ) • (Xhᵀ * V - (Xhᵀ * V)ᵀ) := by
      rw [transpose_smul, Matrix.smul_mul, transpose_smul, smul_sub]
    have k5 : ∑ i, ∑ j, mB D P i j * ((n.σ : ℝ) • (X * Vᵀ + V * Xᵀ)) i j ^ 2
        = (n.σ : ℝ) ^ 2 * (n.βs * (1 - n.s)) * ∑ i, ∑ j, (1 - (n.ν : ℝ)) * b i j * (X * Vᵀ + V * Xᵀ) i j ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      exact scale1 u2' t1 t2 _ _
    rw [k2, k3, k4, k5, Local.fr_smul] at k1
    have k6 : (n.Λ : ℝ) * (n.σ ^ 2 * n.βs) ≤ D.lam - D.N * n.eO - 4 * (n.Bm * (4 * D.N) + D.κ * (4 * D.N)) / n.s := by
      exact_mod_cast q6
    exact scale2 u1' u2' t1 (Local.fr_nonneg V) k6 k1
  -- the points
  let Y : Matrix (Fin D.N) (Fin 4) ℝ := fun i => x (π i)
  have hY : OnSphere Y := fun i => hx (π i)
  have gX : ∀ i j, (X * Xᵀ) i j = ∑ k, X i k * X j k := fun i j => by simp only [mul_apply, transpose_apply]
  have gY : ∀ i j, (Y * Yᵀ) i j = ∑ k, x (π i) k * x (π j) k := fun i j => by
    rw [mul_apply]
    rfl
  have hP0 : Local.fr (Y * Yᵀ - X * Xᵀ) * n.h ≤ n.P0 := by
    have k1 : Local.fr (Y * Yᵀ - X * Xᵀ) ≤ 2 * ω / γ / (1 - n.s) + D.N * D.N * n.η ^ 2 / n.s := by
      have k2 : Local.fr (Y * Yᵀ - X * Xᵀ) ≤ ∑ i, ∑ j,
          ((if i = j then 0 else (∑ k, x (π i) k * x (π j) k - (vs.getD (modelCol P i j) 0 : ℚ)) ^ 2) / (1 - (n.s : ℝ))
            + (n.η : ℝ) ^ 2 / n.s) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [Matrix.sub_apply, gX, gY]
        by_cases e : i = j
        · subst e
          rw [if_pos rfl, ip_self hx, ip_self hXs, sub_self]
          have : 0 ≤ (n.η : ℝ) ^ 2 / n.s := by positivity
          simpa using this
        · rw [if_neg e]
          have k3 : ∑ k, x (π i) k * x (π j) k - ∑ k, X i k * X j k
              = (∑ k, x (π i) k * x (π j) k - (vs.getD (modelCol P i j) 0 : ℚ))
                - (∑ k, X i k * X j k - (vs.getD (modelCol P i j) 0 : ℚ)) := by ring
          rw [k3]
          refine (Local.sq_sub_le u3' u4' _ _).trans (add_le_add_right ?_ _)
          refine div_le_div_of_nonneg_right ?_ u3'.le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgram i j e) 2
      refine k2.trans ?_
      have k4 : ∑ i : Fin D.N, ∑ j : Fin D.N,
          ((if i = j then 0 else (∑ k, x (π i) k * x (π j) k - (vs.getD (modelCol P i j) 0 : ℚ)) ^ 2) / (1 - (n.s : ℝ))
            + (n.η : ℝ) ^ 2 / n.s)
          = (∑ i : Fin D.N, ∑ j : Fin D.N,
              if i = j then 0 else (∑ k, x (π i) k * x (π j) k - (vs.getD (modelCol P i j) 0 : ℚ)) ^ 2) / (1 - (n.s : ℝ))
            + D.N * D.N * n.η ^ 2 / n.s := by
        simp only [sum_add_distrib, sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [k4]
      refine add_le_add_left (div_le_div_of_nonneg_right ?_ t1.le) _
      rw [le_div_iff₀ u10', mul_comm]
      exact m2
    refine (mul_le_mul_of_nonneg_right k1 u11').trans ?_
    exact_mod_cast q2
  have hh : Local.fr Xh ≤ n.h := by
    have k1 := fr_le_of_close ((n.σ : ℝ) • Xh) (fun i c => ent D.Xh i c) 1 (fun i c => by
      rw [Matrix.smul_apply, smul_eq_mul, Int.cast_one]
      exact aH i c)
    rw [Local.fr_smul] at k1
    have k2 : ((frH D : ℤ) : ℝ) ≤ n.h * n.σ ^ 2 := by exact_mod_cast q5
    have k3 : (n.σ : ℝ) ^ 2 * Local.fr Xh ≤ n.σ ^ 2 * n.h := (k1.trans k2).trans (le_of_eq (mul_comm _ _))
    exact le_of_mul_le_mul_left k3 (by positivity)
  have hw : Local.fr Om ≤ (n.w : ℝ) ^ 2 := by
    have k1 := fr_le_of_close (((n.σ : ℝ) ^ 2 * n.βs / 2) • Om) (fun i j => omE D P i j) ⌈n.eO⌉ (fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul]
      refine (aO i j).trans ?_
      have := Int.le_ceil n.eO
      exact_mod_cast this)
    rw [Local.fr_smul] at k1
    have k2 : 4 * ((frO D P ⌈n.eO⌉ : ℤ) : ℝ) ≤ n.w ^ 2 * (n.σ ^ 2 * n.βs) ^ 2 := by exact_mod_cast q4
    have k3 : ((n.σ : ℝ) ^ 2 * n.βs) ^ 2 * Local.fr Om ≤ (n.σ ^ 2 * n.βs) ^ 2 * n.w ^ 2 := by
      have k4 : ((n.σ : ℝ) ^ 2 * n.βs / 2) ^ 2 * Local.fr Om ≤ ((frO D P ⌈n.eO⌉ : ℤ) : ℝ) := k1
      have k5 : ((n.σ : ℝ) ^ 2 * n.βs) ^ 2 * Local.fr Om = 4 * (((n.σ : ℝ) ^ 2 * n.βs / 2) ^ 2 * Local.fr Om) := by ring
      rw [k5]
      linarith
    exact le_of_mul_le_mul_left k3 (by positivity)
  have hb0 : ∀ i j, 0 ≤ b i j := fun i j => div_nonneg (hB0 i j) t3.le
  have hsymm : ∀ i j : Fin D.N, i ≠ j → |∑ k, x (π i) k * x (π j) k - (vs.getD (modelCol P i j) 0 : ℚ)|
      ≤ (ρ.getD (modelCol P i j) 0 : ℚ) := fun i j e => (m1 i j e).2
  obtain ⟨r1, r2⟩ := Local.local_min X Y Xh G Om b (fun i j => (ρ.getD (modelCol P i j) 0 : ℚ) + n.η) hXs hY
    (fun i j e => ip_lt_one hXs hXi e) (fun i j e => ip_lt_one hx hxi fun h => e (π.injective h)) hX hG hO hOX
    (fun i j => by simp only [b, mB, hBs i j])
    (fun i j e => by
      have k1 := (abs_le.1 (hsymm i j e)).1
      have k2 := (abs_le.1 (hgram i j e)).2
      change ∑ k, X i k * X j k - ∑ k, x (π i) k * x (π j) k ≤ _
      linarith)
    (fun i j e => by
      have k0 := allBelow_of q9 (m1 i j e).1
      simp only [decide_eq_true_eq] at k0
      obtain ⟨-, -, k1, k2⟩ := k0
      have k1' : (0 : ℝ) ≤ (ρ.getD (modelCol P i j) 0 : ℚ) := by exact_mod_cast k1
      have k3 : 2 * (((nth D.b (modelCol P i j) : ℤ) : ℝ) / (n.βs * (1 - n.s) * (1 - n.ν)))
          * (2 * (1 - (vs.getD (modelCol P i j) 0 : ℚ) + n.η) ^ 2 *
            (1 - (vs.getD (modelCol P i j) 0 : ℚ) + n.η + ((ρ.getD (modelCol P i j) 0 : ℚ) + n.η))) ≤ (1 : ℝ) := by
        exact_mod_cast k2
      have k4 : b i j = ((nth D.b (modelCol P i j) : ℤ) : ℝ) / (n.βs * (1 - n.s) * (1 - n.ν)) := by
        simp only [b, mB, hBne i j e]
      have k5 := (abs_le.1 (hgram i j e)).1
      have k6 : 0 < 1 - ∑ k, X i k * X j k := by linarith [ip_lt_one hXs hXi e]
      have k7 : 1 - ∑ k, X i k * X j k ≤ 1 - (vs.getD (modelCol P i j) 0 : ℚ) + n.η := by linarith
      refine le_trans ?_ k3
      rw [← k4]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (hb0 i j))
      refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k6.le k7 2) (by norm_num)) (by linarith) (by linarith)
        (by positivity))
    (lam := n.Λ) (ν := n.ν) (κ := D.κ / (n.βs * (1 - n.s))) (h := n.h) (P0 := n.P0) (τ := n.τ) (w := n.w)
    (β := n.Bm / (n.βs * (1 - n.s) * (1 - n.ν))) u5' u6' hb0 (fun i j => div_le_div_of_nonneg_right (hBm i j) t3.le) hh hP0
    (by exact_mod_cast w1) (by
      have : ((n.τ : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast w2
      push_cast at this
      exact this) (by exact_mod_cast w3) (by exact_mod_cast w4) hw (by exact_mod_cast q7) hQ
  have hEY : energy Y = energy x := energy_perm x π
  rw [hEY] at r1 r2
  refine ⟨r1, fun h => ?_⟩
  obtain ⟨A, hA, hYA⟩ := r2 h.le
  refine ⟨Aᵀ, ?_, π.symm, fun i => ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    change Aᵀ * Aᵀᵀ = 1
    rw [transpose_transpose]
    exact mul_eq_one_comm.1 hA
  · have k1 : Y (π.symm i) = x i := by simp only [Y, Equiv.apply_symm_apply]
    rw [← k1, hYA]
    ext k
    rw [mul_apply]
    simp only [mulVec, dotProduct, transpose_apply]
    exact sum_congr rfl fun l _ => mul_comm _ _

end

end HE
