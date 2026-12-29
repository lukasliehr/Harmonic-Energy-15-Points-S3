module

public import N15.Exact

/-!
# Fifteen points: the theorem from the four-point bound

`harmonic15_of`: the lower bound `B + (1/8) ∑_{i<j} ∏_v (t_ij - v)² ≤ E` with `E(X15) ≤ B + 3 · 10⁻¹²` implies `Harmonic15`.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

/-- The matrix of the coordinates. -/
noncomputable def mX15 : Matrix (Fin 15) (Fin 4) ℝ := X15

theorem gram15 (i j : Fin 15) : ∑ k, X15 i k * X15 j k
    = 1 / 16 * (if i = j then 16 else (nthZ val15 (modelCol P15 i j)).ev) := by
  have h1 := allBelow_of gram15_ok i.2
  have h2 := Z4.beq_iff (allBelow_of h1 j.2)
  have h3 := congrArg Z4.ev h2
  rw [Z4.ev_sum] at h3
  have h4 : ∑ k, X15 i k * X15 j k = 1 / 16 * ∑ k : Fin 4, (Z4.mul (entZ tz15 i k) (entZ tz15 j k)).ev := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [X15_eqZ, X15_eqZ, Z4.ev_mul]
    ring
  rw [h4, h3]
  congr 1
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
    have := Z4.ev_ofZ 16
    simpa [Z4.ofZ] using this
  · rw [if_neg h, if_neg fun e => h (Fin.ext e)]

theorem gram15_ne {i j : Fin 15} (h : i ≠ j) : ∑ k, X15 i k * X15 j k = 1 / 16 * (nthZ val15 (modelCol P15 i j)).ev := by
  rw [gram15, if_neg h]

theorem onSphere15 : OnSphere X15 := fun i => by
  have := gram15 i i
  rw [if_pos rfl] at this
  norm_num at this
  rw [← this]
  exact sum_congr rfl fun _ _ => sq _

theorem col15_lt (i j : Fin 15) : modelCol P15 i j < 5 := by
  have h1 := allBelow_of modelCol15 i.2
  exact of_decide_eq_true (allBelow_of h1 j.2)

theorem gram15_near {i j : Fin 15} (h : i ≠ j) : |∑ k, X15 i k * X15 j k - (vs15.getD (modelCol P15 i j) 0 : ℚ)| ≤ num15.η := by
  have h1 := F4.near_sound (allBelow_of near15_v (col15_lt i j))
  rw [F4.ev_smul] at h1
  rw [gram15_ne h]
  push_cast at h1
  exact h1

/-- `I (2 - 2 t) = 42` and `I² = Ω`, with the integers of the tables. -/
theorem inv15_eq {i j : Fin 15} (h : i ≠ j) :
    (nthZ inv15 (modelCol P15 i j)).ev * (2 * (1 - ∑ k, X15 i k * X15 j k)) = 42 ∧
      (nthZ inv15 (modelCol P15 i j)).ev ^ 2 = (nthZ omZ15 (modelCol P15 i j)).ev := by
  have h1 := allBelow_of inv15_ok (col15_lt i j)
  simp only [Bool.and_eq_true] at h1
  have h2 := congrArg Z4.ev (Z4.beq_iff h1.1)
  have h3 := congrArg Z4.ev (Z4.beq_iff h1.2)
  rw [Z4.ev_mul, Z4.ev_add, Z4.ev_mul] at h2
  rw [Z4.ev_mul] at h3
  have e1 : Z4.ev ⟨32, 0, 0, 0⟩ = 32 := by simpa [Z4.ofZ] using Z4.ev_ofZ 32
  have e2 : Z4.ev ⟨-2, 0, 0, 0⟩ = -2 := by simpa [Z4.ofZ] using Z4.ev_ofZ (-2)
  have e3 : Z4.ev ⟨672, 0, 0, 0⟩ = 672 := by simpa [Z4.ofZ] using Z4.ev_ofZ 672
  rw [e1, e2, e3] at h2
  refine ⟨?_, by rw [sq]; exact h3⟩
  rw [gram15_ne h]
  linarith

theorem lt15 {i j : Fin 15} (h : i ≠ j) : ∑ k, X15 i k * X15 j k < 1 := by
  refine lt_of_le_of_ne ?_ fun e => ?_
  · have h1 := sum_mul_sq_le_sq_mul_sq univ (X15 i) (X15 j)
    rw [onSphere15 i, onSphere15 j, one_mul] at h1
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (by simpa using h1) zero_le_one)
  · have h1 := (inv15_eq h).1
    rw [e] at h1
    norm_num at h1

theorem injective15 : Function.Injective X15 := fun i j e => by
  by_contra h
  have h1 := lt15 h
  have h2 : ∑ k, X15 i k * X15 j k = 1 := by
    rw [← e, ← onSphere15 i]
    exact sum_congr rfl fun _ _ => (sq _).symm
  linarith

theorem energy15 : energy X15 = 883 / 14 - 27 * √2 / 7 := by
  rw [Local.energy_eq _ onSphere15]
  have h1 := congrArg Z4.ev (Z4.beq_iff energy15_ok)
  rw [Z4.ev_sum] at h1
  have h2 : ∑ i, ∑ j with i < j, 1 / (2 * (1 - ∑ k, X15 i k * X15 j k))
      = 1 / 42 * ∑ i : Fin 15, (Z4.sum (fun j => if (i : ℕ) < j then nthZ inv15 (modelCol P15 i j) else ⟨0, 0, 0, 0⟩) 15).ev := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Z4.ev_sum, sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [if_pos h, if_pos (Fin.lt_def.1 h)]
      have h3 := (inv15_eq h.ne).1
      have h4 := lt15 h.ne
      have h5 : 0 < 2 * (1 - ∑ k, X15 i k * X15 j k) := by linarith
      rw [div_eq_iff h5.ne']
      linarith
    · rw [if_neg h, if_neg fun e => h (Fin.lt_def.2 e)]
      have : Z4.ev ⟨0, 0, 0, 0⟩ = 0 := by simpa [Z4.ofZ] using Z4.ev_ofZ 0
      rw [this, mul_zero]
  rw [h2, h1]
  simp only [Z4.ev, Z4.toF, F4.ev]
  push_cast
  ring

/-- The matrix `Ω`. -/
noncomputable def mOm15 : Matrix (Fin 15) (Fin 15) ℝ := fun i j => 1 / 882 * (OmZ i j).ev

theorem mOm15_ne {i j : Fin 15} (h : i ≠ j) : mOm15 i j = 1 / 882 * (nthZ omZ15 (modelCol P15 i j)).ev := by
  unfold mOm15 OmZ
  rw [if_neg fun e => h (Fin.ext e)]

theorem colours15 : ∀ c12 < P15.V.length, ∃ l, checkAll P15 4 c12 l = true := fun c12 h => by
  have h' : c12 < 5 := h
  interval_cases c12
  · exact ⟨_, check15_4_0⟩
  · exact ⟨_, check15_4_1⟩
  · exact ⟨_, check15_4_2⟩
  · exact ⟨_, check15_4_3⟩
  · exact ⟨_, check15_4_4⟩

/-- **Fifteen points**: the theorem from the lower bound with the penalty. -/
theorem harmonic15_of {B : ℚ} (hB : 57.616604830847 ≤ B + 1 / 8 * om15) (h : PenaltyBound 15 B (1 / 8) vs15) : Harmonic15 := by
  refine ⟨?_, energy15⟩
  have hr2 : √2 ≤ 1.41421356237309505 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hr2' : 1.41421356237309504 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine unique_of (N := 15) (P := P15) (D := D15F) (Q := Q15) (rows := rows15) (cols := cols15) (γ := gam15) (cs := cells15)
    (a := 4) (a' := 4) (n := num15) rfl rfl (by norm_num) (by decide) rfl cells15_ok cheb15_ok ?_ ?_ (by norm_num) form15_ok psd15_ok
    num15_ok mX15 ((4 / 15 : ℝ) • mX15) ((15 / 4 : ℝ) • 1) mOm15 onSphere15 injective15 (fun i j hij => gram15_near hij) ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h
  · exact colours15
  · exact colours15
  · intro i j hij
    obtain ⟨h1, h2⟩ := inv15_eq hij
    have h3 := lt15 hij
    have h4 : 0 < 1 - ∑ k, X15 i k * X15 j k := by linarith
    change mOm15 i j = 1 / (2 * (1 - ∑ k, X15 i k * X15 j k) ^ 2)
    rw [mOm15_ne hij, ← h2, eq_div_iff (by positivity)]
    have h5 : (nthZ inv15 (modelCol P15 i j)).ev * (1 - ∑ k, X15 i k * X15 j k) = 21 := by linarith
    calc _ = 1 / 441 * ((nthZ inv15 (modelCol P15 i j)).ev * (1 - ∑ k, X15 i k * X15 j k)) ^ 2 := by ring
      _ = 1 := by rw [h5]; norm_num
  · ext i k
    have h1 := allBelow_of crit15_ok i.2
    have h2 := congrArg Z4.ev (Z4.beq_iff (allBelow_of h1 k.2))
    rw [Z4.ev_sum] at h2
    have h3 : Z4.ev ⟨0, 0, 0, 0⟩ = 0 := by simpa [Z4.ofZ] using Z4.ev_ofZ 0
    rw [h3] at h2
    rw [mul_apply, Matrix.zero_apply]
    have h4 : ∑ j, mOm15 i j * mX15 j k = 1 / 3528 * ∑ j : Fin 15, (Z4.mul (OmZ i j) (entZ tz15 j k)).ev := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Z4.ev_mul]
      unfold mOm15 mX15
      rw [X15_eqZ]
      ring
    rw [h4, h2, mul_zero]
  · ext c d
    have h1 := allBelow_of dual15_ok c.2
    have h2 := congrArg Z4.ev (Z4.beq_iff (allBelow_of h1 d.2))
    rw [Z4.ev_sum] at h2
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_apply, mul_apply, smul_eq_mul]
    have h4 : ∑ i, mX15ᵀ c i * mX15 i d = 1 / 16 * ∑ i : Fin 15, (Z4.mul (entZ tz15 i c) (entZ tz15 i d)).ev := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Z4.ev_mul, transpose_apply]
      unfold mX15
      rw [X15_eqZ, X15_eqZ]
      ring
    rw [h4, h2]
    by_cases e : c = d
    · subst e
      rw [if_pos rfl, Matrix.one_apply_eq]
      have : Z4.ev ⟨60, 0, 0, 0⟩ = 60 := by simpa [Z4.ofZ] using Z4.ev_ofZ 60
      rw [this]
      norm_num
    · rw [if_neg fun e' => e (Fin.ext e'), Matrix.one_apply_ne e]
      have : Z4.ev ⟨0, 0, 0, 0⟩ = 0 := by simpa [Z4.ofZ] using Z4.ev_ofZ 0
      rw [this]
      norm_num
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  · intro i c
    have h0 := allBelow_of near15_X i.2
    have h1 := allBelow_of h0 c.2
    simp only [Bool.and_eq_true] at h1
    have h2 := F4.near_sound h1.1
    rw [F4.ev_smul] at h2
    have e : (num15.σ : ℝ) * mX15 i c = ((num15.σ / 4 : ℚ) : ℝ) * F4.ev (entZ tz15 i c).toF := by
      unfold mX15
      rw [X15_eqZ, Z4.ev]
      push_cast
      ring
    rw [e]
    exact_mod_cast h2
  · intro i c
    have h0 := allBelow_of near15_X i.2
    have h1 := allBelow_of h0 c.2
    simp only [Bool.and_eq_true] at h1
    have h2 := F4.near_sound h1.2
    rw [F4.ev_smul] at h2
    have e : (num15.σ : ℝ) * ((4 / 15 : ℝ) • mX15) i c = ((num15.σ / 15 : ℚ) : ℝ) * F4.ev (entZ tz15 i c).toF := by
      rw [Matrix.smul_apply, smul_eq_mul]
      unfold mX15
      rw [X15_eqZ, Z4.ev]
      push_cast
      ring
    rw [e]
    exact_mod_cast h2
  · intro i j
    have h0 := near15_O
    simp only [Bool.and_eq_true] at h0
    by_cases e : i = j
    · subst e
      have h2 := F4.near_sound (allBelow_of h0.2 i.2)
      rw [F4.ev_smul] at h2
      have e1 : (num15.σ : ℝ) ^ 2 * num15.βs / 2 * mOm15 i i = ((num15.σ ^ 2 * num15.βs / 1764 : ℚ) : ℝ) * F4.ev (OmZ i i).toF := by
        unfold mOm15
        rw [Z4.ev]
        push_cast
        ring
      have e2 : omE D15F P15 i i = nth D15F.omd i := by
        unfold omE
        rw [beq_fin, decide_eq_true rfl]
      rw [e1, e2]
      exact_mod_cast h2
    · have h2 := F4.near_sound (allBelow_of h0.1 (col15_lt i j))
      rw [F4.ev_smul] at h2
      have e1 : (num15.σ : ℝ) ^ 2 * num15.βs / 2 * mOm15 i j
          = ((num15.σ ^ 2 * num15.βs / 1764 : ℚ) : ℝ) * F4.ev (nthZ omZ15 (modelCol P15 i j)).toF := by
        rw [mOm15_ne e, Z4.ev]
        push_cast
        ring
      have e2 : omE D15F P15 i j = nth D15F.om (modelCol P15 i j) := by
        unfold omE
        rw [beq_fin, decide_eq_false e]
      rw [e1, e2]
      exact_mod_cast h2
  · change energy X15 ≤ _
    rw [energy15]
    have : ((57.616604830847 : ℚ) : ℝ) ≤ ((B + 1 / 8 * om15 : ℚ) : ℝ) := by exact_mod_cast hB
    push_cast at this ⊢
    refine le_trans ?_ this
    norm_num
    linarith

end HE
