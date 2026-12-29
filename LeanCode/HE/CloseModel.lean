module

public import HE.Penalty
public import HE.LocalApprox
public import Mathlib.Logic.Equiv.Fintype

/-!
# A configuration with small energy is close to the model

`close_model`: let the energy be at least `B + C ∑_{i<j} W (t_ij)`, and let the tests be accepted. Then after a relabelling, every
inner product of a configuration with energy at most `B + C ω` is close to the value of the colour of the pair in the model.
-/

@[expose] public section

namespace HE

open Finset HE.Frame

/-- The averages: the test for `exists_three`. -/
def chebOk (vs ρ : List ℚ) (N a a' : ℕ) (α : ℚ × ℚ × ℚ) (g δ δ' : ℚ) : Bool :=
  decide (0 ≤ α.1 ∧ 0 ≤ α.2.1 ∧ 0 ≤ α.2.2 ∧ 0 ≤ δ ∧ 0 ≤ δ' ∧ chebQ α 1 + (N - 1) * g + 2 * δ + 2 * δ' < 0) &&
    allBelow (fun b => decide (|vs.getD b 0| ≤ 1 ∧ chebQ α (vs.getD b 0) + (2 * α.1 + 8 * α.2.1 + 28 * α.2.2) * ρ.getD b 0
      ≤ g + (if b = a then δ else 0) + if b = a' then δ' else 0)) vs.length

theorem chebQ_cast (α : ℚ × ℚ × ℚ) (t : ℚ) : ((chebQ α t : ℚ) : ℝ) = cheb α t := by
  unfold chebQ cheb
  push_cast
  ring

section

variable {N : ℕ} {x : Fin N → Fin 4 → ℝ}

theorem ip_symm (x : Fin N → Fin 4 → ℝ) (i j : Fin N) : ∑ k, x i k * x j k = ∑ k, x j k * x i k :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_self (hx : OnSphere x) (i : Fin N) : ∑ k, x i k * x i k = 1 := by
  rw [← hx i]
  exact sum_congr rfl fun _ _ => (sq _).symm

theorem ip_abs_le (hx : OnSphere x) (i j : Fin N) : |∑ k, x i k * x j k| ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (x i) (x j)
  rw [hx i, hx j, one_mul] at h
  exact abs_le_of_sq_le_sq (by simpa using h) zero_le_one

/-- The inner product of two distinct unit vectors is less than one. -/
theorem ip_lt_one (hx : OnSphere x) (hi : Function.Injective x) {i j : Fin N} (hij : i ≠ j) : ∑ k, x i k * x j k < 1 := by
  refine lt_of_le_of_ne ((le_abs_self _).trans (ip_abs_le hx i j)) fun h => hij (hi ?_)
  have h1 := Local.dist_eq (hx i) (hx j)
  rw [h, sub_self, mul_zero] at h1
  have h2 := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h1
  ext k
  have := (pow_eq_zero_iff two_ne_zero).1 (h2 k (mem_univ k))
  linarith

open Classical in
/-- The colour of a number. -/
noncomputable def colOf (vs ρ : List ℚ) (P : Par) (γ : ℚ) (t : ℝ) : ℕ :=
  if h : ∃ b < vs.length, |t - (vs.getD b 0 : ℚ)| ≤ (ρ.getD b 0 : ℚ) ∧ (γ : ℝ) * (t - (vs.getD b 0 : ℚ)) ^ 2 ≤ pen vs t ∧
    |(P.S : ℝ) * t - ((nth P.V b : ℤ) : ℝ)| ≤ ((nth P.r b : ℤ) : ℝ) then h.choose else 0

/-- **A configuration with small energy is close to the model.** -/
theorem close_model {P : Par} {vs : List ℚ} {ω γ : ℚ} {cs : List (ℚ × ℚ × ℚ)} {a a' : ℕ} {α : ℚ × ℚ × ℚ} {g δ δ' : ℚ} (hN : P.N = N)
    (hN0 : 0 < N) (hS : 0 ≤ P.S) (hV : P.V.length = vs.length) (h1 : cellsOk vs P.S P.V P.r ω γ 0 (-1) cs = true)
    (h2 : chebOk vs (cs.map fun c => c.2.2) N a a' α g δ δ' = true) (h3 : ∀ c12 < P.V.length, ∃ l, checkAll P a c12 l = true)
    (h3' : ∀ c12 < P.V.length, ∃ l, checkAll P a' c12 l = true)
    (hx : OnSphere x) (hW : ∑ i, ∑ j with i < j, pen vs (∑ k, x i k * x j k) ≤ ω) :
    ∃ π : Equiv.Perm (Fin N), (∀ i j : Fin N, i ≠ j → modelCol P i j < vs.length ∧
        |∑ k, x (π i) k * x (π j) k - (vs.getD (modelCol P i j) 0 : ℚ)| ≤ ((cs.map fun c => c.2.2).getD (modelCol P i j) 0 : ℚ)) ∧
      γ * ∑ i, ∑ j, (if i = j then 0 else (∑ k, x (π i) k * x (π j) k - (vs.getD (modelCol P i j) 0 : ℚ)) ^ 2) ≤ 2 * ω := by
  set ρ := cs.map fun c => c.2.2 with hρ
  obtain ⟨k1, k2⟩ := cells_sound hS cs 0 (-1) h1
  -- every pair has a small penalty
  have hs : ∀ i j, pen vs (∑ k, x i k * x j k) = pen vs (∑ k, x j k * x i k) := fun i j => by rw [ip_symm]
  have hlt : ∀ i j, i < j → pen vs (∑ k, x i k * x j k) ≤ ω := fun i j hij => by
    refine le_trans ?_ hW
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ j with i < j, pen vs (∑ k, x i k * x j k))
      (fun i _ => sum_nonneg fun j _ => pen_nonneg _ _) (mem_univ i))
    exact single_le_sum (f := fun j => pen vs (∑ k, x i k * x j k)) (fun j _ => pen_nonneg _ _) (mem_filter.2 ⟨mem_univ j, hij⟩)
  have hne : ∀ i j, i ≠ j → pen vs (∑ k, x i k * x j k) ≤ ω := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [hs]; exact hlt j i h
  -- the colours
  let c : Fin N → Fin N → ℕ := fun i j => colOf vs ρ P γ (∑ k, x i k * x j k)
  have hc : ∀ i j, i ≠ j → c i j < vs.length ∧ |∑ k, x i k * x j k - (vs.getD (c i j) 0 : ℚ)| ≤ (ρ.getD (c i j) 0 : ℚ) ∧
      (γ : ℝ) * (∑ k, x i k * x j k - (vs.getD (c i j) 0 : ℚ)) ^ 2 ≤ pen vs (∑ k, x i k * x j k) ∧
      |(P.S : ℝ) * ∑ k, x i k * x j k - ((nth P.V (c i j) : ℤ) : ℝ)| ≤ ((nth P.r (c i j) : ℤ) : ℝ) := by
    intro i j hij
    obtain ⟨t1, t2⟩ := abs_le.1 (ip_abs_le hx i j)
    obtain ⟨b, hb, -, m1, m2, m3⟩ := k2 (∑ k, x i k * x j k) (by push_cast; exact t1) t2 (hne i j hij)
    have ex : ∃ b < vs.length, |∑ k, x i k * x j k - (vs.getD b 0 : ℚ)| ≤ (ρ.getD b 0 : ℚ) ∧
        (γ : ℝ) * (∑ k, x i k * x j k - (vs.getD b 0 : ℚ)) ^ 2 ≤ pen vs (∑ k, x i k * x j k) ∧
        |(P.S : ℝ) * ∑ k, x i k * x j k - ((nth P.V b : ℤ) : ℝ)| ≤ ((nth P.r b : ℤ) : ℝ) := ⟨b, hb, m1, m2, m3⟩
    have e : c i j = ex.choose := dif_pos ex
    rw [e]
    exact ex.choose_spec
  have hcol : Colouring P x c := {
    hN := hN
    unit := fun i => ip_self hx i
    symm := fun i j => by simp only [c, ip_symm x i j]
    lt := fun i j hij => by rw [hV]; exact (hc i j hij).1
    near := fun i j hij => (hc i j hij).2.2.2 }
  -- a point with three neighbours of the colour `a`
  simp only [chebOk, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨n1, n2, n3, n4, n4', n5⟩, n6⟩ := h2
  have hm : 0 < vs.length := by
    by_contra h0
    obtain rfl : vs = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : cs = [] := List.length_eq_zero_iff.1 (by simp only [List.length_nil] at k1; omega)
    simp [cellsOk] at h1
    norm_num at h1
  obtain ⟨b, hb, x0, x1, x2, x3, d01, d02, d03, d12, d13, d23, c1, c2, c3⟩ := exists_three hx hN0 c a a' n1 n2 n3 (g := g)
    (δ := δ) (δ' := δ') (by exact_mod_cast n4) (by exact_mod_cast n4') (fun i j hij => by
      obtain ⟨b1, b2, -, -⟩ := hc i j hij
      have h4 := allBelow_of n6 b1
      simp only [decide_eq_true_eq] at h4
      obtain ⟨h5, h6⟩ := h4
      refine (cheb_close n1 n2 n3 (ip_abs_le hx i j) (v := (vs.getD (c i j) 0 : ℚ)) (by exact_mod_cast h5) b2).trans ?_
      rw [← chebQ_cast]
      have hi : ∀ (p : Prop) [Decidable p] (q : ℚ), (((if p then q else 0 : ℚ)) : ℝ) = if p then (q : ℝ) else 0 := by
        intro p _ q
        split <;> simp
      have h7 := (Rat.cast_le (K := ℝ)).2 h6
      rw [Rat.cast_add (g + _), Rat.cast_add g, hi, hi] at h7
      refine le_trans (le_of_eq ?_) h7
      push_cast
      ring) (by
      have h4 : ((chebQ α 1 + (N - 1) * g + 2 * δ + 2 * δ' : ℚ) : ℝ) < 0 := by exact_mod_cast n5
      push_cast at h4
      rw [chebQ_cast] at h4
      push_cast at h4
      exact h4)
  have h3b : ∀ c12 < P.V.length, ∃ l, checkAll P b c12 l = true := by
    rcases hb with rfl | rfl
    · exact h3
    · exact h3'
  obtain ⟨σ, hσ, hm'⟩ := found_of hS hcol (by omega) h3b d01 d02 d03 d12 d13 d23 c1 c2 c3
  -- the relabelling
  let e : Equiv.Perm (Fin N) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have hπ : ∀ i j : Fin N, i ≠ j → c (e.symm i) (e.symm j) = modelCol P i j := fun i j hij => by
    rw [hm' (e.symm i) (e.symm j) fun h => hij (e.symm.injective h)]
    have q : ∀ i, σ (e.symm i) = i := fun i => e.apply_symm_apply i
    rw [q, q]
  refine ⟨e.symm, fun i j hij => ?_, ?_⟩
  · have := hc _ _ fun h => hij (e.symm.injective h)
    rw [hπ i j hij] at this
    exact ⟨this.1, this.2.1⟩
  · have s1 : ∑ i, ∑ j, (if i = j then 0 else pen vs (∑ k, x i k * x j k)) ≤ 2 * ω := by
      have := Local.sum_pairs (fun i j => if i = j then 0 else pen vs (∑ k, x i k * x j k)) (fun i j => by
        by_cases h : i = j
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h), hs]) (fun i => if_pos rfl)
      rw [this]
      have h4 : ∑ i, ∑ j with i < j, (if i = j then 0 else pen vs (∑ k, x i k * x j k))
          = ∑ i, ∑ j with i < j, pen vs (∑ k, x i k * x j k) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j hj => if_neg (mem_filter.1 hj).2.ne
      rw [h4]
      linarith
    refine le_trans ?_ s1
    rw [mul_sum, ← e.symm.sum_comp (fun i => ∑ j, if i = j then 0 else pen vs (∑ k, x i k * x j k))]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← e.symm.sum_comp (fun j => if e.symm i = j then 0 else pen vs (∑ k, x (e.symm i) k * x j k))]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (by rw [hij]), mul_zero]
    · have hij' : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      rw [if_neg hij, if_neg hij']
      have := (hc _ _ hij').2.2.1
      rw [hπ i j hij] at this
      exact this

end

end HE
