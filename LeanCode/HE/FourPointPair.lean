module

public import HE.FourPointSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic

/-!
# The kernels around a pair are positive

For two points `x, y` of the unit sphere of `ℝ⁴` the parts of the other points orthogonal to `x` and `y` lie in a plane. If the
plane is identified with `ℂ`, the numbers `cₘ` of the certificate are the real parts of `ζᵐ ζ'ᵐ` (the second factor conjugate),
hence `∑ cₘ u u' ≥ 0`.
-/

@[expose] public section

namespace HE.FP

open Finset

/-! ## The Chebyshev kernel in the plane -/

theorem cheb_eq (z w : ℂ) (n : ℕ) :
    (cheb (z * star w).re ((z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) n).1 = ((z * star w) ^ n).re ∧
    (cheb (z * star w).re ((z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) n).2 = ((z * star w) ^ (n + 1)).re := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [cheb, ih.1, ih.2, pow_succ (z * star w) (n + 1), pow_succ (z * star w) n]
    generalize (z * star w) ^ n = a
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    push_cast
    ring

theorem cheb_diag (r : ℝ) (n : ℕ) : (cheb r (r * r) n).1 = pw r n ∧ (cheb r (r * r) n).2 = pw r (n + 1) := by
  induction n with
  | zero => simp [cheb, pw]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [cheb, ih.1, ih.2]
    simp only [pw]
    push_cast
    ring

/-- The kernel is positive if the numbers `c` and `r` are inner products of vectors of a plane. -/
theorem cheb_nonneg {ι : Type} (s : Finset ι) (p q u : ι → ℝ) (m : ℕ) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s,
      (cheb (p k * p l + q k * q l) ((p k ^ 2 + q k ^ 2) * (p l ^ 2 + q l ^ 2)) m).1 * (u k * u l) := by
  have h : ∀ k l, (cheb (p k * p l + q k * q l) ((p k ^ 2 + q k ^ 2) * (p l ^ 2 + q l ^ 2)) m).1
      = ((⟨p k, q k⟩ : ℂ) ^ m * star ((⟨p l, q l⟩ : ℂ) ^ m)).re := by
    intro k l
    rw [star_pow, ← mul_pow, ← (cheb_eq ⟨p k, q k⟩ ⟨p l, q l⟩ m).1]
    congr 2
    simp [Complex.mul_re]
  have : ∑ k ∈ s, ∑ l ∈ s, (cheb (p k * p l + q k * q l) ((p k ^ 2 + q k ^ 2) * (p l ^ 2 + q l ^ 2)) m).1 * (u k * u l)
      = ((∑ k ∈ s, (u k : ℂ) * (⟨p k, q k⟩ : ℂ) ^ m) * star (∑ k ∈ s, (u k : ℂ) * (⟨p k, q k⟩ : ℂ) ^ m)).re := by
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [h]
    generalize (⟨p k, q k⟩ : ℂ) ^ m = a
    generalize (⟨p l, q l⟩ : ℂ) ^ m = b
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [this, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-! ## The plane orthogonal to two points -/

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The numbers `c` for the points orthogonal to `x` and `y` are the inner products of vectors of a plane. -/
theorem exists_plane (x y : E4) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {ι : Type} (z : ι → E4) :
    ∃ p q : ι → ℝ, ∀ k l, cc (inner ℝ x y) (inner ℝ x (z k)) (inner ℝ x (z l)) (inner ℝ y (z k)) (inner ℝ y (z l)) (inner ℝ (z k) (z l))
      = p k * p l + q k * q l := by
  have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : inner ℝ y y = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  set s : ℝ := inner ℝ x y with hs
  have hyx : inner ℝ y x = s := real_inner_comm _ _
  by_cases h1 : s = 1
  · have : x = y := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hx hy).1 h1
    refine ⟨fun _ => 0, fun _ => 0, fun k l => ?_⟩
    rw [h1, this]; unfold cc; push_cast; ring
  by_cases h2 : s = -1
  · have : x = -y := (inner_eq_neg_one_iff_of_norm_eq_one hx hy).1 h2
    refine ⟨fun _ => 0, fun _ => 0, fun k l => ?_⟩
    rw [h2, this, inner_neg_left, inner_neg_left]; unfold cc; push_cast; ring
  have hs1 : 0 < 1 - s ^ 2 := by
    have := abs_real_inner_le_norm x y
    rw [hx, hy, one_mul, ← hs, abs_le] at this
    have a : s < 1 := lt_of_le_of_ne this.2 h1
    have b : -1 < s := lt_of_le_of_ne this.1 (Ne.symm h2)
    nlinarith
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e1 : a + b * s = 0 := by
      have := congrArg (fun v => inner ℝ x v) hab
      simpa [inner_add_right, inner_smul_right, hx, ← hs] using this
    have e2 : a * s + b = 0 := by
      have := congrArg (fun v => inner ℝ y v) hab
      simpa [inner_add_right, inner_smul_right, hy, hyx] using this
    have hb : b * (1 - s ^ 2) = 0 := by linear_combination e2 - s * e1
    have hb' : b = 0 := (mul_eq_zero.1 hb).resolve_right hs1.ne'
    exact ⟨by rw [hb'] at e1; linarith, hb'⟩
  let W : Submodule ℝ E4 := (Submodule.span ℝ (Set.range ![x, y]))ᗮ
  have hW : Module.finrank ℝ W = 2 := by
    have a := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ![x, y]))
    rw [finrank_span_eq_card hli, finrank_euclideanSpace] at a
    simp only [Fintype.card_fin] at a
    change 2 + Module.finrank ℝ W = 4 at a
    omega
  let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let v : ι → E4 := fun k => (1 - s ^ 2) • z k - (inner ℝ x (z k) - s * inner ℝ y (z k)) • x - (inner ℝ y (z k) - s * inner ℝ x (z k)) • y
  have hv : ∀ k, v k ∈ W := by
    intro k
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      fin_cases i
      · simp only [v, Fin.zero_eta, Matrix.cons_val_zero, inner_sub_right, inner_smul_right, hxx, ← hs]; ring
      · simp only [v, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, inner_sub_right, inner_smul_right, hyy, hyx]; ring
    | zero => simp
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]
  have hvv : ∀ k l, inner ℝ (v k) (v l) = (1 - s ^ 2) *
      cc s (inner ℝ x (z k)) (inner ℝ x (z l)) (inner ℝ y (z k)) (inner ℝ y (z l)) (inner ℝ (z k) (z l)) := by
    intro k l
    simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hyy, hyx, ← hs, conj_trivial,
      real_inner_comm x (z k), real_inner_comm y (z k)]
    unfold cc
    push_cast
    ring
  have hb : ∀ k l, inner ℝ (v k) (v l) = b.repr ⟨v k, hv k⟩ 0 * b.repr ⟨v l, hv l⟩ 0 + b.repr ⟨v k, hv k⟩ 1 * b.repr ⟨v l, hv l⟩ 1 := by
    intro k l
    have : inner ℝ (v k) (v l) = inner ℝ (⟨v k, hv k⟩ : W) ⟨v l, hv l⟩ := rfl
    rw [this, ← b.repr.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hr : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs1).ne'
  refine ⟨fun k => b.repr ⟨v k, hv k⟩ 0 / Real.sqrt (1 - s ^ 2), fun k => b.repr ⟨v k, hv k⟩ 1 / Real.sqrt (1 - s ^ 2), fun k l => ?_⟩
  have e := hvv k l
  rw [hb k l] at e
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, Real.mul_self_sqrt hs1.le, e, mul_div_cancel_left₀ _ hs1.ne']

/-! ## The sum over four points -/

theorem wt_nonneg {s : ℝ} (h₁ : -1 ≤ s) (h₂ : s ≤ 1) : ∀ n, 0 ≤ wt s n
  | 0 => by simp [wt]
  | 1 => by simp only [wt]; push_cast; nlinarith
  | 2 => by simp only [wt]; push_cast; linarith
  | _ + 3 => by simp only [wt]; push_cast; linarith

/-- A positive kernel times a sum of squares is positive. -/
theorem bil_nonneg {ι : Type} (s : Finset ι) (C : ι → ι → ℝ) (hC : ∀ u : ι → ℝ, 0 ≤ ∑ k ∈ s, ∑ l ∈ s, C k l * (u k * u l))
    (w : ℕ) (off : ℤ) : ∀ (Ps : List ℕ) (F : ι → List ℝ), 0 ≤ ∑ k ∈ s, ∑ l ∈ s, C k l * bil w off (F k) (F l) Ps
  | [], F => by simp [bil]
  | P :: Ps, F => by
    simp only [bil, mul_add, sum_add_distrib]
    exact add_nonneg (hC fun k => lcd w off (F k) P) (bil_nonneg s C hC w off Ps fun k => (F k).tail)

variable {N : ℕ}

/-- The sum of the kernels around a pair over all choices of four points is nonnegative. -/
theorem Q4_pair (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1) (B : PB) :
    0 ≤ Q4 (fun i j => inner ℝ (x i) (x j)) (pairP N B) := by
  rw [Q4_eq]
  refine sum_nonneg fun i _ => sum_nonneg fun j hj => ?_
  rw [mem_filter] at hj
  obtain ⟨p, q, hpq⟩ := exists_plane (x i) (x j) (hx i) (hx j) x
  set s : ℝ := inner ℝ (x i) (x j) with hs
  let F : Fin N → List ℝ := fun k => B.fn.map (pfn B.eps s (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)))
  let C : Fin N → Fin N → ℝ := fun k l => (cheb (p k * p l + q k * q l) ((p k ^ 2 + q k ^ 2) * (p l ^ 2 + q l ^ 2)) B.m).1
  let A : Fin N → Fin N → ℝ := fun k l => C k l * bil B.w (ofs B.w) (F k) (F l) B.cols
  have hrr : ∀ k, rr s (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)) = p k ^ 2 + q k ^ 2 := by
    intro k
    have e := hpq k k
    rw [real_inner_self_eq_norm_sq (x k), hx k] at e
    have : p k ^ 2 + q k ^ 2 = p k * p k + q k * q k := by ring
    rw [this, ← e]
    unfold rr cc
    push_cast
    ring
  have key : ∀ k l, pairP N B (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l)) = wt s B.wt * ((N - 3 : ℕ) * A k l + A k k) := by
    intro k l
    have e : pw (p k ^ 2 + q k ^ 2) B.m = C k k := by
      have : p k * p k + q k * q k = p k ^ 2 + q k ^ 2 := by ring
      simp only [C, this]
      exact (cheb_diag _ _).1.symm
    change wt s B.wt * (_ * (cheb (cc s _ _ _ _ _) (rr s (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)) * rr s (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))) B.m).1
      * _ + pw (rr s (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k))) B.m * _) = _
    rw [hrr k, hrr l, e]
    have := hpq k l
    simp only [tb, tup]
    rw [this]
    push_cast
    simp only [A, C, F]
    ring
  have hsum : ∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, pairP N B (tb (fun i j => inner ℝ (x i) (x j)) (tup i j k l))
      = wt s B.wt * ((N - 3 : ℕ) * ∑ k ∈ out i j, ∑ l ∈ out i j, A k l) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_congr rfl fun l _ => key k l, ← mul_sum, sum_add_distrib, sum_const, card_out_erase hj.2 hk, ← add_sum_erase _ _ hk,
      ← mul_sum, nsmul_eq_mul]
    ring
  rw [hsum]
  have hs1 := abs_real_inner_le_norm (x i) (x j)
  rw [hx, hx, one_mul, ← hs, abs_le] at hs1
  exact mul_nonneg (wt_nonneg hs1.1 hs1.2 _) (mul_nonneg (Nat.cast_nonneg _)
    (bil_nonneg _ C (fun u => cheb_nonneg _ p q u B.m) _ _ _ F))

end HE.FP
