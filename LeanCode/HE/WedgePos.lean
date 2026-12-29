module

public import HE.WedgeQuat
public import HE.WedgeAlg
public import HE.WedgeRel

/-!
# The kernels of the wedge blocks are positive

`pr g h = Lg (ḡ h)` is a positive semidefinite form on the polynomials in two complex variables. The kernel `wK` is a sum of values of this form
on functions of the two pairs. `wK_nonneg`: the sum over all pairs of pairs is nonnegative.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

abbrev C2 := MvPolynomial (Fin 2) ℂ

/-- The polynomial in the variables, and the conjugate polynomial. -/
noncomputable def i1 : C2 →+* C4 := (rename ![0, 1] : C2 →ₐ[ℂ] C4)
noncomputable def i2 : C2 →+* C4 := ((rename ![2, 3] : C2 →ₐ[ℂ] C4) : C2 →+* C4).comp (map (starRingEnd ℂ))

/-- The form. -/
noncomputable def pr (g h : C2) : ℂ := Lg (i2 g * i1 h)

theorem i1_C (c : ℂ) : i1 (C c) = C c := by simp [i1]
theorem i2_C (c : ℂ) : i2 (C c) = C (star c) := by simp [i2]
theorem i1_X0 : i1 (X 0) = X 0 := by simp [i1]
theorem i1_X1 : i1 (X 1) = X 1 := by simp [i1]
theorem i2_X0 : i2 (X 0) = X 2 := by simp [i2]
theorem i2_X1 : i2 (X 1) = X 3 := by simp [i2]

theorem pr_add (g h k : C2) : pr g (h + k) = pr g h + pr g k := by
  unfold pr; rw [map_add, mul_add, map_add]
theorem pr_add_left (g h k : C2) : pr (g + h) k = pr g k + pr h k := by
  unfold pr; rw [map_add, add_mul, map_add]
theorem pr_C (c : ℂ) (g h : C2) : pr g (C c * h) = c * pr g h := by
  unfold pr; rw [map_mul i1, i1_C, ← Lg_C_mul]; congr 1; ring
theorem pr_C_left (c : ℂ) (g h : C2) : pr (C c * g) h = star c * pr g h := by
  unfold pr; rw [map_mul i2, i2_C, ← Lg_C_mul]; congr 1; ring

theorem pr_sum {ι : Type} (s : Finset ι) (g : C2) (f : ι → C2) : pr g (∑ i ∈ s, f i) = ∑ i ∈ s, pr g (f i) := by
  unfold pr; rw [map_sum, mul_sum, map_sum]
theorem pr_sum_left {ι : Type} (s : Finset ι) (g : C2) (f : ι → C2) : pr (∑ i ∈ s, f i) g = ∑ i ∈ s, pr (f i) g := by
  unfold pr; rw [map_sum, sum_mul, map_sum]

theorem pr_mono (α β : Fin 2 →₀ ℕ) (c d : ℂ) : pr (monomial α c) (monomial β d)
    = if α = β then star c * d * ((α 0).factorial * (α 1).factorial : ℕ) else 0 := by
  have h1 : i1 (monomial β d) = monomial (Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1)) d := by
    have : i1 (monomial β d) = C d * (X 0 ^ β 0 * X 1 ^ β 1) := by
      rw [monomial_eq, map_mul, i1_C, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two, map_mul, map_pow, map_pow, i1_X0, i1_X1]
    rw [this, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one, mul_one]
  have h2 : i2 (monomial α c) = monomial (Finsupp.single 2 (α 0) + Finsupp.single 3 (α 1)) (star c) := by
    have : i2 (monomial α c) = C (star c) * (X 2 ^ α 0 * X 3 ^ α 1) := by
      rw [monomial_eq, map_mul, i2_C, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two, map_mul, map_pow, map_pow, i2_X0, i2_X1]
    rw [this, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one, mul_one]
  rw [pr, h1, h2, monomial_mul, Lg_mono, wg]
  have e0 : (Finsupp.single 2 (α 0) + Finsupp.single 3 (α 1) + (Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1)) : Fin 4 →₀ ℕ) 0 = β 0 := by simp
  have e1 : (Finsupp.single 2 (α 0) + Finsupp.single 3 (α 1) + (Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1)) : Fin 4 →₀ ℕ) 1 = β 1 := by simp
  have e2 : (Finsupp.single 2 (α 0) + Finsupp.single 3 (α 1) + (Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1)) : Fin 4 →₀ ℕ) 2 = α 0 := by simp
  have e3 : (Finsupp.single 2 (α 0) + Finsupp.single 3 (α 1) + (Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1)) : Fin 4 →₀ ℕ) 3 = α 1 := by simp
  rw [e0, e1, e2, e3]
  by_cases h : α = β
  · subst h
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
  · rw [if_neg h, if_neg, mul_zero]
    rintro ⟨a, b⟩
    refine h ?_
    ext i
    fin_cases i
    · exact a.symm
    · exact b.symm

/-- The form is positive semidefinite. -/
theorem pr_nonneg (g : C2) : ∃ x : ℝ, 0 ≤ x ∧ pr g g = x := by
  refine ⟨∑ α ∈ g.support, ‖coeff α g‖ ^ 2 * ((α 0).factorial * (α 1).factorial : ℕ), sum_nonneg fun _ _ => by positivity, ?_⟩
  conv_lhs => rw [g.as_sum]
  rw [pr_sum_left, Complex.ofReal_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [pr_sum, sum_eq_single α]
  · rw [pr_mono, if_pos rfl]
    have : star (coeff α g) * coeff α g = ((‖coeff α g‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [this]
    push_cast
    ring
  · intro β _ h
    rw [pr_mono, if_neg h.symm]
  · exact fun h => absurd hα h

/-! ## The functions of a pair -/

/-- The two components of `y w`. -/
noncomputable def c0 (y : Fin 4 → ℝ) : C2 := C (m00 y) * X 0 + C (m01 y) * X 1
noncomputable def c1 (y : Fin 4 → ℝ) : C2 := C (m10 y) * X 0 + C (m11 y) * X 1

/-- The function of a pair. -/
noncomputable def ftr (n m r a : ℕ) (y z : Fin 4 → ℝ) : C2 := (c0 y * c1 z - c1 y * c0 z) ^ m * ca n r a (c0 y) (c1 y) (c0 z) (c1 z)

theorem hf_eq (y u : Fin 4 → ℝ) : qf (a00 y u) (a01 y u) (a10 y u) (a11 y u) = i2 (c0 y) * i1 (c0 u) + i2 (c1 y) * i1 (c1 u) := by
  simp only [c0, c1, map_add, map_mul, i1_C, i2_C, i1_X0, i1_X1, i2_X0, i2_X1, qf, a00, a01, a10, a11]
  ring

/-- The kernel for one orientation. -/
noncomputable def wP (n m a b : ℕ) (y z u v : Fin 4 → ℝ) : ℂ :=
  ∑ r ∈ range (n + 1), (n.choose r : ℂ) * pr (ftr n m r a y z) (ftr n m r b u v)

theorem wP_eq (n m a b : ℕ) (y z u v : Fin 4 → ℝ) : wP n m a b y z u v
    = Lg (((Zq y z u v).H 0 * (Zq y z u v).H 3 - (Zq y z u v).H 1 * (Zq y z u v).H 2) ^ m
        * bf n a b ((Zq y z u v).H 0) ((Zq y z u v).H 1) ((Zq y z u v).H 2) ((Zq y z u v).H 3)) := by
  have e0 : (Zq y z u v).H 0 = i2 (c0 y) * i1 (c0 u) + i2 (c1 y) * i1 (c1 u) := hf_eq y u
  have e1 : (Zq y z u v).H 1 = i2 (c0 y) * i1 (c0 v) + i2 (c1 y) * i1 (c1 v) := hf_eq y v
  have e2 : (Zq y z u v).H 2 = i2 (c0 z) * i1 (c0 u) + i2 (c1 z) * i1 (c1 u) := hf_eq z u
  have e3 : (Zq y z u v).H 3 = i2 (c0 z) * i1 (c0 v) + i2 (c1 z) * i1 (c1 v) := hf_eq z v
  rw [e0, e1, e2, e3, bf_split, mul_sum, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [pr, ftr, ftr, map_mul i2, map_mul i1, ca_map, ca_map, ← map_natCast (C : ℂ →+* C4), ← Lg_C_mul]
  congr 1
  have h : (i2 (c0 y) * i1 (c0 u) + i2 (c1 y) * i1 (c1 u)) * (i2 (c0 z) * i1 (c0 v) + i2 (c1 z) * i1 (c1 v))
      - (i2 (c0 y) * i1 (c0 v) + i2 (c1 y) * i1 (c1 v)) * (i2 (c0 z) * i1 (c0 u) + i2 (c1 z) * i1 (c1 u))
      = i2 (c0 y * c1 z - c1 y * c0 z) * i1 (c0 u * c1 v - c1 u * c0 v) := by
    simp only [map_sub, map_mul]
    ring
  rw [h, mul_pow, map_pow, map_pow]
  ring

/-- The sum with the numbers `V_β`, read as `r + s e`. -/
noncomputable def wE (n m a b : ℕ) (w : Wd ℂ) (e : ℂ) : ℂ :=
  sumA ((List.range (n + 1)).map fun i => sumA ((List.range (m + 1)).map fun j => ((wcf n m a b i j : ℤ) : ℂ) *
    (((wV w (n + 2 * m)).1 (n + i - (a + b) + (m - j)) (b - i + j) (a - i + j) (i + (m - j))).1
      + e * ((wV w (n + 2 * m)).1 (n + i - (a + b) + (m - j)) (b - i + j) (a - i + j) (i + (m - j))).2)))

theorem wE_fits {Z : Mats} {w : Wd ℂ} {e : ℂ} (h : Z.Fits w e) (n m a b : ℕ) :
    wE n m a b w e = Lg ((Z.H 0 * Z.H 3 - Z.H 1 * Z.H 2) ^ m * bf n a b (Z.H 0) (Z.H 1) (Z.H 2) (Z.H 3)) :=
  wcf_sum (Lg : C4 →ₗ[ℂ] ℂ).toAddMonoidHom (fun z x => by
      have := Lg_C_mul (z : ℂ) x
      rw [map_intCast] at this
      exact this) n m a b _ _ _ _
    (fun x0 x1 x2 x3 => ((wV w (n + 2 * m)).1 x0 x1 x2 x3).1 + e * ((wV w (n + 2 * m)).1 x0 x1 x2 x3).2)
    fun x0 x1 x2 x3 hx => by
      have := h.val x0 x1 x2 x3
      rw [hx] at this
      exact this

theorem wE_add (n m a b : ℕ) (w : Wd ℂ) (e : ℂ) (t : Tb ℂ) (ht : wd t = w) : wE n m a b w e + wE n m a b w (-e) = 2 * wX n m a b t := by
  unfold wE wX
  rw [ht]
  simp only [sumA_range]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The reflection. -/
def rfl4 (y : Fin 4 → ℝ) : Fin 4 → ℝ := ![y 0, y 1, y 2, -y 3]

theorem ipr_rfl (y z : Fin 4 → ℝ) : ipr (rfl4 y) (rfl4 z) = ipr y z := by
  simp [ipr, rfl4, Fin.sum_univ_four]

theorem dd_rfl (y z u v : Fin 4 → ℝ) : dd (rfl4 y) (rfl4 z) (rfl4 u) (rfl4 v) = -dd y z u v := by
  simp only [dd, rfl4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem gt_rfl (y z u v : Fin 4 → ℝ) : gtc (rfl4 y) (rfl4 z) (rfl4 u) (rfl4 v) = gtc y z u v := by
  funext i j
  unfold gtc gt
  congr 1
  fin_cases i <;> fin_cases j <;> exact ipr_rfl _ _

/-- The value of the kernel. -/
theorem wX_val {y z u v : Fin 4 → ℝ} (hy : ipr y y = 1) (hz : ipr z z = 1) (hu : ipr u u = 1) (hv : ipr v v = 1) (n m a b : ℕ) :
    2 * ((wX n m a b (gt y z u v) : ℝ) : ℂ) = wP n m a b y z u v + wP n m a b (rfl4 y) (rfl4 z) (rfl4 u) (rfl4 v) := by
  have h1 : ((wX n m a b (gt y z u v) : ℝ) : ℂ) = wX n m a b (gtc y z u v) :=
    (Rl.ofHom Complex.ofRealHom).wX (t := gt y z u v) (t' := gtc y z u v) (fun _ _ => rfl) n m a b
  have h2 := fits (y := rfl4 y) (z := rfl4 z) (u := rfl4 u) (v := rfl4 v) (by rw [ipr_rfl, hy]) (by rw [ipr_rfl, hz]) (by rw [ipr_rfl, hu])
    (by rw [ipr_rfl, hv])
  rw [dd_rfl, gt_rfl, Complex.ofReal_neg] at h2
  rw [h1, ← wE_add n m a b _ (-(dd y z u v : ℝ)) _ rfl, wE_fits (fits hy hz hu hv), wE_fits h2, ← wP_eq, ← wP_eq]

/-! ## The sum over all pairs of pairs -/

/-- The function of a pair, for both orders of the points. -/
noncomputable def fts (n m r a : ℕ) (y z : Fin 4 → ℝ) : C2 := ftr n m r a y z + ftr n m r a z y

theorem gt_act (y z u v : Fin 4 → ℝ) : act (gt y z u v) (mk4 1 0 2 3) = gt z y u v ∧ act (gt y z u v) (mk4 0 1 3 2) = gt y z v u ∧
    act (gt y z u v) (mk4 1 0 3 2) = gt z y v u := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem wK_val {y z u v : Fin 4 → ℝ} (hy : ipr y y = 1) (hz : ipr z z = 1) (hu : ipr u u = 1) (hv : ipr v v = 1) (n m a b : ℕ) :
    2 * ((wK n m a b (gt y z u v) : ℝ) : ℂ) = ∑ r ∈ range (n + 1), (n.choose r : ℂ) * (pr (fts n m r a y z) (fts n m r b u v)
      + pr (fts n m r a (rfl4 y) (rfl4 z)) (fts n m r b (rfl4 u) (rfl4 v))) := by
  obtain ⟨e1, e2, e3⟩ := gt_act y z u v
  have h : 2 * ((wK n m a b (gt y z u v) : ℝ) : ℂ) = 2 * ((wX n m a b (gt y z u v) : ℝ) : ℂ) + 2 * ((wX n m a b (gt z y u v) : ℝ) : ℂ)
      + (2 * ((wX n m a b (gt y z v u) : ℝ) : ℂ) + 2 * ((wX n m a b (gt z y v u) : ℝ) : ℂ)) := by
    rw [wK, e1, e2, e3]
    push_cast
    ring
  rw [h, wX_val hy hz hu hv, wX_val hz hy hu hv, wX_val hy hz hv hu, wX_val hz hy hv hu]
  unfold wP
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold fts
  simp only [pr_add, pr_add_left]
  ring

/-- **The kernels of the wedge blocks are positive.** -/
theorem wK_nonneg {ι : Type} (s : Finset ι) (y z : ι → Fin 4 → ℝ) (hy : ∀ k, ∑ r, y k r ^ 2 = 1) (hz : ∀ k, ∑ r, z k r ^ 2 = 1) (n m p : ℕ)
    (d : ι → ℕ → ℝ) : 0 ≤ ∑ P ∈ s, ∑ R ∈ s, ∑ a ∈ range p, ∑ b ∈ range p, d P a * d R b * wK n m a b (gt (y P) (z P) (y R) (z R)) := by
  have hy' : ∀ k, ipr (y k) (y k) = 1 := fun k => by rw [← hy k]; exact sum_congr rfl fun _ _ => (sq _).symm
  have hz' : ∀ k, ipr (z k) (z k) = 1 := fun k => by rw [← hz k]; exact sum_congr rfl fun _ _ => (sq _).symm
  let g1 : ℕ → C2 := fun r => ∑ P ∈ s, ∑ a ∈ range p, C ((d P a : ℝ) : ℂ) * fts n m r a (y P) (z P)
  let g2 : ℕ → C2 := fun r => ∑ P ∈ s, ∑ a ∈ range p, C ((d P a : ℝ) : ℂ) * fts n m r a (rfl4 (y P)) (rfl4 (z P))
  have hg : ∀ F : ι → ℕ → C2, pr (∑ P ∈ s, ∑ a ∈ range p, C ((d P a : ℝ) : ℂ) * F P a) (∑ P ∈ s, ∑ a ∈ range p, C ((d P a : ℝ) : ℂ) * F P a)
      = ∑ P ∈ s, ∑ R ∈ s, ∑ a ∈ range p, ∑ b ∈ range p, ((d P a : ℝ) : ℂ) * (d R b : ℝ) * pr (F P a) (F R b) := by
    intro F
    rw [pr_sum_left]
    refine sum_congr rfl fun P _ => ?_
    rw [pr_sum]
    refine sum_congr rfl fun R _ => ?_
    rw [pr_sum_left]
    refine sum_congr rfl fun a _ => ?_
    rw [pr_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [pr_C, pr_C_left, Complex.star_def, Complex.conj_ofReal]
    ring
  have h : ((2 * ∑ P ∈ s, ∑ R ∈ s, ∑ a ∈ range p, ∑ b ∈ range p, d P a * d R b * wK n m a b (gt (y P) (z P) (y R) (z R)) : ℝ) : ℂ)
      = ∑ r ∈ range (n + 1), (n.choose r : ℂ) * (pr (g1 r) (g1 r) + pr (g2 r) (g2 r)) := by
    have hr : ∀ r, pr (g1 r) (g1 r) + pr (g2 r) (g2 r) = ∑ P ∈ s, ∑ R ∈ s, ∑ a ∈ range p, ∑ b ∈ range p,
        (((d P a : ℝ) : ℂ) * (d R b : ℝ) * pr (fts n m r a (y P) (z P)) (fts n m r b (y R) (z R))
          + ((d P a : ℝ) : ℂ) * (d R b : ℝ) * pr (fts n m r a (rfl4 (y P)) (rfl4 (z P))) (fts n m r b (rfl4 (y R)) (rfl4 (z R)))) := by
      intro r
      simp only [sum_add_distrib]
      exact congrArg₂ (· + ·) (hg fun P a => fts n m r a (y P) (z P)) (hg fun P a => fts n m r a (rfl4 (y P)) (rfl4 (z P)))
    simp only [hr]
    push_cast
    simp only [mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun R _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have := wK_val (hy' P) (hz' P) (hy' R) (hz' R) n m a b
    rw [show (2 : ℂ) * (((d P a : ℝ) : ℂ) * (d R b : ℝ) * (wK n m a b (gt (y P) (z P) (y R) (z R)) : ℝ))
      = ((d P a : ℝ) : ℂ) * (d R b : ℝ) * (2 * (wK n m a b (gt (y P) (z P) (y R) (z R)) : ℝ)) by ring, this, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    ring
  have h' : ∀ r, ∃ x : ℝ, 0 ≤ x ∧ (n.choose r : ℂ) * (pr (g1 r) (g1 r) + pr (g2 r) (g2 r)) = x := by
    intro r
    obtain ⟨x1, p1, q1⟩ := pr_nonneg (g1 r)
    obtain ⟨x2, p2, q2⟩ := pr_nonneg (g2 r)
    exact ⟨n.choose r * (x1 + x2), by positivity, by rw [q1, q2]; push_cast; rfl⟩
  choose x hx1 hx2 using h'
  rw [sum_congr rfl fun r _ => hx2 r, ← Complex.ofReal_sum] at h
  have h3 := Complex.ofReal_injective h
  have h4 := sum_nonneg fun r (_ : r ∈ range (n + 1)) => hx1 r
  linarith

end HE.FP
