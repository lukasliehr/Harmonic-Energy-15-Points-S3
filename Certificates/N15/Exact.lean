module

public import N15.Data

/-!
# Fifteen points: exact facts about the minimizer

The coordinates of `X15` are numbers `a + b √2 + c √3 + d √6` with rational coefficients. The inner products, the criticality, the
energy and the approximations are computed with these coefficients.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

/-! ## The numbers `a + b √2 + c √3 + d √6` -/

/-- The number `a + b √2 + c √3 + d √6`. -/
structure F4 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
deriving DecidableEq

namespace F4

noncomputable def ev (x : F4) : ℝ := x.a + x.b * √2 + x.c * √3 + x.d * (√2 * √3)

def ofQ (q : ℚ) : F4 := ⟨q, 0, 0, 0⟩
def neg (x : F4) : F4 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def add (x y : F4) : F4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def smul (q : ℚ) (x : F4) : F4 := ⟨q * x.a, q * x.b, q * x.c, q * x.d⟩
def mul (x y : F4) : F4 := ⟨x.a * y.a + 2 * (x.b * y.b) + 3 * (x.c * y.c) + 6 * (x.d * y.d),
  x.a * y.b + x.b * y.a + 3 * (x.c * y.d + x.d * y.c), x.a * y.c + x.c * y.a + 2 * (x.b * y.d + x.d * y.b),
  x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

theorem ev_ofQ (q : ℚ) : ev (ofQ q) = q := by simp [ev, ofQ]
theorem ev_neg (x : F4) : ev (neg x) = -ev x := by simp only [ev, neg]; push_cast; ring
theorem ev_add (x y : F4) : ev (add x y) = ev x + ev y := by simp only [ev, add]; push_cast; ring
theorem ev_smul (q : ℚ) (x : F4) : ev (smul q x) = q * ev x := by simp only [ev, smul]; push_cast; ring
theorem ev_mul (x y : F4) : ev (mul x y) = ev x * ev y := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [ev, mul]
  push_cast
  generalize √2 = r at h2 ⊢
  generalize √3 = s at h3 ⊢
  linear_combination (-(x.b * y.b : ℝ) - (x.b * y.d + x.d * y.b) * s - x.d * y.d * (s * s)) * h2
    + (-(x.c * y.c : ℝ) - (x.c * y.d + x.d * y.c) * r - 2 * x.d * y.d) * h3

/-- `∑_{i < n} f i` -/
def sum (f : ℕ → F4) : ℕ → F4
  | 0 => ofQ 0
  | n + 1 => add (sum f n) (f n)

theorem ev_sum (f : ℕ → F4) : ∀ n : ℕ, ev (sum f n) = ∑ i : Fin n, ev (f i)
  | 0 => by simp [sum, ev_ofQ]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    unfold sum
    rw [ev_add, ev_sum f n]
    rfl

/-- `√2`, `√3` and `√6` up to `2⁻⁹⁰`. -/
def r2 : ℚ := 1750711592962066872460373069 / 2 ^ 90
def r3 : ℚ := 2144175044766090587538837685 / 2 ^ 90
def r6 : ℚ := 3032321428410143519584340129 / 2 ^ 90

/-- The value of `x` is `q` up to `e`. -/
def near (x : F4) (q e : ℚ) : Bool :=
  decide (|x.a + x.b * r2 + x.c * r3 + x.d * r6 - q| + (|x.b| + |x.c| + |x.d|) / 2 ^ 80 ≤ e)

theorem sqrt_near (n : ℕ) (q : ℚ) (h0 : 1 ≤ q) (h1 : q ^ 2 ≤ n) (h2 : (n : ℚ) ≤ (q + 1 / 2 ^ 80) ^ 2) :
    |√(n : ℝ) - q| ≤ 1 / 2 ^ 80 := by
  have h0' : (1 : ℝ) ≤ q := by exact_mod_cast h0
  have h1' : (q : ℝ) ^ 2 ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ (q + 1 / 2 ^ 80) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at this
    exact this
  rw [abs_le]
  constructor
  · have := Real.le_sqrt_of_sq_le h1'
    have : (0 : ℝ) ≤ 1 / 2 ^ 80 := by positivity
    linarith
  · have := Real.sqrt_le_iff.2 ⟨by positivity, h2'⟩
    linarith

theorem near_sound {x : F4} {q e : ℚ} (h : near x q e = true) : |ev x - q| ≤ e := by
  simp only [near, decide_eq_true_eq] at h
  have h' : |(x.a : ℝ) + x.b * r2 + x.c * r3 + x.d * r6 - q| + (|(x.b : ℝ)| + |(x.c : ℝ)| + |(x.d : ℝ)|) / 2 ^ 80 ≤ e := by
    exact_mod_cast h
  have e2 : |√2 - (r2 : ℝ)| ≤ 1 / 2 ^ 80 := by
    have := sqrt_near 2 r2 (by norm_num [r2]) (by norm_num [r2]) (by norm_num [r2])
    simpa using this
  have e3 : |√3 - (r3 : ℝ)| ≤ 1 / 2 ^ 80 := by
    have := sqrt_near 3 r3 (by norm_num [r3]) (by norm_num [r3]) (by norm_num [r3])
    simpa using this
  have e6 : |√2 * √3 - (r6 : ℝ)| ≤ 1 / 2 ^ 80 := by
    have := sqrt_near 6 r6 (by norm_num [r6]) (by norm_num [r6]) (by norm_num [r6])
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num at this ⊢
    exact this
  have k : ev x - q = ((x.a : ℝ) + x.b * r2 + x.c * r3 + x.d * r6 - q) + x.b * (√2 - r2) + x.c * (√3 - r3)
      + x.d * (√2 * √3 - r6) := by
    unfold ev
    ring
  rw [k]
  have m2 := mul_le_mul_of_nonneg_left e2 (abs_nonneg (x.b : ℝ))
  have m3 := mul_le_mul_of_nonneg_left e3 (abs_nonneg (x.c : ℝ))
  have m6 := mul_le_mul_of_nonneg_left e6 (abs_nonneg (x.d : ℝ))
  rw [← abs_mul] at m2 m3 m6
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _).trans ?_
  linarith

end F4

open F4

/-! ## The coordinates -/

/-- The cosine and the sine of `2 π j / 3`. -/
def c3 (j : ℕ) : F4 := if j = 0 then ofQ 1 else ofQ (-1 / 2)
def s3 (j : ℕ) : F4 := if j = 0 then ofQ 0 else if j = 1 then ⟨0, 0, 1 / 2, 0⟩ else ⟨0, 0, -1 / 2, 0⟩
def hr : F4 := ⟨0, 1 / 2, 0, 0⟩

/-- One of four numbers. -/
def pick4 (x0 x1 x2 x3 : F4) (k : ℕ) : F4 := match k with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

/-- The coordinates of the fifteen points. -/
def T15 (n k : ℕ) : F4 :=
  if n < 3 then pick4 (F4.neg (c3 n)) (F4.neg (s3 n)) (ofQ 0) (ofQ 0) k
  else if n < 6 then pick4 (ofQ 0) (ofQ 0) (F4.neg (c3 (n - 3))) (F4.neg (s3 (n - 3))) k
  else pick4 (F4.mul hr (c3 ((n - 6) / 3))) (F4.mul hr (s3 ((n - 6) / 3))) (F4.mul hr (c3 ((n - 6) % 3))) (F4.mul hr (s3 ((n - 6) % 3))) k

theorem c3_eq {j : ℕ} (h : j < 3) : Real.cos (2 * Real.pi * j / 3) = ev (c3 j) := by
  have e1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  interval_cases j
  · simp [c3, ev_ofQ]
  · simp only [c3, one_ne_zero, if_false, ev_ofQ]
    push_cast
    rw [mul_one, e1]
  · simp only [c3, OfNat.ofNat_ne_zero, if_false, ev_ofQ]
    push_cast
    rw [show 2 * Real.pi * 2 / 3 = 2 * (2 * Real.pi / 3) by ring, Real.cos_two_mul, e1]
    norm_num

theorem s3_eq {j : ℕ} (h : j < 3) : Real.sin (2 * Real.pi * j / 3) = ev (s3 j) := by
  have e1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  interval_cases j
  · simp [s3, ev_ofQ]
  · simp only [s3, one_ne_zero, if_false, if_true, ev]
    push_cast
    rw [mul_one, e1]
    ring
  · simp only [s3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, ev]
    push_cast
    rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.sin_two_pi_sub, e1]
    ring

theorem hr_eq : 1 / √2 = ev hr := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  simp only [ev, hr]
  push_cast
  field_simp
  linarith

theorem X15_eq (n : Fin 15) (k : Fin 4) : X15 n k = ev (T15 n k) := by
  unfold X15 T15
  by_cases h1 : (n : ℕ) < 3
  · rw [if_pos h1, if_pos h1, c3_eq h1, s3_eq h1]
    fin_cases k <;> simp [pick4, ev_neg, ev_ofQ]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (n : ℕ) < 6
    · rw [if_pos h2, if_pos h2, c3_eq (j := n - 3) (by omega), s3_eq (j := n - 3) (by omega)]
      fin_cases k <;> simp [pick4, ev_neg, ev_ofQ]
    · rw [if_neg h2, if_neg h2, c3_eq (j := (n - 6) / 3) (by omega), s3_eq (j := (n - 6) / 3) (by omega),
        c3_eq (j := (n - 6) % 3) (by omega), s3_eq (j := (n - 6) % 3) (by omega), hr_eq]
      fin_cases k <;> simp [pick4, ev_mul]

/-! ## The same with integers -/

/-- The number `a + b √2 + c √3 + d √6` with integers. -/
structure Z4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Z4

def toF (x : Z4) : F4 := ⟨x.a, x.b, x.c, x.d⟩
noncomputable def ev (x : Z4) : ℝ := F4.ev x.toF
def mul (x y : Z4) : Z4 := ⟨x.a * y.a + 2 * (x.b * y.b) + 3 * (x.c * y.c) + 6 * (x.d * y.d),
  x.a * y.b + x.b * y.a + 3 * (x.c * y.d + x.d * y.c), x.a * y.c + x.c * y.a + 2 * (x.b * y.d + x.d * y.b),
  x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩
def add (x y : Z4) : Z4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def ofZ (q : ℤ) : Z4 := ⟨q, 0, 0, 0⟩

theorem ev_mul (x y : Z4) : ev (mul x y) = ev x * ev y := by
  unfold ev
  rw [← F4.ev_mul]
  congr 1
  simp only [toF, mul, F4.mul]
  push_cast
  rfl

theorem ev_add (x y : Z4) : ev (add x y) = ev x + ev y := by
  unfold ev
  rw [← F4.ev_add]
  congr 1
  simp only [toF, add, F4.add]
  push_cast
  rfl

theorem ev_ofZ (q : ℤ) : ev (ofZ q) = q := by simp [ev, F4.ev, toF, ofZ]

/-- `∑_{i < n} f i` -/
def sum (f : ℕ → Z4) : ℕ → Z4
  | 0 => ofZ 0
  | n + 1 => add (sum f n) (f n)

theorem ev_sum (f : ℕ → Z4) : ∀ n : ℕ, ev (sum f n) = ∑ i : Fin n, ev (f i)
  | 0 => by simp [sum, ev_ofZ]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    unfold sum
    rw [ev_add, ev_sum f n]
    rfl

def beq (x y : Z4) : Bool := decide (x.a = y.a) && decide (x.b = y.b) && decide (x.c = y.c) && decide (x.d = y.d)

theorem beq_iff {x y : Z4} (h : beq x y = true) : x = y := by
  simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases x
  cases y
  simp_all

end Z4

/-- The coordinates times `4`. -/
def tz15 : List (List Z4) := [[⟨-4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨2, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨2, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩],
  [⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 1⟩],
  [⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩],
  [⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 1⟩],
  [⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩],
  [⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 1⟩],
  [⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩]]

def nthZ : List Z4 → ℕ → Z4
  | [], _ => ⟨0, 0, 0, 0⟩
  | x :: _, 0 => x
  | _ :: l, k + 1 => nthZ l k

def entZ : List (List Z4) → ℕ → ℕ → Z4
  | [], _, _ => ⟨0, 0, 0, 0⟩
  | r :: _, 0, k => nthZ r k
  | _ :: l, i + 1, k => entZ l i k

theorem tz15_ok : allBelow (fun i => allBelow (fun k => decide (T15 i k = F4.smul (1 / 4) (entZ tz15 i k).toF)) 4) 15 = true := by
  decide +kernel

theorem X15_eqZ (n : Fin 15) (k : Fin 4) : X15 n k = 1 / 4 * (entZ tz15 n k).ev := by
  have h1 := allBelow_of tz15_ok n.2
  have h2 : T15 n k = F4.smul (1 / 4) (entZ tz15 n k).toF := of_decide_eq_true (allBelow_of h1 k.2)
  rw [X15_eq, h2, F4.ev_smul]
  push_cast
  rfl

/-! ## The values of the inner products, and the matrix `Ω` -/

/-- The inner product of the colour `c`, times `16`. -/
def val15 : List Z4 := [⟨0, -8, 0, 0⟩, ⟨-8, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨4, 0, 0, 0⟩, ⟨0, 4, 0, 0⟩]

/-- `1 / (2 (1 - t))` for the colour `c`, times `42`. -/
def inv15 : List Z4 := [⟨42, -21, 0, 0⟩, ⟨14, 0, 0, 0⟩, ⟨21, 0, 0, 0⟩, ⟨28, 0, 0, 0⟩, ⟨24, 6, 0, 0⟩]

/-- The entry of `Ω` for the colour `c`, times `882`. -/
def omZ15 : List Z4 := [⟨2646, -1764, 0, 0⟩, ⟨196, 0, 0, 0⟩, ⟨441, 0, 0, 0⟩, ⟨784, 0, 0, 0⟩, ⟨648, 288, 0, 0⟩]

/-- The entry of `Ω`, times `882`. -/
def OmZ (i j : ℕ) : Z4 := if i = j then (if i < 6 then ⟨-5960, 2997, 0, 0⟩ else ⟨-4496, 1998, 0, 0⟩) else nthZ omZ15 (modelCol P15 i j)

theorem gram15_ok : allBelow (fun i => allBelow (fun j => Z4.beq (Z4.sum (fun k => Z4.mul (entZ tz15 i k) (entZ tz15 j k)) 4)
    (if i = j then ⟨16, 0, 0, 0⟩ else nthZ val15 (modelCol P15 i j))) 15) 15 = true := by decide +kernel

theorem inv15_ok : allBelow (fun c => Z4.beq (Z4.mul (nthZ inv15 c) (Z4.add ⟨32, 0, 0, 0⟩ (Z4.mul ⟨-2, 0, 0, 0⟩ (nthZ val15 c))))
    ⟨672, 0, 0, 0⟩ && Z4.beq (Z4.mul (nthZ inv15 c) (nthZ inv15 c)) (nthZ omZ15 c)) 5 = true := by
  decide +kernel

theorem crit15_ok : allBelow (fun i => allBelow (fun k => Z4.beq (Z4.sum (fun j => Z4.mul (OmZ i j) (entZ tz15 j k)) 15)
    ⟨0, 0, 0, 0⟩) 4) 15 = true := by decide +kernel

theorem dual15_ok : allBelow (fun c => allBelow (fun d => Z4.beq (Z4.sum (fun i => Z4.mul (entZ tz15 i c) (entZ tz15 i d)) 15)
    (if c = d then ⟨60, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩)) 4) 4 = true := by decide +kernel

theorem energy15_ok : Z4.beq (Z4.sum (fun i => Z4.sum (fun j => if i < j then nthZ inv15 (modelCol P15 i j) else ⟨0, 0, 0, 0⟩) 15) 15)
    ⟨2649, -162, 0, 0⟩ = true := by decide +kernel

theorem near15_X : allBelow (fun i => allBelow (fun k => near (F4.smul (num15.σ / 4) (entZ tz15 i k).toF) (ent D15F.X i k) 1 &&
    near (F4.smul (num15.σ / 15) (entZ tz15 i k).toF) (ent D15F.Xh i k) 1) 4) 15 = true := by decide +kernel

theorem near15_O : (allBelow (fun c => near (F4.smul (num15.σ ^ 2 * num15.βs / 1764) (nthZ omZ15 c).toF) (nth D15F.om c) num15.eO) 5 &&
    allBelow (fun i => near (F4.smul (num15.σ ^ 2 * num15.βs / 1764) (OmZ i i).toF) (nth D15F.omd i) num15.eO) 15) = true := by
  decide +kernel

theorem near15_v : allBelow (fun c => near (F4.smul (1 / 16) (nthZ val15 c).toF) (vs15.getD c 0) num15.η) 5 = true := by decide +kernel

theorem modelCol15 : allBelow (fun i => allBelow (fun j => decide (modelCol P15 i j < 5)) 15) 15 = true := by decide +kernel

end HE
