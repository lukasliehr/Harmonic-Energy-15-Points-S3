module

public import HE.FourPointOrder
public import HE.FourPointSum
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.IntervalCases

/-!
# The order of the monomials: what the checker proves

The exponents of six variables are functions `Fin 6 → ℕ`, the number `p : Fin 6` stands for a pair of the four points, and a
permutation `σ` of the points gives the permutation `rho6 σ` of the pairs. This file translates the results of `run1`, `run2`
and `cover` into statements about these functions.
-/

@[expose] public section

namespace HE.FP

open Finset

/-! ## Pairs of points -/

/-- The number of the pair `i, j`. -/
def edge (i j : Fin 4) : Fin 6 :=
  match i, j with
  | 0, 1 => 0
  | 1, 0 => 0
  | 0, 2 => 1
  | 2, 0 => 1
  | 0, 3 => 2
  | 3, 0 => 2
  | 1, 2 => 3
  | 2, 1 => 3
  | 1, 3 => 4
  | 3, 1 => 4
  | 2, 3 => 5
  | 3, 2 => 5
  | _, _ => 0

/-- The first point of a pair. -/
def fstP : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The second point of a pair. -/
def sndP : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The permutation of the pairs. -/
def rho6 (σ : Fin 4 → Fin 4) (p : Fin 6) : Fin 6 := edge (σ (fstP p)) (σ (sndP p))

theorem edge_rho6 : ∀ σ ∈ S4, ∀ i j, i ≠ j → edge (σ i) (σ j) = rho6 σ (edge i j) := by decide +kernel

theorem rho6_comp : ∀ σ ∈ S4, ∀ τ ∈ S4, ∀ p, rho6 (σ ∘ τ) p = rho6 σ (rho6 τ p) := by decide +kernel

theorem S4_mul : ∀ σ ∈ S4, ∀ τ ∈ S4, σ ∘ τ ∈ S4 := by decide +kernel

theorem S4_right : ∀ τ ∈ S4, (S4.map fun σ => σ ∘ τ).Perm S4 := by decide +kernel

theorem rho6_id : ∀ p, rho6 id p = p := by decide +kernel

theorem S4_id : id ∈ S4 := by decide +kernel

/-- Every pair is the image of the first pair. -/
theorem rho6_zero : ∀ p : Fin 6, ∃ τ ∈ S4, rho6 τ 0 = p := by decide +kernel

/-- Every pair with one point in common with the first pair is the image of the second pair under a permutation that fixes
the first pair. -/
theorem rho6_one : ∀ p : Fin 6, p ≠ 0 → p ≠ 5 → ∃ τ ∈ S4, rho6 τ 0 = 0 ∧ rho6 τ 1 = p := by decide +kernel

theorem edge_fst_snd : ∀ p, edge (fstP p) (sndP p) = p ∧ fstP p ≠ sndP p := by decide +kernel

theorem S4_injective : ∀ σ ∈ S4, Function.Injective σ := by
  intro σ hσ
  obtain ⟨ρ, -, -, h⟩ := S4_bij σ hσ
  exact Function.LeftInverse.injective (g := ρ) fun x => congrFun h x

/-- The entries as a function. -/
def E6.fn (e : E6) : Fin 6 → ℕ := ![e.x0, e.x1, e.x2, e.x3, e.x4, e.x5]

/-- A function as a structure. -/
def E6.of (m : Fin 6 → ℕ) : E6 := ⟨m 0, m 1, m 2, m 3, m 4, m 5⟩

theorem E6.fn_of (m : Fin 6 → ℕ) : (E6.of m).fn = m := by funext p; fin_cases p <;> rfl

theorem E6.of_fn (m : E6) : E6.of m.fn = m := rfl

theorem E6.at_eq (e : E6) : ∀ i j, i ≠ j → e.at i j = e.fn (edge i j) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h

theorem E6.perm_fn (e : E6) {σ : Fin 4 → Fin 4} (hσ : σ ∈ S4) (p : Fin 6) : (e.perm σ).fn p = e.fn (rho6 σ p) := by
  have h : ∀ i j, i ≠ j → e.at (σ i) (σ j) = e.fn (edge (σ i) (σ j)) := fun i j hij =>
    e.at_eq _ _ fun h => hij (S4_injective σ hσ h)
  fin_cases p
  · exact h 0 1 (by decide)
  · exact h 0 2 (by decide)
  · exact h 0 3 (by decide)
  · exact h 1 2 (by decide)
  · exact h 1 3 (by decide)
  · exact h 2 3 (by decide)

theorem E6.dot_eq (m e : E6) : m.dot e = ∑ p, m.fn p * e.fn p := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl

theorem E6.dot_perm (m e : E6) {σ : Fin 4 → Fin 4} (hσ : σ ∈ S4) : m.dot (e.perm σ) = ∑ p, m.fn p * e.fn (rho6 σ p) := by
  rw [E6.dot_eq]
  exact sum_congr rfl fun p _ => by rw [e.perm_fn hσ]

/-! ## The slots in use -/

theorem testBit_bits (m : E6) (w : ℕ) : ∀ (E : List E6) (u : ℕ), (bits m E u).testBit w = (u.testBit w || E.any fun e => m.dot e == w)
  | [], u => by simp [bits]
  | e :: E, u => by
    rw [bits, testBit_bits m w E, List.any_cons]
    change ((u ||| 2 ^ m.dot e).testBit w || _) = _
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc]
    rfl

theorem run1_spec (E : List E6) : ∀ (L : List Ln) (u : ℕ), (run1 E L u).isSome →
    L.Pairwise (fun l l' => ∀ e ∈ E, l.m.dot e ≠ l'.w) ∧ ∀ l ∈ L, u.testBit l.w = false
  | [], _, _ => by simp
  | l :: L, u, h => by
    rw [run1] at h
    cases hb : u.testBit l.w with
    | true => rw [hb] at h; simp at h
    | false =>
      rw [hb, cond_false] at h
      have ih := run1_spec E L _ h
      have h2 : ∀ l' ∈ L, u.testBit l'.w = false ∧ ∀ e ∈ E, l.m.dot e ≠ l'.w := by
        intro l' hl'
        have := ih.2 l' hl'
        rw [testBit_bits, Bool.or_eq_false_iff, List.any_eq_false] at this
        exact ⟨this.1, fun e he => by simpa using this.2 e he⟩
      refine ⟨List.pairwise_cons.2 ⟨fun l' hl' => (h2 l' hl').2, ih.1⟩, fun l' hl' => ?_⟩
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact hb
      · exact (h2 l' hl').1

/-! ## The digits of a sum of powers -/

/-- The sum of the terms `c * B ^ v` of a list. -/
def psum (B : ℕ) (T : List (ℕ × ℕ)) : ℕ := (T.map fun p => p.1 * B ^ p.2).sum

/-- The sum of the coefficients that belong to the exponent `w`. -/
def coef (w : ℕ) (T : List (ℕ × ℕ)) : ℕ := (T.map fun p => if p.2 = w then p.1 else 0).sum

theorem coef_le (w : ℕ) (T : List (ℕ × ℕ)) : coef w T ≤ (T.map fun p => p.1).sum := by
  induction T with
  | nil => simp [coef]
  | cons p T ih =>
    simp only [coef, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> omega

theorem psum_split (B w : ℕ) (hB : 0 < B) (T : List (ℕ × ℕ)) :
    ∃ lo hi, psum B T = lo + B ^ w * (coef w T + B * hi) ∧ lo * B ≤ ((T.map fun p => p.1).sum) * B ^ w := by
  induction T with
  | nil => exact ⟨0, 0, by simp [psum, coef], by simp⟩
  | cons p T ih =>
    obtain ⟨lo, hi, h1, h2⟩ := ih
    obtain ⟨c, v⟩ := p
    have e : psum B ((c, v) :: T) = c * B ^ v + psum B T := by simp [psum]
    have e' : coef w ((c, v) :: T) = (if v = w then c else 0) + coef w T := by simp [coef]
    rw [e, e', h1, List.map_cons, List.sum_cons]
    rcases lt_trichotomy v w with h | h | h
    · refine ⟨c * B ^ v + lo, hi, by rw [if_neg h.ne]; ring, ?_⟩
      have : B ^ v * B ≤ B ^ w := by rw [← pow_succ]; exact Nat.pow_le_pow_right hB h
      calc (c * B ^ v + lo) * B = c * (B ^ v * B) + lo * B := by ring
        _ ≤ c * B ^ w + (T.map fun p => p.1).sum * B ^ w := Nat.add_le_add (Nat.mul_le_mul_left _ this) h2
        _ = _ := by ring
    · refine ⟨lo, hi, by rw [if_pos h, h]; ring, h2.trans (Nat.mul_le_mul_right _ (by simp))⟩
    · refine ⟨lo, c * B ^ (v - w - 1) + hi, ?_, h2.trans (Nat.mul_le_mul_right _ (by simp))⟩
      have : B ^ v = B ^ w * (B * B ^ (v - w - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [if_neg h.ne', this]; ring

theorem digit_psum (B w : ℕ) (T : List (ℕ × ℕ)) (h : (T.map fun p => p.1).sum < B) : psum B T / B ^ w % B = coef w T := by
  have hB : 0 < B := by omega
  obtain ⟨lo, hi, h1, h2⟩ := psum_split B w hB T
  have hlo : lo < B ^ w := by
    have : lo * B < B ^ w * B := lt_of_le_of_lt h2 (by rw [mul_comm (B ^ w)]; exact Nat.mul_lt_mul_of_pos_right h (pow_pos hB _))
    exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
  rw [h1, Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (coef_le w T) h)]

/-! ## The bounds -/

/-- The number of images of the weights for which the exponent `m` has the slot `w`. -/
def mult (E : List E6) (m : E6) (w : ℕ) : ℕ := (E.map fun e => if m.dot e = w then 1 else 0).sum

theorem orb_eq (h : ℕ) (m : E6) : ∀ (E : List E6) (u : ℕ), orb h m E u = u + psum (2 ^ h) (E.map fun e => (1, m.dot e))
  | [], u => by simp [orb, psum]
  | e :: E, u => by
    rw [orb, orb_eq h m E]
    change u + 2 ^ (h * m.dot e) + _ = _
    simp only [psum, List.map_cons, List.sum_cons, one_mul, pow_mul]
    ring

/-- The terms of the lines that were read. -/
def terms (E : List E6) (done : List Ln) : List (ℕ × ℕ) := done.flatMap fun l => E.map fun e => (l.a, l.m.dot e)

theorem coef_terms (E : List E6) (w : ℕ) (done : List Ln) :
    coef w (terms E done) = (done.map fun l => l.a * mult E l.m w).sum := by
  induction done with
  | nil => simp [coef, terms]
  | cons l done ih =>
    have : terms E (l :: done) = (E.map fun e => (l.a, l.m.dot e)) ++ terms E done := by simp [terms]
    rw [this, List.map_cons, List.sum_cons, ← ih]
    simp only [coef, List.map_append, List.sum_append, List.map_map]
    congr 1
    rw [mult, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun e _ => by simp [Function.comp]

theorem sum_terms (E : List E6) (done : List Ln) : ((terms E done).map fun p => p.1).sum = E.length * (done.map fun l => l.a).sum := by
  induction done with
  | nil => simp [terms]
  | cons l done ih =>
    have : terms E (l :: done) = (E.map fun e => (l.a, l.m.dot e)) ++ terms E done := by simp [terms]
    rw [this, List.map_append, List.sum_append, ih, List.map_map, List.map_cons, List.sum_cons, mul_add]
    congr 1
    simp [Function.comp_def]

/-- The step of `run2`. -/
theorem run2_cons (h : ℕ) (E : List E6) (l : Ln) (L : List Ln) (done : List Ln)
    (hs : E.length * ((done.map fun l => l.a).sum) < 2 ^ h) (hE : E.length < 2 ^ h)
    (hr : (run2 h E (l :: L) (psum (2 ^ h) (terms E done))).isSome) :
    24 + (done.map fun l' => l'.a * mult E l'.m l.w).sum ≤ l.a * mult E l.m l.w ∧
      (run2 h E L (psum (2 ^ h) (terms E (l :: done)))).isSome := by
  rw [run2] at hr
  have e1 : Nat.mod (Nat.shiftRight (psum (2 ^ h) (terms E done)) (Nat.mul h l.w)) (Nat.pow 2 h)
      = (done.map fun l' => l'.a * mult E l'.m l.w).sum := by
    change psum (2 ^ h) (terms E done) >>> (h * l.w) % 2 ^ h = _
    rw [Nat.shiftRight_eq_div_pow, pow_mul, digit_psum _ _ _ (by rw [sum_terms]; exact hs), coef_terms]
  have e2 : Nat.mod (Nat.shiftRight (orb h l.m E 0) (Nat.mul h l.w)) (Nat.pow 2 h) = mult E l.m l.w := by
    change orb h l.m E 0 >>> (h * l.w) % 2 ^ h = _
    rw [orb_eq, zero_add, Nat.shiftRight_eq_div_pow, pow_mul, digit_psum]
    · simp [coef, mult, Function.comp_def]
    · simpa [Function.comp_def] using hE
  have e3 : Nat.add (psum (2 ^ h) (terms E done)) (Nat.mul l.a (orb h l.m E 0)) = psum (2 ^ h) (terms E (l :: done)) := by
    change psum (2 ^ h) (terms E done) + l.a * orb h l.m E 0 = _
    have : terms E (l :: done) = (E.map fun e => (l.a, l.m.dot e)) ++ terms E done := by simp [terms]
    rw [orb_eq, zero_add, this]
    simp only [psum, List.map_append, List.sum_append, List.map_map, Function.comp_def, one_mul]
    rw [add_comm, List.sum_map_mul_left]
  rw [e1, e2, e3] at hr
  cases hb : Nat.ble (Nat.add 24 (done.map fun l' => l'.a * mult E l'.m l.w).sum) (Nat.mul l.a (mult E l.m l.w)) with
  | false => rw [hb] at hr; simp at hr
  | true => rw [hb, cond_true] at hr; exact ⟨Nat.le_of_ble_eq_true hb, hr⟩

theorem suma_eq : ∀ (L : List Ln) (s : ℕ), suma L s = s + (L.map fun l => l.a).sum
  | [], s => by simp [suma]
  | l :: L, s => by rw [suma, suma_eq L, List.map_cons, List.sum_cons]; ring

/-! ## The orbits are complete -/

theorem allLe_iff (p : ℕ → Bool) : ∀ n, allLe n p = true ↔ ∀ i ≤ n, p i = true
  | 0 => by simp [allLe]
  | n + 1 => by
    rw [allLe, Bool.and_eq_true, allLe_iff p n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact h2 i (by omega)
      · rw [show i = n + 1 by omega]; exact h1
    · exact fun h => ⟨h _ le_rfl, fun i hi => h i (by omega)⟩

theorem small_iff (r : ℕ) (m : E6) : small r m = true ↔ m.x1 < r ∧ m.x2 < r ∧ m.x3 < r ∧ m.x4 < r ∧ m.x5 < r := by
  change (Nat.blt m.x1 r && (Nat.blt m.x2 r && (Nat.blt m.x3 r && (Nat.blt m.x4 r && Nat.blt m.x5 r)))) = true ↔ _
  simp only [Bool.and_eq_true, Nat.blt_eq]

theorem code_inj {r : ℕ} {m m' : E6} (h : small r m = true) (h' : small r m' = true) (he : code r m = code r m') : m = m' := by
  rw [small_iff] at h h'
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := m
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := m'
  simp only at h h'
  change ((((a0 * r + a1) * r + a2) * r + a3) * r + a4) * r + a5 = ((((b0 * r + b1) * r + b2) * r + b3) * r + b4) * r + b5 at he
  have key : ∀ {x y a b : ℕ}, a < r → b < r → x * r + a = y * r + b → x = y ∧ a = b := by
    intro x y a b ha hb e
    have hr : 0 < r := by omega
    have h1 := congrArg (· / r) e
    have h2 := congrArg (· % r) e
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    simp only [mul_comm _ r, Nat.mul_add_div hr, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, add_zero] at h1
    exact ⟨h1, h2⟩
  obtain ⟨he, e5⟩ := key h.2.2.2.2 h'.2.2.2.2 he
  obtain ⟨he, e4⟩ := key h.2.2.2.1 h'.2.2.2.1 he
  obtain ⟨he, e3⟩ := key h.2.2.1 h'.2.2.1 he
  obtain ⟨he, e2⟩ := key h.2.1 h'.2.1 he
  obtain ⟨he, e1⟩ := key h.1 h'.1 he
  rw [he, e1, e2, e3, e4, e5]

theorem codes_spec (r : ℕ) : ∀ (L : List Ln) (u v : ℕ), codes r L u = some v →
    ∀ c, v.testBit c = true → u.testBit c = true ∨ ∃ l ∈ L, small r l.m = true ∧ code r l.m = c
  | [], u, v, h, c, hc => by simp only [codes, Option.some.injEq] at h; exact Or.inl (h ▸ hc)
  | l :: L, u, v, h, c, hc => by
    rw [codes] at h
    cases hb : small r l.m with
    | false => rw [hb] at h; simp at h
    | true =>
      rw [hb, cond_true] at h
      rcases codes_spec r L _ v h c hc with h1 | ⟨l', hl', h1⟩
      · change (u ||| 2 ^ code r l.m).testBit c = true at h1
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨l, by simp, hb, h1⟩
      · exact Or.inr ⟨l', by simp [hl'], h1⟩

theorem look_spec {r u : ℕ} {L : List Ln} (h : codes r L 0 = some u) {m : E6} (hm : look r u m = true) : ∃ l ∈ L, l.m = m := by
  rw [look, Bool.and_eq_true] at hm
  rcases codes_spec r L 0 u h _ hm.2 with h1 | ⟨l, hl, h1, h2⟩
  · simp at h1
  · exact ⟨l, hl, code_inj h1 hm.1 h2⟩

/-- Every exponent of degree at most `D` is a permutation of the exponent of a line. -/
theorem cover_spec {D r u : ℕ} {L : List Ln} (h : codes r L 0 = some u) (hc : cover D r u = true) (m : Fin 6 → ℕ)
    (hm : ∑ p, m p ≤ D) : ∃ l ∈ L, ∃ σ ∈ S4, ∀ p, l.m.fn p = m (rho6 σ p) := by
  obtain ⟨σ, hσ, hmax⟩ := S4.toFinset.exists_max_image (fun σ => (D + 1) * m (rho6 σ 0) + m (rho6 σ 1)) ⟨id, by simpa using S4_id⟩
  rw [List.mem_toFinset] at hσ
  have hle : ∀ p, m p ≤ D := fun p => (single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ p)).trans hm
  have h0 : ∀ p, m (rho6 σ p) ≤ m (rho6 σ 0) := by
    intro p
    obtain ⟨τ, hτ, rfl⟩ := rho6_zero p
    have := hmax (σ ∘ τ) (by simpa using S4_mul σ hσ τ hτ)
    rw [rho6_comp σ hσ τ hτ, rho6_comp σ hσ τ hτ] at this
    by_contra hlt
    have h1 : m (rho6 σ 0) + 1 ≤ m (rho6 σ (rho6 τ 0)) := by omega
    have h2 := Nat.mul_le_mul_left (D + 1) h1
    have h3 := hle (rho6 σ 1)
    rw [mul_add, mul_one] at h2
    omega
  have h1 : ∀ p, p ≠ 0 → p ≠ 5 → m (rho6 σ p) ≤ m (rho6 σ 1) := by
    intro p hp hp'
    obtain ⟨τ, hτ, h1, rfl⟩ := rho6_one p hp hp'
    have := hmax (σ ∘ τ) (by simpa using S4_mul σ hσ τ hτ)
    rw [rho6_comp σ hσ τ hτ, rho6_comp σ hσ τ hτ, h1] at this
    omega
  let n : Fin 6 → ℕ := fun p => m (rho6 σ p)
  have hs : ∑ p, n p = ∑ p, m p := by
    have hinj : Function.Injective (rho6 σ) := by
      obtain ⟨ρ, hρ, -, h2⟩ := S4_bij σ hσ
      refine Function.LeftInverse.injective (g := rho6 ρ) fun p => ?_
      rw [← rho6_comp ρ hρ σ hσ, h2, rho6_id]
    exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)).sum_comp m
  have hs' : n 0 + n 1 + n 2 + n 3 + n 4 + n 5 ≤ D := by
    rw [← hs] at hm
    simpa [Fin.sum_univ_succ, add_assoc] using hm
  have a1 := h0 1
  have a5 := h0 5
  have a2 := h1 2 (by decide) (by decide)
  have a3 := h1 3 (by decide) (by decide)
  have a4 := h1 4 (by decide) (by decide)
  change n 1 ≤ n 0 at a1
  change n 5 ≤ n 0 at a5
  change n 2 ≤ n 1 at a2
  change n 3 ≤ n 1 at a3
  change n 4 ≤ n 1 at a4
  unfold cover at hc
  simp only [allLe_iff] at hc
  have := hc (n 0) (by omega) (n 1) (by omega) (n 2) (by omega) (n 3) (by omega) (n 4) (by omega) (n 5) (by omega)
  rw [Bool.or_eq_true, List.any_eq_true] at this
  rcases this with h2 | ⟨τ, hτ, h2⟩
  · obtain ⟨l, hl, e⟩ := look_spec h h2
    refine ⟨l, hl, σ, hσ, fun p => ?_⟩
    have : l.m = E6.of n := e
    rw [this, E6.fn_of]
  · obtain ⟨l, hl, e⟩ := look_spec h h2
    refine ⟨l, hl, σ ∘ τ, S4_mul σ hσ τ hτ, fun p => ?_⟩
    have : l.m = (E6.of n).perm τ := e
    rw [this, E6.perm_fn _ hτ, E6.fn_of, rho6_comp σ hσ τ hτ]

end HE.FP
