module

public import HE.FormSound
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The quadratic form of the local theorem: from the packed data to the inequality

`form_nonneg`: if the packed matrix is positive definite and its entries are those of `hEnt`, then the quadratic form of the
integer data is at least `λ |V|²`.
-/

@[expose] public section

namespace HE.Form

open Finset Matrix HE.Local HE.Frame

variable {D : Data} {P : Par} {Q : CAP.PSD.Params} {rows cols : ℕ}

/-! ## The matrices of the data -/

/-- The matrix with the integer entries `ent l i c`. -/
def mX (N : ℕ) (l : List (List ℤ)) : Matrix (Fin N) (Fin 4) ℝ := fun i c => ((ent l i c : ℤ) : ℝ)

/-- Half of `Ω`. -/
def mO (D : Data) (P : Par) : Matrix (Fin D.N) (Fin D.N) ℝ := fun i j => ((omE D P i j : ℤ) : ℝ)

/-- The weights. -/
def mB (D : Data) (P : Par) : Matrix (Fin D.N) (Fin D.N) ℝ := fun i j => ((bE D P i j : ℤ) : ℝ)

theorem beq_fin {n : ℕ} (a b : Fin n) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · rw [decide_eq_false h]
    have : (a : ℕ) ≠ b := fun e => h (Fin.ext e)
    exact Bool.eq_false_iff.2 fun h' => this (Nat.eq_of_beq_eq_true h')

theorem sumBelow_eq (f : ℕ → ℤ) : ∀ n : ℕ, ((sumBelow f n : ℤ) : ℝ) = ∑ i : Fin n, ((f i : ℤ) : ℝ)
  | 0 => by simp [sumBelow]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    unfold sumBelow
    rw [add_eq, Int.cast_add, sumBelow_eq f n]
    rfl

/-- The entry of the checker is the entry of the matrix of the form. -/
theorem hEnt_cast (i : Fin D.N) (c : Fin 4) (j : Fin D.N) (d : Fin 4) : ((hEnt D P i c j d : ℤ) : ℝ)
    = hR (mO D P) (mB D P) (mX D.N D.X) (mX D.N D.Xh) D.κ D.lam i c j d := by
  have h1 : ((sumBelow (fun e => ent D.Xh i e * ent D.Xh j e) 4 : ℤ) : ℝ) = ∑ e, mX D.N D.Xh i e * mX D.N D.Xh j e := by
    rw [sumBelow_eq]
    exact sum_congr rfl fun e _ => Int.cast_mul _ _
  have h2 : ((sumBelow (fun k => bE D P k i * (ent D.X k c * ent D.X k d)) D.N : ℤ) : ℝ)
      = ∑ k, mB D P k i * (mX D.N D.X k c * mX D.N D.X k d) := by
    rw [sumBelow_eq]
    exact sum_congr rfl fun e _ => by push_cast; rfl
  unfold hEnt hR
  rw [beq_fin c d, beq_fin i j]
  rcases eq_or_ne c d with hcd | hcd <;> rcases eq_or_ne i j with hij | hij
  · simp only [decide_eq_true hcd, decide_eq_true hij, if_pos hcd, if_pos hij, mul_eq, add_eq, sub_eq, Int.cast_sub,
      Int.cast_add, Int.cast_mul, h1, h2, Int.cast_ofNat]
    rfl
  · simp only [decide_eq_true hcd, decide_eq_false hij, if_pos hcd, if_neg hij, mul_eq, add_eq, sub_eq, Int.cast_sub,
      Int.cast_add, Int.cast_mul, h1, Int.cast_ofNat, Int.cast_zero]
    rfl
  · simp only [decide_eq_false hcd, decide_eq_true hij, if_neg hcd, if_pos hij, mul_eq, add_eq, sub_eq, Int.cast_sub,
      Int.cast_add, Int.cast_mul, h2, Int.cast_ofNat, Int.cast_zero]
    rfl
  · simp only [decide_eq_false hcd, decide_eq_false hij, if_neg hcd, if_neg hij, mul_eq, add_eq, sub_eq, Int.cast_sub,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]
    rfl

/-! ## The packed matrix -/

theorem triOff_two (n : ℕ) : ∀ p ≤ n, 2 * CAP.triOff n p + p * p = 2 * p * n + p
  | 0, _ => by simp [CAP.triOff_zero]
  | p + 1, h => by
    have := triOff_two n p (by omega)
    rw [CAP.triOff_succ]
    have e : 2 * (CAP.triOff n p + (n - p)) + (p + 1) * (p + 1) = (2 * CAP.triOff n p + p * p) + 2 * (n - p) + 2 * p + 1 := by ring
    rw [e, this]
    have : n - p + p = n := by omega
    nlinarith

theorem dEnt_eq {p q : ℕ} (hpq : p ≤ q) (hq : q < Q.n) : dEnt Q rows p q = CAP.PSD.dataEntry Q rows p q := by
  unfold dEnt CAP.PSD.dataEntry CAP.triEnt
  have e : Nat.sub (Nat.add (Nat.mul p Q.n) q) (Nat.div (Nat.mul p (Nat.succ p)) 2) = CAP.triOff Q.n p + (q - p) := by
    change p * Q.n + q - p * (p + 1) / 2 = _
    have h1 := triOff_two Q.n p (by omega)
    have h2 : p * (p + 1) / 2 * 2 = p * (p + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self p).two_dvd
    generalize p * (p + 1) / 2 = k at h2 ⊢
    have h3 : p * (p + 1) = p * p + p := by ring
    have h4 : 2 * p * Q.n = 2 * (p * Q.n) := by ring
    rw [h4] at h1
    rw [h3] at h2
    generalize p * Q.n = u at h1 ⊢
    generalize p * p = v at h1 h2
    omega
  rw [e, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, sub_eq]
  have : ((Nat.shiftLeft 1 (Nat.sub Q.a 1) : ℕ) : ℤ) = 2 ^ (Q.a - 1) := by
    rw [show Nat.shiftLeft 1 (Nat.sub Q.a 1) = 2 ^ (Q.a - 1) from Nat.one_shiftLeft _]
    push_cast
    rfl
  rw [this]

theorem formOk_entry (h : formOk D P Q rows = true) (i : Fin D.N) (c : Fin 4) (j : Fin D.N) (d : Fin 4) :
    entOk D P Q rows i c j d = true := by
  simp only [formOk, Bool.and_eq_true] at h
  have h1 := allBelow_of h.2 i.2
  have h2 := allBelow_of h1 j.2
  have h3 := allBelow_of h2 c.2
  exact allBelow_of h3 d.2

/-- The entries of the packed matrix above the diagonal. -/
theorem gram_entry (h : formOk D P Q rows = true) (hn : Q.n = D.N * 4) (i : Fin D.N) (c : Fin 4) (j : Fin D.N) (d : Fin 4)
    (p q : Fin Q.n) (hp : (p : ℕ) = c + 4 * i) (hq : (q : ℕ) = d + 4 * j) (hpq : (p : ℕ) ≤ q) :
    CAP.PSD.gram Q rows p q = hEnt D P i c j d := by
  have h0 := formOk_entry h i c j d
  have e1 : Nat.add c (Nat.mul 4 i) = p := hp.symm
  have e2 : Nat.add d (Nat.mul 4 j) = q := hq.symm
  unfold entOk at h0
  rw [e1, e2, Nat.ble_eq.mpr hpq] at h0
  simp only [dEnt_eq hpq q.2] at h0
  unfold CAP.PSD.gram
  by_cases e : p = q
  · have hij : i = j := Fin.ext (by have := congrArg Fin.val e; omega)
    have hcd : c = d := Fin.ext (by have := congrArg Fin.val e; omega)
    subst hij hcd
    rw [if_pos e]
    have : (Nat.beq (i : ℕ) i && Nat.beq (c : ℕ) c) = true := by rw [beq_fin, beq_fin]; simp
    rw [this] at h0
    simp only [eqI_iff, mul_eq] at h0
    rw [e] at h0 ⊢
    exact h0
  · have hne : (p : ℕ) ≠ q := fun h => e (Fin.ext h)
    rw [if_neg e, if_pos (Fin.lt_def.2 (by omega))]
    have : (Nat.beq (i : ℕ) j && Nat.beq (c : ℕ) d) = false := by
      rw [beq_fin, beq_fin, ← Bool.not_eq_true]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨rfl, rfl⟩
      omega
    rw [this] at h0
    simpa only [eqI_iff] using h0

theorem hR_symm {N : ℕ} {Om b : Matrix (Fin N) (Fin N) ℝ} (X Xh : Matrix (Fin N) (Fin 4) ℝ) (κ lam : ℝ)
    (hO : ∀ i j, Om i j = Om j i) (hb : ∀ i j, b i j = b j i) (i : Fin N) (c : Fin 4) (j : Fin N) (d : Fin 4) :
    hR Om b X Xh κ lam i c j d = hR Om b X Xh κ lam j d i c := by
  unfold hR
  have e1 : ∑ e, Xh i e * Xh j e = ∑ e, Xh j e * Xh i e := sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : (if c = d then Om i j + 2 * κ * ∑ e, Xh i e * Xh j e else 0)
      = if d = c then Om j i + 2 * κ * ∑ e, Xh j e * Xh i e else 0 := by
    by_cases h : c = d
    · rw [if_pos h, if_pos h.symm, hO, e1]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have e3 : (if i = j then 2 * ∑ k, b k i * (X k c * X k d) - (if c = d then lam else 0) else 0)
      = if j = i then 2 * ∑ k, b k j * (X k d * X k c) - (if d = c then lam else 0) else 0 := by
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl]
      congr 1
      · congr 1
        exact sum_congr rfl fun _ _ => by ring
      · by_cases h : c = d
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [e2, e3, hb i j]
  ring

/-- **The quadratic form of the data is at least `λ |V|²`.** -/
theorem form_nonneg (hN : P.N = D.N) (hs : ∀ i j, i < P.N → j < P.N → modelCol P i j = modelCol P j i)
    (h : formOk D P Q rows = true) (hc : CAP.PSD.check Q rows cols = true) (V : Matrix (Fin D.N) (Fin 4) ℝ) :
    (D.lam : ℝ) * fr V ≤ ∑ i, ∑ j, mO D P i j * (V * Vᵀ) i j
      + ∑ i, ∑ j, mB D P i j * (mX D.N D.X * Vᵀ + V * (mX D.N D.X)ᵀ) i j ^ 2
      + (D.κ : ℝ) * fr ((mX D.N D.Xh)ᵀ * V - ((mX D.N D.Xh)ᵀ * V)ᵀ) := by
  have hn : Q.n = D.N * 4 := by
    simp only [formOk, Bool.and_eq_true] at h
    exact Nat.eq_of_beq_eq_true h.1
  have hbs : ∀ i j, mB D P i j = mB D P j i := fun i j => by
    unfold mB bE
    rw [beq_fin, beq_fin, hs i j (by rw [hN]; exact i.2) (by rw [hN]; exact j.2)]
    by_cases e : i = j
    · subst e; rfl
    · rw [decide_eq_false e, decide_eq_false (Ne.symm e)]
  have hOs : ∀ i j, mO D P i j = mO D P j i := fun i j => by
    unfold mO omE
    rw [beq_fin, beq_fin, hs i j (by rw [hN]; exact i.2) (by rw [hN]; exact j.2)]
    by_cases e : i = j
    · subst e; rfl
    · rw [decide_eq_false e, decide_eq_false (Ne.symm e)]
  have key := hR_eq (mO D P) (mB D P) (mX D.N D.X) (mX D.N D.Xh) D.κ D.lam hbs V
  let ε : Fin D.N × Fin 4 ≃ Fin Q.n := finProdFinEquiv.trans (finCongr hn.symm)
  have hε : ∀ i c, ((ε (i, c) : Fin Q.n) : ℕ) = c + 4 * i := fun i c => rfl
  have hent : ∀ i c j d, ((CAP.PSD.gram Q rows (ε (i, c)) (ε (j, d)) : ℤ) : ℝ)
      = hR (mO D P) (mB D P) (mX D.N D.X) (mX D.N D.Xh) D.κ D.lam i c j d := by
    intro i c j d
    rcases le_total ((ε (i, c) : Fin Q.n) : ℕ) (ε (j, d) : Fin Q.n) with hle | hle
    · rw [gram_entry h hn i c j d _ _ (hε i c) (hε j d) hle, hEnt_cast]
    · rw [CAP.PSD.gram_symm, gram_entry h hn j d i c _ _ (hε j d) (hε i c) hle, hEnt_cast, hR_symm _ _ _ _ hOs hbs]
  have h0 := CAP.PSD.quad_nonneg _ (CAP.PSD.check_sound Q rows cols hc) (fun p => V (ε.symm p).1 (ε.symm p).2)
  have h1 : ∑ p, ∑ q, V (ε.symm p).1 (ε.symm p).2 * ((CAP.PSD.gram Q rows).map (Int.cast : ℤ → ℝ)) p q
        * V (ε.symm q).1 (ε.symm q).2
      = ∑ i, ∑ c, ∑ j, ∑ d, hR (mO D P) (mB D P) (mX D.N D.X) (mX D.N D.Xh) D.κ D.lam i c j d * V i c * V j d := by
    rw [← ε.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
    rw [← ε.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
    simp only [Equiv.symm_apply_apply, Matrix.map_apply, hent]
    ring
  rw [h1, key] at h0
  linarith

end HE.Form
