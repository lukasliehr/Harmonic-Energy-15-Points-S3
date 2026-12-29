module

public import HE.FrameKernel
public import HE.FrameReal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# The colour types of four points: from the integers of the checker to real numbers

`Good` for the data of the checker, and the meaning of the tests `near`, `self`, `dist`, `comp` and of the fast test.
-/

@[expose] public section

namespace HE.Frame

open Finset

/-! ## The operations of the checker -/

theorem leB_iff (x y : ℤ) : leB x y = true ↔ x ≤ y := by
  unfold leB
  have : Int.sub y x = y - x := rfl
  rw [this]
  rcases h : y - x with n | n
  · simp only [true_iff]
    have : (0 : ℤ) ≤ y - x := by rw [h]; exact Int.natCast_nonneg n
    omega
  · simp only [Bool.false_eq_true, false_iff]
    have : y - x < 0 := by rw [h]; exact Int.negSucc_lt_zero n
    omega

theorem eqI_iff (x y : ℤ) : eqI x y = true ↔ x = y := by
  unfold eqI
  have : Int.sub x y = x - y := rfl
  rw [this]
  constructor
  · intro h
    split at h
    · rename_i h0
      have : x - y = 0 := h0
      omega
    · exact absurd h (by simp)
  · intro h
    subst h
    rw [Int.sub_self]
    rfl

theorem ab_eq (x : ℤ) : ab x = |x| := by
  unfold ab
  exact Int.natCast_natAbs x

theorem add_eq (x y : ℤ) : Int.add x y = x + y := rfl
theorem mul_eq (x y : ℤ) : Int.mul x y = x * y := rfl
theorem sub_eq (x y : ℤ) : Int.sub x y = x - y := rfl

theorem dot_eq (x y : Q4) : dot x y = x.a * y.a + x.b * y.b + (x.c * y.c + x.d * y.d) := rfl
theorem sumQ_eq (x : Q4) : sumQ x = x.a + x.b + (x.c + x.d) := rfl

theorem le_maxI_left (x y : ℤ) : x ≤ maxI x y := by
  unfold maxI
  split
  · rename_i h; exact (leB_iff _ _).1 h
  · exact le_refl _

theorem le_maxI_right (x y : ℤ) : y ≤ maxI x y := by
  unfold maxI
  split
  · exact le_refl _
  · rename_i h
    have h' : ¬ x ≤ y := fun h1 => h ((leB_iff _ _).2 h1)
    omega

/-- The four entries as real numbers. -/
def qr (x : Q4) : Fin 4 → ℝ := ![(x.a : ℝ), (x.b : ℝ), (x.c : ℝ), (x.d : ℝ)]

/-- The entries of a matrix as real numbers. -/
def mr (M : Q4 × Q4 × Q4 × Q4) : Fin 4 → Fin 4 → ℝ := ![qr M.1, qr M.2.1, qr M.2.2.1, qr M.2.2.2]

theorem dot_cast (x y : Q4) : ((dot x y : ℤ) : ℝ) = ∑ i, qr x i * qr y i := by
  rw [dot_eq, Fin.sum_univ_four]
  simp [qr]
  ring

theorem sumQ_cast (x : Q4) : ((sumQ x : ℤ) : ℝ) = ∑ i, qr x i := by
  rw [sumQ_eq, Fin.sum_univ_four]
  simp [qr]
  ring

theorem abQ_cast (x : Q4) (i : Fin 4) : qr (abQ x) i = |qr x i| := by
  fin_cases i <;> simp [qr, abQ, ab_eq]

theorem app_cast (M : Q4 × Q4 × Q4 × Q4) (x : Q4) (j : Fin 4) : qr (app M x) j = ∑ i, mr M j i * qr x i := by
  fin_cases j
  · exact dot_cast M.1 x
  · exact dot_cast M.2.1 x
  · exact dot_cast M.2.2.1 x
  · exact dot_cast M.2.2.2 x

theorem le_maxQ (x : Q4) (j : Fin 4) : qr x j ≤ ((maxQ x : ℤ) : ℝ) := by
  have h1 := (le_maxI_left x.a x.b).trans (le_maxI_left (maxI x.a x.b) (maxI x.c x.d))
  have h2 := (le_maxI_right x.a x.b).trans (le_maxI_left (maxI x.a x.b) (maxI x.c x.d))
  have h3 := (le_maxI_left x.c x.d).trans (le_maxI_right (maxI x.a x.b) (maxI x.c x.d))
  have h4 := (le_maxI_right x.c x.d).trans (le_maxI_right (maxI x.a x.b) (maxI x.c x.d))
  fin_cases j
  · exact Int.cast_le.2 h1
  · exact Int.cast_le.2 h2
  · exact Int.cast_le.2 h3
  · exact Int.cast_le.2 h4

theorem frN_eq {α : Type} (v : ℕ) (F : ℕ → α) : frN v F = F v := by cases v <;> rfl

theorem frI_eq {α : Type} (v : ℤ) (F : ℤ → α) : frI v F = F v := by
  cases v with
  | ofNat n => exact frN_eq n fun k => F (Int.ofNat k)
  | negSucc n => exact frN_eq n fun k => F (Int.negSucc k)

theorem frQ_eq {α : Type} (v : Q4) (F : Q4 → α) : frQ v F = F v := by
  unfold frQ
  simp only [frI_eq]

theorem frL_eq {α : Type} : ∀ (v : List ℕ) (F : List ℕ → α), frL v F = F v
  | [], _ => rfl
  | x :: l, F => by
    unfold frL
    rw [frN_eq, frL_eq l]

theorem withCand_eq {α : Type} (P : Par) (F : Fr) (u : U4) (K : Cand → α) : withCand P F u K = K (mkCand P F u) := by
  unfold withCand
  simp only [frQ_eq, frI_eq]
  rfl

theorem withFr_eq {α : Type} (P : Par) (c : Pat) (A : Q4 × Q4 × Q4 × Q4) (D : ℤ) (K : Fr → α) :
    withFr P c A D K = K (mkFr P c A D) := by
  unfold withFr
  simp only [frQ_eq, frI_eq]
  rfl

/-- The data of the fast test. -/
def mkFast (P : Par) (F : Fr) (τ : ℕ) : Fast :=
  ⟨rsL P.V, rs F.A.1.a, rs F.A.2.1.b, rs F.A.2.2.1.c, rs F.A.2.2.2.d, rs (Int.mul 2 F.A.1.b), rs (Int.mul 2 F.A.1.c),
    rs (Int.mul 2 F.A.1.d), rs (Int.mul 2 F.A.2.1.c), rs (Int.mul 2 F.A.2.1.d), rs (Int.mul 2 F.A.2.2.1.d),
    rs (Int.sub (Int.ofNat τ) (Int.mul F.D P.S)), Nat.mul 2 τ⟩

theorem withFast_eq {α : Type} (P : Par) (F : Fr) (τ : ℕ) (K : Fast → α) : withFast P F τ K = K (mkFast P F τ) := by
  unfold withFast
  simp only [frL_eq, frN_eq]
  rfl

/-! ## The matrices of a colour type -/

/-- The entry `(i, j)` of the list of colours; on the diagonal the value has no meaning. -/
def patCol (c : Pat) : Fin 4 → Fin 4 → ℕ :=
  ![![0, c.c01, c.c02, c.c03], ![c.c01, 0, c.c12, c.c13], ![c.c02, c.c12, 0, c.c23], ![c.c03, c.c13, c.c23, 0]]

theorem rows_cast (l : List ℤ) (s : ℤ) (c : Pat) (i j : Fin 4) :
    mr (rows l s c) i j = if i = j then (s : ℝ) else ((nth l (patCol c i j) : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [mr, rows, qr, patCol]

theorem rows_symm (l : List ℤ) (s : ℤ) (c : Pat) (i j : Fin 4) : mr (rows l s c) i j = mr (rows l s c) j i := by
  fin_cases i <;> fin_cases j <;> simp [mr, rows, qr]

theorem symm_cast (A : Q4 × Q4 × Q4 × Q4) (h : isSymm A = true) (i j : Fin 4) : mr A i j = mr A j i := by
  simp only [isSymm, Bool.and_eq_true, eqI_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  fin_cases i <;> fin_cases j <;> simp [mr, qr, h1, h2, h3, h4, h5, h6]

theorem inv_cast (A G : Q4 × Q4 × Q4 × Q4) (D : ℤ) (h : isInv A G D = true) (j k : Fin 4) :
    ∑ i, mr A j i * mr G k i = if j = k then (D : ℝ) else 0 := by
  simp only [isInv, Bool.and_eq_true, eqI_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  have key : ∀ (x y : Q4) (z : ℤ), dot x y = z → ∑ i, qr x i * qr y i = (z : ℝ) := fun x y z e => by
    rw [← dot_cast, e]
  fin_cases j <;> fin_cases k
  · exact (key _ _ _ h1).trans (by simp)
  · exact (key _ _ _ h2).trans (by simp)
  · exact (key _ _ _ h3).trans (by simp)
  · exact (key _ _ _ h4).trans (by simp)
  · exact (key _ _ _ h5).trans (by simp)
  · exact (key _ _ _ h6).trans (by simp)
  · exact (key _ _ _ h7).trans (by simp)
  · exact (key _ _ _ h8).trans (by simp)
  · exact (key _ _ _ h9).trans (by simp)
  · exact (key _ _ _ h10).trans (by simp)
  · exact (key _ _ _ h11).trans (by simp)
  · exact (key _ _ _ h12).trans (by simp)
  · exact (key _ _ _ h13).trans (by simp)
  · exact (key _ _ _ h14).trans (by simp)
  · exact (key _ _ _ h15).trans (by simp)
  · exact (key _ _ _ h16).trans (by simp)

end HE.Frame
