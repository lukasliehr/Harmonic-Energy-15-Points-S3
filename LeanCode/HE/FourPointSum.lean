module

public import HE.FourPointRel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-!
# Sums over four distinct points

`Q4 g F` is the sum of `F t` over all ordered choices of four distinct points, where `t` is the table of the inner products
of the four points. The sum does not change if the four points are permuted, so the sum over all permutations gives `24`
times the sum. The second part splits sums over pairs of pairs by the number of common points.
-/

@[expose] public section

namespace HE.FP

open Finset

/-! ## Permutations -/

theorem act_act {A : Type} (t : Tb A) (σ τ : Fin 4 → Fin 4) : act (act t σ) τ = act t (σ ∘ τ) := rfl

theorem S4_left : ∀ τ ∈ S4, (S4.map fun σ => τ ∘ σ).Perm S4 := by decide +kernel

theorem S4_bij : ∀ τ ∈ S4, ∃ ρ ∈ S4, τ ∘ ρ = id ∧ ρ ∘ τ = id := by decide +kernel

theorem S4_length : S4.length = 24 := rfl

section ring

variable {A : Type} [CommRing A]

theorem sumA_eq (l : List A) : sumA l = l.sum := by
  induction l with
  | nil => simp [sumA]
  | cons x l ih => simp [sumA, ih]

theorem pw_eq (x : A) (n : ℕ) : pw x n = x ^ n := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [pw, ih, pow_succ']

theorem symm_act (F : Tb A → A) (t : Tb A) {τ : Fin 4 → Fin 4} (hτ : τ ∈ S4) : symm F (act t τ) = symm F t := by
  unfold symm
  rw [sumA_eq, sumA_eq]
  have := (S4_left τ hτ).map fun σ => F (act t σ)
  rw [List.map_map] at this
  exact this.sum_eq

/-- The sum over all permutations of a function that does not change under the permutations in `H`. -/
theorem symm_coset (F : Tb A → A) (t : Tb A) (G H : List (Fin 4 → Fin 4))
    (hS : S4.Perm (G.flatMap fun g => H.map fun h => g ∘ h)) (hF : ∀ h ∈ H, ∀ g, F (act t (g ∘ h)) = F (act t g)) :
    symm F t = H.length * (G.map fun g => F (act t g)).sum := by
  unfold symm
  rw [sumA_eq, (hS.map _).sum_eq]
  clear hS
  induction G with
  | nil => simp
  | cons g G ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, mul_add, List.map_map,
      show H.map ((fun σ => F (act t σ)) ∘ fun h => g ∘ h) = H.map fun _ => F (act t g) from List.map_congr_left fun h hh => hF h hh g,
      List.map_const', List.sum_replicate, nsmul_eq_mul]

end ring

/-! ## Four distinct points -/

variable {N : ℕ}

/-- The table of the four points `φ 0, …, φ 3`. -/
def tb (g : Fin N → Fin N → ℝ) (φ : Fin 4 → Fin N) : Tb ℝ := fun i j => g (φ i) (φ j)

theorem act_tb (g : Fin N → Fin N → ℝ) (φ : Fin 4 → Fin N) (σ : Fin 4 → Fin 4) : act (tb g φ) σ = tb g (φ ∘ σ) := rfl

/-- The sum over all choices of four distinct points. -/
def Q4 (g : Fin N → Fin N → ℝ) (F : Tb ℝ → ℝ) : ℝ := ∑ φ : Fin 4 → Fin N with Function.Injective φ, F (tb g φ)

theorem Q4_act (g : Fin N → Fin N → ℝ) (F : Tb ℝ → ℝ) {σ : Fin 4 → Fin 4} (hσ : σ ∈ S4) :
    Q4 g (fun t => F (act t σ)) = Q4 g F := by
  obtain ⟨ρ, -, h₁, h₂⟩ := S4_bij σ hσ
  unfold Q4
  refine Finset.sum_bij' (fun φ _ => φ ∘ σ) (fun φ _ => φ ∘ ρ) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [mem_filter] at hφ ⊢
    exact ⟨mem_univ _, hφ.2.comp (Function.LeftInverse.injective (g := ρ) fun x => congrFun h₂ x)⟩
  · intro φ hφ
    rw [mem_filter] at hφ ⊢
    exact ⟨mem_univ _, hφ.2.comp (Function.LeftInverse.injective (g := σ) fun x => congrFun h₁ x)⟩
  · intro φ _; simp only [Function.comp_assoc, h₁, Function.comp_id]
  · intro φ _; simp only [Function.comp_assoc, h₂, Function.comp_id]
  · intro φ _; rfl

theorem Q4_add (g : Fin N → Fin N → ℝ) (F G : Tb ℝ → ℝ) : Q4 g (fun t => F t + G t) = Q4 g F + Q4 g G := sum_add_distrib

theorem Q4_sub (g : Fin N → Fin N → ℝ) (F G : Tb ℝ → ℝ) : Q4 g (fun t => F t - G t) = Q4 g F - Q4 g G := sum_sub_distrib _ _

theorem Q4_mul (g : Fin N → Fin N → ℝ) (c : ℝ) (F : Tb ℝ → ℝ) : Q4 g (fun t => c * F t) = c * Q4 g F := (mul_sum _ _ _).symm

theorem Q4_sumA {α : Type} (g : Fin N → Fin N → ℝ) (F : α → Tb ℝ → ℝ) (l : List α) :
    Q4 g (fun t => sumA (l.map fun a => F a t)) = (l.map fun a => Q4 g (F a)).sum := by
  induction l with
  | nil => simp [Q4, sumA]
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih, ← Q4_add]; rfl

theorem Q4_symm (g : Fin N → Fin N → ℝ) (F : Tb ℝ → ℝ) : Q4 g (symm F) = 24 * Q4 g F := by
  have : Q4 g (symm F) = (S4.map fun σ => Q4 g fun t => F (act t σ)).sum := Q4_sumA g (fun σ t => F (act t σ)) S4
  rw [this, List.map_congr_left (g := fun _ => Q4 g F) fun σ hσ => Q4_act g F hσ, List.map_const', List.sum_replicate, S4_length,
    nsmul_eq_mul]
  norm_num

/-! ## Nested sums -/

/-- Four points as a function. -/
def tup (i j k l : Fin N) : Fin 4 → Fin N
  | 0 => i
  | 1 => j
  | 2 => k
  | 3 => l

theorem tup_injective {i j k l : Fin N} :
    Function.Injective (tup i j k l) ↔ (j ≠ i) ∧ (k ≠ i ∧ k ≠ j) ∧ (l ≠ i ∧ l ≠ j ∧ l ≠ k) := by
  constructor
  · intro h
    refine ⟨fun e => ?_, ⟨fun e => ?_, fun e => ?_⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact absurd (h (a₁ := 1) (a₂ := 0) e) (by decide)
    · exact absurd (h (a₁ := 2) (a₂ := 0) e) (by decide)
    · exact absurd (h (a₁ := 2) (a₂ := 1) e) (by decide)
    · exact absurd (h (a₁ := 3) (a₂ := 0) e) (by decide)
    · exact absurd (h (a₁ := 3) (a₂ := 1) e) (by decide)
    · exact absurd (h (a₁ := 3) (a₂ := 2) e) (by decide)
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ a b e
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd e (by first | assumption | (apply Ne.symm; assumption))

/-- The functions on `Fin 4` are the quadruples. -/
def tupEquiv : (Fin N × Fin N × Fin N × Fin N) ≃ (Fin 4 → Fin N) where
  toFun p := tup p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun φ := (φ 0, φ 1, φ 2, φ 3)
  left_inv _ := rfl
  right_inv φ := by funext i; fin_cases i <;> rfl

/-- The points different from `i` and `j`. -/
def out (i j : Fin N) : Finset (Fin N) := univ.filter fun k => k ≠ i ∧ k ≠ j

theorem sum_injective (G : (Fin 4 → Fin N) → ℝ) :
    ∑ φ : Fin 4 → Fin N with Function.Injective φ, G φ
      = ∑ i, ∑ j with j ≠ i, ∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, G (tup i j k l) := by
  rw [sum_filter, ← tupEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  split_ifs with hij
  · rw [out, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have : (out i j).erase k = univ.filter fun l => l ≠ i ∧ l ≠ j ∧ l ≠ k := by
        ext l; simp only [out, mem_erase, mem_filter, mem_univ, true_and]; tauto
      rw [out] at this
      rw [this, sum_filter]
      refine sum_congr rfl fun l _ => ?_
      refine if_congr ?_ rfl rfl
      change Function.Injective (tup i j k l) ↔ _
      rw [tup_injective]
      tauto
    · refine sum_eq_zero fun l _ => if_neg ?_
      change ¬ Function.Injective (tup i j k l)
      rw [tup_injective]
      tauto
  · refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => if_neg ?_
    change ¬ Function.Injective (tup i j k l)
    rw [tup_injective]
    tauto

theorem Q4_eq (g : Fin N → Fin N → ℝ) (F : Tb ℝ → ℝ) :
    Q4 g F = ∑ i, ∑ j with j ≠ i, ∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, F (tb g (tup i j k l)) :=
  sum_injective fun φ => F (tb g φ)

theorem card_out {i j : Fin N} (h : j ≠ i) : (out i j).card = N - 2 := by
  have : out i j = (univ.erase i).erase j := by ext k; simp only [out, mem_filter, mem_univ, mem_erase]; tauto
  rw [this, card_erase_of_mem (by simp [h]), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

theorem card_out_erase {i j k : Fin N} (h : j ≠ i) (hk : k ∈ out i j) : ((out i j).erase k).card = N - 3 := by
  rw [card_erase_of_mem hk, card_out h]
  omega

/-- The sum over the ordered pairs of distinct points, split by the common points with the pair `i, j`. -/
theorem sum_pairs {i j : Fin N} (h : j ≠ i) (f : Fin N → Fin N → ℝ) :
    ∑ k, ∑ l with l ≠ k, f k l
      = ∑ k ∈ out i j, ∑ l ∈ (out i j).erase k, f k l + ∑ l ∈ out i j, (f i l + f j l + f l i + f l j) + (f i j + f j i) := by
  have hu : (univ : Finset (Fin N)) = insert i (insert j (out i j)) := by
    ext k; simp only [out, mem_insert, mem_filter, mem_univ, true_and]; tauto
  have hi : i ∉ insert j (out i j) := by simp [out, h.symm]
  have hj : j ∉ out i j := by simp [out]
  have h1 : (univ.filter fun l => l ≠ i) = insert j (out i j) := by
    ext k; simp only [out, mem_insert, mem_filter, mem_univ, true_and]
    by_cases hk : k = j
    · simp [hk, h]
    · simp [hk]
  have h2 : (univ.filter fun l => l ≠ j) = insert i (out i j) := by
    ext k; simp only [out, mem_insert, mem_filter, mem_univ, true_and]
    by_cases hk : k = i
    · simp [hk, h.symm]
    · simp [hk]
  have h3 : ∀ k ∈ out i j, (univ.filter fun l => l ≠ k) = insert i (insert j ((out i j).erase k)) := by
    intro k hk
    simp only [out, mem_filter, mem_univ, true_and] at hk
    ext l; simp only [out, mem_insert, mem_filter, mem_univ, true_and, mem_erase]
    by_cases hl : l = i
    · simp [hl, hk.1.symm]
    · by_cases hl' : l = j
      · simp [hl', hk.2.symm]
      · simp [hl, hl']
  have h4 : ∀ k ∈ out i j, ∑ l with l ≠ k, f k l = f k i + f k j + ∑ l ∈ (out i j).erase k, f k l := by
    intro k hk
    rw [h3 k hk, sum_insert, sum_insert, add_assoc]
    · intro hh; exact hj (mem_of_mem_erase hh)
    · simp [out, h.symm]
  rw [show (∑ k, ∑ l with l ≠ k, f k l) = ∑ k ∈ insert i (insert j (out i j)), ∑ l with l ≠ k, f k l by rw [← hu],
    sum_insert hi, sum_insert hj, h1, h2, sum_insert hj, sum_insert (by simp [out]), sum_congr rfl h4]
  simp only [sum_add_distrib]
  ring

end HE.FP
