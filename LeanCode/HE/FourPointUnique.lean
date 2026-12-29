module

public import HE.FourPointSlots
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# A symmetric polynomial is small if its slot sums are small

`R` is a polynomial with integer coefficients in the six inner products that does not change under the permutations of the four
points. If the list of lines passed the check `orderOk` and the sum of the coefficients of `R` in every slot is at most `δ` in absolute
value, then the sum of the absolute values of all coefficients is at most `A * δ`.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

abbrev P6 := MvPolynomial (Fin 6) ℤ

/-- The slot of an exponent. -/
def slot (e : E6) (m : Fin 6 → ℕ) : ℕ := ∑ p, m p * e.fn p

/-- The sum of the coefficients in a slot. -/
noncomputable def slotSum (e : E6) (R : P6) (w : ℕ) : ℤ := ∑ m ∈ R.support.filter (fun m : Fin 6 →₀ ℕ => slot e m = w), coeff m R

/-- The sum of the absolute values of the coefficients. -/
noncomputable def nrm (R : P6) : ℤ := ∑ m ∈ R.support, |coeff m R|

theorem rho6_bij {σ : Fin 4 → Fin 4} (hσ : σ ∈ S4) : Function.Bijective (rho6 σ) := by
  obtain ⟨ρ, hρ, -, h2⟩ := S4_bij σ hσ
  exact Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := rho6 ρ) fun p => by
    rw [← rho6_comp ρ hρ σ hσ, h2, rho6_id])

/-- The line `l` belongs to the orbit of the exponent `m`. -/
def InOrb (l : Ln) (m : Fin 6 →₀ ℕ) : Prop := ∃ τ ∈ S4, ∀ p, l.m.fn p = m (rho6 τ p)

theorem mult_imgs (e m : E6) (w : ℕ) :
    mult (imgs e) m w = (S4.map fun σ => if ∑ p, m.fn p * e.fn (rho6 σ p) = w then 1 else 0).sum := by
  rw [mult, imgs, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun σ hσ => ?_)
  change (if m.dot (e.perm σ) = w then 1 else 0) = _
  rw [E6.dot_perm m e hσ]

theorem mult_rep (e : E6) (w : ℕ) {l : Ln} {m : Fin 6 →₀ ℕ} (h : InOrb l m) : mult (imgs e) (E6.of m) w = mult (imgs e) l.m w := by
  obtain ⟨τ, hτ, h⟩ := h
  have e2 := ((S4_right τ hτ).map fun σ => if ∑ p, l.m.fn p * e.fn (rho6 σ p) = w then 1 else 0).sum_eq
  rw [mult_imgs, mult_imgs, ← e2, List.map_map]
  have : ∀ σ ∈ S4, ∑ p, (E6.of m).fn p * e.fn (rho6 σ p) = ∑ p, l.m.fn p * e.fn (rho6 (σ ∘ τ) p) := by
    intro σ hσ
    rw [E6.fn_of, ← (Equiv.ofBijective _ (rho6_bij hτ)).sum_comp]
    exact sum_congr rfl fun p _ => by rw [h p, rho6_comp σ hσ τ hτ]; rfl
  refine congrArg List.sum (List.map_congr_left fun σ hσ => ?_)
  rw [this σ hσ]
  rfl

section

variable {e : E6} {R : P6} (hsym : ∀ σ ∈ S4, rename (rho6 σ) R = R)

include hsym

theorem coeff_perm {σ : Fin 4 → Fin 4} (hσ : σ ∈ S4) {m n : Fin 6 →₀ ℕ} (h : ∀ p, n p = m (rho6 σ p)) : coeff m R = coeff n R := by
  have : m = n.mapDomain (rho6 σ) := by
    ext q
    obtain ⟨p, rfl⟩ := (rho6_bij hσ).2 q
    rw [Finsupp.mapDomain_apply (rho6_bij hσ).1, h]
  rw [this]
  conv_lhs => rw [← hsym σ hσ]
  exact coeff_rename_mapDomain _ (rho6_bij hσ).1 _ _

theorem slot_perm {σ : Fin 4 → Fin 4} (hσ : σ ∈ S4) (w : ℕ) :
    ∑ m ∈ R.support, (if ∑ p, m p * e.fn (rho6 σ p) = w then coeff m R else 0) = slotSum e R w := by
  rw [slotSum, sum_filter]
  have hi := (rho6_bij hσ).1
  refine sum_bij (fun m _ => m.mapDomain (rho6 σ)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_support_iff] at hm ⊢
    rwa [coeff_perm hsym hσ (n := m) fun p => (Finsupp.mapDomain_apply hi _ _).symm]
  · intro m _ n _ h
    exact Finsupp.mapDomain_injective hi h
  · intro m hm
    refine ⟨Finsupp.equivFunOnFinite.symm fun p => m (rho6 σ p), ?_, ?_⟩
    · rw [mem_support_iff] at hm ⊢
      rwa [← coeff_perm hsym hσ (m := m) fun p => rfl]
    · ext q
      obtain ⟨p, rfl⟩ := (rho6_bij hσ).2 q
      rw [Finsupp.mapDomain_apply hi]
      rfl
  · intro m _
    have h1 : slot e (m.mapDomain (rho6 σ)) = ∑ p, m p * e.fn (rho6 σ p) := by
      rw [slot, ← (Equiv.ofBijective _ (rho6_bij hσ)).sum_comp]
      exact sum_congr rfl fun p _ => by rw [Equiv.ofBijective_apply, Finsupp.mapDomain_apply hi]
    rw [h1, coeff_perm hsym hσ (n := m) fun p => (Finsupp.mapDomain_apply hi _ _).symm]

/-- The sum of the coefficients with the multiplicities of a slot is `24` times the slot sum. -/
theorem sum_mult (w : ℕ) : ∑ m ∈ R.support, coeff m R * mult (imgs e) (E6.of m) w = 24 * slotSum e R w := by
  have h : ∀ m : Fin 6 →₀ ℕ, coeff m R * (mult (imgs e) (E6.of m) w : ℤ)
      = (S4.map fun σ => if ∑ p, m p * e.fn (rho6 σ p) = w then coeff m R else 0).sum := by
    intro m
    rw [mult_imgs, E6.fn_of, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun σ _ => by simp only [Function.comp]; split_ifs <;> simp)
  have h2 : ∀ l : List (Fin 4 → Fin 4), (∀ σ ∈ l, σ ∈ S4) →
      ∑ m ∈ R.support, (l.map fun σ => if ∑ p, m p * e.fn (rho6 σ p) = w then coeff m R else 0).sum = l.length * slotSum e R w := by
    intro l
    induction l with
    | nil => simp
    | cons σ l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, sum_add_distrib]
      rw [ih fun τ hτ => hl τ (by simp [hτ]), slot_perm hsym (hl σ (by simp))]
      push_cast [List.length_cons]
      ring
  rw [sum_congr rfl fun m _ => h m, h2 S4 fun _ h => h, S4_length]
  rfl

set_option maxHeartbeats 400000 in
open Classical in
/-- The bounds for the lines. -/
theorem mass_le {E : List E6} (hlen : E.length = 24)
    (hmr : ∀ (w : ℕ) (l : Ln) (m : Fin 6 →₀ ℕ), InOrb l m → mult E (E6.of m) w = mult E l.m w)
    (hsum : ∀ w, ∑ m ∈ R.support, coeff m R * mult E (E6.of m) w = 24 * slotSum e R w)
    {h : ℕ} {δ : ℤ} (hδ : ∀ w, |slotSum e R w| ≤ δ) (hE : 24 < 2 ^ h) : ∀ (T done : List Ln),
    (∀ m ∈ R.support, ∃ l, (l ∈ T ∨ l ∈ done) ∧ InOrb l m) → T.Pairwise (fun l l' => ∀ e' ∈ E, l'.m.dot e' ≠ l.w) →
    (run2 h E T (psum (2 ^ h) (terms E done))).isSome → 24 * ((T.map fun l => l.a).sum + (done.map fun l => l.a).sum) < 2 ^ h →
    (∀ l ∈ done, ∑ m ∈ R.support with InOrb l m, |coeff m R| ≤ l.a * δ) → ∀ l ∈ T, ∑ m ∈ R.support with InOrb l m, |coeff m R| ≤ l.a * δ
  | [], _, _, _, _, _, _ => by simp
  | l :: T, done, hrep, hp, hr, hs, hd => by
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.sum_cons] at hs
    obtain ⟨h1, h2⟩ := run2_cons h E l T done (by rw [hlen]; omega) (by rw [hlen]; exact hE) hr
    have hl : ∑ m ∈ R.support with InOrb l m, |coeff m R| ≤ l.a * δ := by
      set μ := mult E l.m l.w
      -- the part of the orbit of the line
      have a1 : ∑ m ∈ R.support with InOrb l m, coeff m R * (mult E (E6.of m) l.w : ℤ) = μ * ∑ m ∈ R.support with InOrb l m, coeff m R := by
        rw [mul_sum]
        exact sum_congr rfl fun m hm => by rw [hmr l.w l m (mem_filter.1 hm).2, mul_comm]
      have a2 : |∑ m ∈ R.support with InOrb l m, coeff m R| = ∑ m ∈ R.support with InOrb l m, |coeff m R| := by
        have hc : ∀ m ∈ R.support.filter (fun m => InOrb l m), coeff m R = coeff (Finsupp.equivFunOnFinite.symm l.m.fn) R := by
          intro m hm
          obtain ⟨τ, hτ, h⟩ := (mem_filter.1 hm).2
          exact coeff_perm hsym hτ fun p => h p
        rw [sum_congr rfl hc, sum_congr rfl fun m hm => congrArg abs (hc m hm), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      -- the other orbits
      have a3 : ∑ m ∈ R.support with ¬ InOrb l m, |coeff m R| * (mult E (E6.of m) l.w : ℤ)
          ≤ δ * (done.map fun l' => l'.a * mult E l'.m l.w).sum := by
        have b1 : ∀ m ∈ R.support.filter (fun m => ¬ InOrb l m), |coeff m R| * (mult E (E6.of m) l.w : ℤ)
            ≤ (done.map fun l' => if InOrb l' m then |coeff m R| * (mult E l'.m l.w : ℤ) else 0).sum := by
          intro m hm
          rw [mem_filter] at hm
          have hnn : ∀ x ∈ done.map (fun l' => if InOrb l' m then |coeff m R| * (mult E l'.m l.w : ℤ) else 0), 0 ≤ x := by
            intro x hx
            obtain ⟨l', -, rfl⟩ := List.mem_map.1 hx
            split_ifs
            · exact mul_nonneg (abs_nonneg _) (Int.natCast_nonneg _)
            · exact le_rfl
          obtain ⟨l', hl', hrl⟩ := hrep m hm.1
          rcases hl' with hl' | hl'
          · rcases List.mem_cons.1 hl' with rfl | hl'
            · exact absurd hrl hm.2
            · have : mult E (E6.of m) l.w = 0 := by
                rw [hmr l.w l' m hrl, mult]
                refine List.sum_eq_zero fun x hx => ?_
                obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
                exact if_neg (hp.1 l' hl' e' he')
              rw [this, Nat.cast_zero, mul_zero]
              exact List.sum_nonneg hnn
          · refine le_trans (le_of_eq ?_) (List.single_le_sum hnn _ (List.mem_map.2 ⟨l', hl', rfl⟩))
            rw [if_pos hrl, hmr l.w l' m hrl]
        refine (sum_le_sum b1).trans ?_
        have b2 : ∀ L : List Ln, (∀ l' ∈ L, l' ∈ done) → ∑ m ∈ R.support with ¬ InOrb l m,
            (L.map fun l' => if InOrb l' m then |coeff m R| * (mult E l'.m l.w : ℤ) else 0).sum
              ≤ δ * (L.map fun l' => l'.a * mult E l'.m l.w).sum := by
          intro L
          induction L with
          | nil => simp
          | cons l' L ih =>
            intro hL
            simp only [List.map_cons, List.sum_cons, sum_add_distrib]
            have i1 := ih fun x hx => hL x (by simp [hx])
            have i2 := hd l' (hL l' (by simp))
            have i3 : ∑ m ∈ R.support with ¬ InOrb l m, (if InOrb l' m then |coeff m R| * (mult E l'.m l.w : ℤ) else 0)
                ≤ (∑ m ∈ R.support with InOrb l' m, |coeff m R|) * mult E l'.m l.w := by
              rw [sum_mul, sum_filter (s := R.support) (p := fun m => InOrb l' m)]
              refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => ?_)
              split_ifs
              · exact mul_nonneg (abs_nonneg _) (Int.natCast_nonneg _)
              · exact le_rfl
            have i4 : (0 : ℤ) ≤ mult E l'.m l.w := Int.natCast_nonneg _
            have i5 := mul_le_mul_of_nonneg_right i2 i4
            push_cast
            push_cast at i1
            nlinarith
        exact b2 done fun _ h => h
      have a4 := hsum l.w
      rw [← sum_filter_add_sum_filter_not R.support (fun m => InOrb l m), a1] at a4
      have a5 : |∑ m ∈ R.support with ¬ InOrb l m, coeff m R * (mult E (E6.of m) l.w : ℤ)|
          ≤ ∑ m ∈ R.support with ¬ InOrb l m, |coeff m R| * (mult E (E6.of m) l.w : ℤ) := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun m _ => ?_))
        rw [abs_mul, Nat.abs_cast]
      have a6 : (μ : ℤ) * ∑ m ∈ R.support with InOrb l m, |coeff m R| ≤ δ * (l.a * μ) := by
        rw [← a2, ← Nat.abs_cast μ, ← abs_mul]
        have c1 : (μ : ℤ) * ∑ m ∈ R.support with InOrb l m, coeff m R
            = 24 * slotSum e R l.w - ∑ m ∈ R.support with ¬ InOrb l m, coeff m R * (mult E (E6.of m) l.w : ℤ) := by linarith
        rw [c1]
        have c2 := abs_sub (24 * slotSum e R l.w) (∑ m ∈ R.support with ¬ InOrb l m, coeff m R * (mult E (E6.of m) l.w : ℤ))
        have c3 : |24 * slotSum e R l.w| ≤ 24 * δ := by rw [abs_mul]; simpa using hδ l.w
        have c4 : (24 + ((done.map fun l' => l'.a * mult E l'.m l.w).sum : ℤ)) ≤ l.a * μ := by exact_mod_cast h1
        have c5 := mul_le_mul_of_nonneg_left c4 hδ0
        rw [Nat.abs_cast]
        push_cast at a3 c5 ⊢
        linarith
      have hμ : (0 : ℤ) < μ := by
        have : μ ≠ 0 := by intro h0; rw [h0] at h1; omega
        exact_mod_cast Nat.pos_of_ne_zero this
      refine le_of_mul_le_mul_left ?_ hμ
      calc _ ≤ _ := a6
        _ = _ := by ring
    intro l' hl'
    have key := mass_le hlen hmr hsum hδ hE T (l :: done) (fun m hm => ?_) hp.2 h2 (by rw [List.map_cons, List.sum_cons]; omega) (fun x hx => ?_)
    · rcases List.mem_cons.1 hl' with rfl | hl'
      · exact hl
      · exact key l' hl'
    · obtain ⟨x, hx, hxm⟩ := hrep m hm
      refine ⟨x, ?_, hxm⟩
      simp only [List.mem_cons] at hx ⊢
      tauto
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hl
      · exact hd x hx

end

/-- The sum of the absolute values of the coefficients is at most `A` times the largest slot sum. -/
theorem nrm_le {D r h A : ℕ} {e : E6} {L : List Ln} (hok : orderOk D r h e L A = true) {R : P6}
    (hsym : ∀ σ ∈ S4, rename (rho6 σ) R = R) (hdeg : R.totalDegree ≤ D) {δ : ℤ} (hδ : ∀ w, |slotSum e R w| ≤ δ) : nrm R ≤ A * δ := by
  classical
  simp only [orderOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  have h3 : suma L 0 = A := Nat.eq_of_beq_eq_true h3
  have h4 : 24 * A < 2 ^ h := by simpa [Nat.blt_eq] using h4
  have hA : (L.map fun l => l.a).sum = A := by rw [← h3, suma_eq, zero_add]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  have hrep : ∀ m ∈ R.support, ∃ l ∈ L, InOrb l m := by
    intro m hm
    cases hc : codes r L 0 with
    | none => rw [hc] at h5; simp at h5
    | some u =>
      rw [hc] at h5
      obtain ⟨l, hl, σ, hσ, h⟩ := cover_spec hc h5 m (by
        refine le_trans (le_of_eq ?_) ((le_totalDegree hm).trans hdeg)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)])
      exact ⟨l, hl, σ, hσ, h⟩
  have hp := (run1_spec (imgs e) L 0 h1).1
  by_cases h24 : L = []
  · have : R.support = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro m hm
      obtain ⟨l, hl, _⟩ := hrep m hm
      rw [h24] at hl; simp at hl
    rw [nrm, this, sum_empty]
    positivity
  have h24' : 24 < 2 ^ h := by
    obtain ⟨l, T, hlT⟩ := List.exists_cons_of_ne_nil (by simpa using h24 : L.reverse ≠ [])
    have hm : l ∈ L := by rw [← List.mem_reverse, hlT]; simp
    by_contra hcon
    -- the first line that is read has a bound of at least 24 divided by at most 24
    have hAle : l.a ≤ A := by rw [← hA]; exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨l, hm, rfl⟩)
    rw [hlT, run2] at h2
    cases hb : Nat.ble (Nat.add 24 (Nat.mod (Nat.shiftRight 0 (Nat.mul h l.w)) (Nat.pow 2 h)))
        (Nat.mul l.a (Nat.mod (Nat.shiftRight (orb h l.m (imgs e) 0) (Nat.mul h l.w)) (Nat.pow 2 h))) with
    | false => rw [hb] at h2; simp at h2
    | true =>
      have h6 := Nat.le_of_ble_eq_true hb
      have h7 : 24 + 0 >>> (h * l.w) % 2 ^ h ≤ l.a * (orb h l.m (imgs e) 0 >>> (h * l.w) % 2 ^ h) := h6
      have h8 : orb h l.m (imgs e) 0 >>> (h * l.w) % 2 ^ h < 2 ^ h := Nat.mod_lt _ (by positivity)
      have h9 : l.a ≠ 0 := by rintro h0; rw [h0] at h7; omega
      have h10 : 1 ≤ A := by omega
      omega
  have hall := mass_le hsym (E := imgs e) (by rw [imgs, List.length_map, S4_length]) (fun w l m h => mult_rep e w h) (sum_mult hsym) hδ h24' L.reverse [] (fun m hm => by
    obtain ⟨l, hl, h⟩ := hrep m hm
    exact ⟨l, Or.inl (by simpa using hl), h⟩) (by
      rw [List.pairwise_reverse]
      exact hp) (by simpa [psum, terms] using h2) (by simpa [List.map_reverse, List.sum_reverse, hA] using h4) (by simp)
  have : ∀ L' : List Ln, (∀ l ∈ L', l ∈ L) → ∑ m ∈ R.support with ∃ l ∈ L', InOrb l m, |coeff m R| ≤ (L'.map fun l => l.a).sum * δ := by
    intro L'
    induction L' with
    | nil => simp
    | cons l L' ih =>
      intro hL
      have i1 := ih fun x hx => hL x (by simp [hx])
      have i2 := hall l (by simpa using hL l (by simp))
      have i3 : ∑ m ∈ R.support with ∃ l' ∈ l :: L', InOrb l' m, |coeff m R|
          ≤ ∑ m ∈ R.support with InOrb l m, |coeff m R| + ∑ m ∈ R.support with ∃ l' ∈ L', InOrb l' m, |coeff m R| := by
        rw [← sum_union_inter]
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
        intro m
        simp only [mem_filter, mem_union, List.mem_cons, exists_eq_or_imp]
        tauto
      rw [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      linarith
  have h6 := this L fun _ h => h
  rw [hA] at h6
  refine le_trans (le_of_eq ?_) h6
  rw [nrm]
  refine (sum_congr ?_ fun _ _ => rfl)
  rw [filter_true_of_mem hrep]

end HE.FP
