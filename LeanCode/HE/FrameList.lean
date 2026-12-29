module

public import HE.FrameCands
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card

/-!
# The colour types of four points: the scripts

`run_sound`: if the script is accepted for a list that contains all further points, then the colours of all points are the
colours of the model.
-/

@[expose] public section

namespace HE.Frame

open Finset

/-- The colours of the points are the colours of the model. -/
def Found (P : Par) {N : ℕ} (c : Fin N → Fin N → ℕ) : Prop :=
  ∃ σ : Fin N → Fin N, Function.Injective σ ∧ ∀ i j, i ≠ j → c i j = modelCol P (σ i) (σ j)

/-- What the tests say about the further points. -/
structure Ctx (P : Par) (F : Fr) {N : ℕ} (c : Fin N → Fin N → ℕ) (t : Fin 4 → Fin N) : Prop where
  lt : ∀ i j, i ≠ j → c i j < P.V.length
  symm : ∀ i j, c i j = c j i
  comp : ∀ j j', (∀ i, t i ≠ j) → (∀ i, t i ≠ j') → j ≠ j' →
    comp P F (mkCand P F (vec c t j)) (mkCand P F (vec c t j')) (c j j') = true
  dist : ∀ j j', (∀ i, t i ≠ j) → (∀ i, t i ≠ j') → dist P F (mkCand P F (vec c t j)) = true →
    vec c t j = vec c t j' → j = j'

variable {P : Par} {F : Fr} {N : ℕ} {c : Fin N → Fin N → ℕ} {t : Fin 4 → Fin N}

theorem anyBelow_of {f : ℕ → Bool} : ∀ {k x : ℕ}, x < k → f x = true → anyBelow f k = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, x, h, hx => by
    simp only [anyBelow, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr (anyBelow_of h hx)
    · subst h; exact Or.inl hx

theorem allBelow_of {f : ℕ → Bool} : ∀ {k x : ℕ}, allBelow f k = true → x < k → f x = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, x, hx, h => by
    simp only [allBelow, Bool.and_eq_true] at hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact allBelow_of hx.2 h
    · subst h; exact hx.1

theorem mem_filterC (p q : Cand) (hq : compAny P F p q = true) : ∀ L : List Cand, q ∈ L → q ∈ filterC P F p L
  | [], h => absurd h (by simp)
  | x :: l, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h
      simp [filterC, hq]
    · have := mem_filterC p q hq l h
      unfold filterC
      split
      · exact List.mem_cons_of_mem _ this
      · exact this

theorem of_mem_filterC (p q : Cand) : ∀ L : List Cand, q ∈ filterC P F p L → q ∈ L
  | [], h => h
  | x :: l, h => by
    unfold filterC at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (of_mem_filterC p q l h)
    · exact List.mem_cons_of_mem _ (of_mem_filterC p q l h)

theorem countC_eq (p : Cand) : ∀ L : List Cand, countC P F p L = (filterC P F p L).length
  | [] => rfl
  | x :: l => by
    unfold countC filterC
    split
    · rw [List.length_cons, countC_eq p l]
    · exact countC_eq p l

theorem pick_mem : ∀ {k : ℕ} {L : List Cand} {p : Cand} {L' : List Cand}, pick k L = some (p, L') →
    ∀ q, q ∈ L ↔ q = p ∨ q ∈ L'
  | _, [], _, _, h => by simp [pick] at h
  | 0, x :: l, p, L', h => by
    simp only [pick, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun q => List.mem_cons
  | k + 1, x :: l, p, L', h => by
    unfold pick at h
    split at h
    · rename_i q l' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro r
      rw [List.mem_cons, List.mem_cons, pick_mem h' r]
      tauto
    · exact absurd h (by simp)

/-- The points that are not among the four points. -/
theorem card_rest (ht : Function.Injective t) : (univ.filter fun j => ∀ i, t i ≠ j).card + 4 = N := by
  have h : (univ.filter fun j => ∀ i, t i ≠ j) = univ \ univ.image t := by
    ext j
    simp
  have h4 : (univ.image t).card = 4 := by rw [card_image_of_injective _ ht]; simp
  have := card_sdiff_add_card_eq_card (subset_univ (univ.image t))
  rw [h]
  simp only [card_univ, Fintype.card_fin] at this
  omega

open Classical in
theorem card_le (S : Finset (Fin N)) (L : List Cand) (h1 : ∀ j ∈ S, mkCand P F (vec c t j) ∈ L)
    (h2 : ∀ j ∈ S, ∀ j' ∈ S, vec c t j = vec c t j' → j = j') : S.card ≤ L.length := by
  refine (card_le_card_of_injOn (fun j => mkCand P F (vec c t j)) (t := L.toFinset) ?_ ?_).trans (List.toFinset_card_le L)
  · intro j hj
    exact List.mem_toFinset.2 (h1 j hj)
  · intro j hj j' hj' e
    exact h2 j hj j' hj' (congrArg Cand.u e)

/-! ## The points of the model -/

theorem zipOk_len {b : U4} : ∀ {L : List Cand} {ms : List ℕ}, zipOk P b L ms = true → ∀ p ∈ L, ∃ k, (p, k) ∈ L.zip ms
  | [], _, _, p, hp => absurd hp (by simp)
  | x :: l, [], h, _, _ => by simp [zipOk] at h
  | x :: l, k :: ms, h, p, hp => by
    simp only [zipOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with hp | hp
    · exact ⟨k, by rw [hp]; exact List.mem_cons_self⟩
    · obtain ⟨k', hk'⟩ := zipOk_len h.2 p hp
      exact ⟨k', List.mem_cons_of_mem _ hk'⟩

theorem zipOk_mem {b : U4} : ∀ {L : List Cand} {ms : List ℕ}, zipOk P b L ms = true → ∀ p k, (p, k) ∈ L.zip ms →
    k < P.N ∧ (k ≠ b.a ∧ k ≠ b.b ∧ k ≠ b.c ∧ k ≠ b.d) ∧
      p.u = ⟨modelCol P b.a k, modelCol P b.b k, modelCol P b.c k, modelCol P b.d k⟩
  | [], _, _, _, _, hp => absurd hp (by simp)
  | x :: l, [], _, _, _, hp => absurd hp (by simp)
  | x :: l, k' :: ms, h, p, k, hp => by
    simp only [zipOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with hp | hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := h
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h2
      simp only [eqU, Bool.and_eq_true, Nat.beq_eq] at h3
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h3
      refine ⟨Nat.blt_eq.mp h1, ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩, ?_⟩
      rw [← e1, ← e2, ← e3, ← e4]
    · exact zipOk_mem h.2 p k hp

theorem rowOk_mem {p : Cand} {k : ℕ} : ∀ {L : List Cand} {ms : List ℕ}, rowOk P F p k L ms = true → ∀ q k', (q, k') ∈ L.zip ms →
    k = k' ∨ ∀ x < P.V.length, x = modelCol P k k' ∨ comp P F p q x = false
  | [], _, _, _, _, hp => absurd hp (by simp)
  | x :: l, [], _, _, _, hp => absurd hp (by simp)
  | y :: l, m :: ms, h, q, k', hq => by
    simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hq with hq | hq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      rcases h.1 with h1 | h1
      · exact Or.inl (Nat.eq_of_beq_eq_true h1)
      · right
        intro x hx
        have := allBelow_of h1 hx
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
        exact this.imp (fun h => Nat.eq_of_beq_eq_true h) id
    · exact rowOk_mem h.2 q k' hq

theorem pairsOk_mem {L0 : List Cand} {ms0 : List ℕ} : ∀ {L : List Cand} {ms : List ℕ}, pairsOk P F L0 ms0 L ms = true →
    ∀ p k, (p, k) ∈ L.zip ms → rowOk P F p k L0 ms0 = true
  | [], _, _, _, _, hp => absurd hp (by simp)
  | x :: l, [], _, _, _, hp => absurd hp (by simp)
  | y :: l, m :: ms, h, q, k', hq => by
    simp only [pairsOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with hq | hq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      exact h.1
    · exact pairsOk_mem h.2 q k' hq

/-- The four numbers as a function. -/
def ub (b : U4) : Fin 4 → ℕ := ![b.a, b.b, b.c, b.d]

theorem baseOk_iff {p : Pat} {b : U4} (hs : ∀ i j, i < P.N → j < P.N → modelCol P i j = modelCol P j i)
    (h : baseOk P p b = true) : (∀ i, ub b i < P.N) ∧ Function.Injective (ub b) ∧
      ∀ i j, i ≠ j → modelCol P (ub b i) (ub b j) = patCol p i j := by
  simp only [baseOk, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := h
  rw [Nat.blt_eq] at h1 h2 h3 h4
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · fin_cases i <;> fin_cases j <;> simp only [ub, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hij ⊢ <;>
      first | rfl | (exfalso; omega)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact e1
    · exact e2
    · exact e3
    · exact (hs _ _ h2 h1).trans e1
    · exact e4
    · exact e5
    · exact (hs _ _ h3 h1).trans e2
    · exact (hs _ _ h3 h2).trans e4
    · exact e6
    · exact (hs _ _ h4 h1).trans e3
    · exact (hs _ _ h4 h2).trans e5
    · exact (hs _ _ h4 h3).trans e6

theorem vec_apply {j : Fin N} {u : U4} (h : vec c t j = u) (i : Fin 4) : c (t i) j = ub u i := by
  subst h
  fin_cases i <;> rfl

open Classical in
theorem leaf_sound (hx : Ctx P F c t) (hN : P.N = N) (ht : Function.Injective t) {p : Pat}
    (hp : ∀ i j, i ≠ j → c (t i) (t j) = patCol p i j)
    (hs : ∀ i j, i < P.N → j < P.N → modelCol P i j = modelCol P j i) {b : U4} {ms : List ℕ} {L : List Cand}
    (hL : ∀ j, (∀ i, t i ≠ j) → mkCand P F (vec c t j) ∈ L) (hi : ∀ q ∈ L, dist P F q = true)
    (h1 : baseOk P p b = true) (h2 : zipOk P b L ms = true) (h3 : pairsOk P F L ms L ms = true) : Found P c := by
  subst hN
  obtain ⟨b1, b2, b3⟩ := baseOk_iff hs h1
  have ex : ∀ j : Fin P.N, ∃ k : Fin P.N, (∃ i, t i = j ∧ ub b i = k) ∨
      ((∀ i, t i ≠ j) ∧ (mkCand P F (vec c t j), (k : ℕ)) ∈ L.zip ms) := by
    intro j
    by_cases h : ∃ i, t i = j
    · obtain ⟨i, hi⟩ := h
      exact ⟨⟨ub b i, b1 i⟩, Or.inl ⟨i, hi, rfl⟩⟩
    · push Not at h
      obtain ⟨k, hk⟩ := zipOk_len h2 _ (hL j h)
      exact ⟨⟨k, (zipOk_mem h2 _ _ hk).1⟩, Or.inr ⟨h, hk⟩⟩
  choose σ hσ using ex
  -- a further point and one of the four points
  have mix : ∀ i j, (∀ i, t i ≠ j) → (mkCand P F (vec c t j), (σ j : ℕ)) ∈ L.zip ms →
      ub b i ≠ σ j ∧ c (t i) j = modelCol P (ub b i) (σ j) := by
    intro i j hj hk
    obtain ⟨_, ⟨n1, n2, n3, n4⟩, e⟩ := zipOk_mem h2 _ _ hk
    have e' := vec_apply (c := c) (t := t) (j := j) e i
    refine ⟨?_, e'.trans ?_⟩
    · fin_cases i
      · exact n1.symm
      · exact n2.symm
      · exact n3.symm
      · exact n4.symm
    · fin_cases i <;> rfl
  have inj' : ∀ j j', (∀ i, t i ≠ j) → (∀ i, t i ≠ j') → (mkCand P F (vec c t j), (σ j : ℕ)) ∈ L.zip ms →
      (mkCand P F (vec c t j'), (σ j' : ℕ)) ∈ L.zip ms → (σ j : ℕ) = σ j' → j = j' := by
    intro j j' hj hj' hk hk' e
    obtain ⟨_, _, e1⟩ := zipOk_mem h2 _ _ hk
    obtain ⟨_, _, e2⟩ := zipOk_mem h2 _ _ hk'
    exact hx.dist j j' hj hj' (hi _ (hL j hj)) (by
      have q1 : vec c t j = _ := e1
      have q2 : vec c t j' = _ := e2
      rw [q1, q2, e])
  refine ⟨σ, fun j j' e => ?_, fun j j' hne => ?_⟩
  · have e' : (σ j : ℕ) = σ j' := congrArg _ e
    rcases hσ j with ⟨i, hi, hb⟩ | ⟨hj, hk⟩ <;> rcases hσ j' with ⟨i', hi', hb'⟩ | ⟨hj', hk'⟩
    · have : i = i' := b2 (by rw [hb, hb', e'])
      rw [← hi, ← hi', this]
    · exact absurd (hb.trans e') (mix i j' hj' hk').1
    · exact absurd (hb'.trans e'.symm) (mix i' j hj hk).1
    · exact inj' j j' hj hj' hk hk' e'
  · rcases hσ j with ⟨i, hi, hb⟩ | ⟨hj, hk⟩ <;> rcases hσ j' with ⟨i', hi', hb'⟩ | ⟨hj', hk'⟩
    · have hii : i ≠ i' := fun e => hne (by rw [← hi, ← hi', e])
      rw [← hi, ← hi', hp i i' hii, hi, hi', ← hb, ← hb', b3 i i' hii]
    · have := (mix i j' hj' hk').2
      rw [hi, hb] at this
      exact this
    · have := (mix i' j hj hk).2
      rw [hi', hb'] at this
      rw [hx.symm, this]
      exact hs _ _ (σ j').2 (σ j).2
    · rcases rowOk_mem (pairsOk_mem h3 _ _ hk) _ _ hk' with e | e
      · exact absurd (inj' j j' hj hj' hk hk' e) hne
      · rcases e _ (hx.lt j j' hne) with e | e
        · exact e
        · rw [hx.comp j j' hj hj' hne] at e
          exact absurd e (by simp)

open Classical in
/-- The scripts. -/
theorem run_sound (hx : Ctx P F c t) (hN : P.N = N) (ht : Function.Injective t) {p : Pat}
    (hp : ∀ i j, i ≠ j → c (t i) (t j) = patCol p i j)
    (hs : ∀ i j, i < P.N → j < P.N → modelCol P i j = modelCol P j i) :
    ∀ (s : Script) (L : List Cand), run P F p s L = true → (∀ q ∈ L, dist P F q = true) →
      (∀ j, (∀ i, t i ≠ j) → mkCand P F (vec c t j) ∈ L) → Found P c := by
  intro s
  induction s with
  | few =>
    intro L h hi hL
    exfalso
    have h' := Nat.blt_eq.mp h
    have k := card_le (P := P) (F := F) (univ.filter fun j => ∀ i, t i ≠ j) L (fun j hj => hL j (mem_filter.1 hj).2)
      (fun j hj j' hj' e => hx.dist j j' (mem_filter.1 hj).2 (mem_filter.1 hj').2 (hi _ (hL j (mem_filter.1 hj).2)) e)
    have k2 := card_rest ht
    have : Nat.add L.length 4 = L.length + 4 := rfl
    omega
  | leaf b ms =>
    intro L h hi hL
    simp only [run, Bool.and_eq_true] at h
    exact leaf_sound hx hN ht hp hs hL hi h.1.1 h.1.2 h.2
  | del k s ih =>
    intro L h hi hL
    unfold run at h
    split at h
    · rename_i q L' hk
      have hm := pick_mem hk
      simp only [Bool.and_eq_true] at h
      refine ih L' h.2 (fun r hr => hi r ((hm r).2 (Or.inr hr))) fun j hj => ?_
      rcases (hm _).1 (hL j hj) with e | e
      · exfalso
        have h' := Nat.blt_eq.mp h.1
        have k := card_le (P := P) (F := F) ((univ.filter fun j => ∀ i, t i ≠ j).erase j) (filterC P F q L')
          (fun j' hj' => by
            obtain ⟨hne, hj'⟩ := mem_erase.1 hj'
            have hj'' := (mem_filter.1 hj').2
            refine mem_filterC _ _ (anyBelow_of (hx.lt j j' hne.symm) ?_) _ ?_
            · rw [← e]
              exact hx.comp j j' hj hj'' hne.symm
            · rcases (hm _).1 (hL j' hj'') with e' | e'
              · exact absurd (hx.dist j j' hj hj'' (hi _ (hL j hj)) (congrArg Cand.u (e.trans e'.symm))) hne.symm
              · exact e')
          (fun j1 h1 j2 h2 e => hx.dist j1 j2 (mem_filter.1 (mem_erase.1 h1).2).2 (mem_filter.1 (mem_erase.1 h2).2).2
            (hi _ (hL j1 (mem_filter.1 (mem_erase.1 h1).2).2)) e)
        have k2 := card_rest ht
        have k3 := card_erase_add_one (mem_filter.2 ⟨mem_univ j, hj⟩ : j ∈ univ.filter fun j => ∀ i, t i ≠ j)
        have k4 := countC_eq (P := P) (F := F) q L'
        have : Nat.add (countC P F q L') 5 = countC P F q L' + 5 := rfl
        omega
      · exact e
    · exact absurd h (by simp)
  | split k s1 s2 ih1 ih2 =>
    intro L h hi hL
    unfold run at h
    split at h
    · rename_i q L' hk
      have hm := pick_mem hk
      simp only [Bool.and_eq_true] at h
      by_cases hq : ∃ j, (∀ i, t i ≠ j) ∧ mkCand P F (vec c t j) = q
      · obtain ⟨j, hj, e⟩ := hq
        refine ih1 _ h.1 (fun r hr => ?_) fun j' hj' => ?_
        · rcases List.mem_cons.1 hr with hr | hr
          · exact hi r ((hm r).2 (Or.inl hr))
          · exact hi r ((hm r).2 (Or.inr (of_mem_filterC _ _ _ hr)))
        · by_cases hne : j = j'
          · subst hne
            rw [e]
            exact List.mem_cons_self
          · refine List.mem_cons_of_mem _ (mem_filterC _ _ (anyBelow_of (hx.lt j j' hne) ?_) _ ?_)
            · rw [← e]
              exact hx.comp j j' hj hj' hne
            · rcases (hm _).1 (hL j' hj') with e' | e'
              · exact absurd (hx.dist j j' hj hj' (hi _ (hL j hj)) (congrArg Cand.u (e.trans e'.symm))) hne
              · exact e'
      · push Not at hq
        refine ih2 L' h.2 (fun r hr => hi r ((hm r).2 (Or.inr hr))) fun j hj => ?_
        rcases (hm _).1 (hL j hj) with e | e
        · exact absurd e (hq j hj)
        · exact e
    · exact absurd h (by simp)

end HE.Frame
