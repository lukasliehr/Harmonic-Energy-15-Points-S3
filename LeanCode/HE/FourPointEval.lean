module

public import HE.FourPointFast
public import HE.FourPointMain

/-!
# The fast evaluation gives the value of the identity

`value b e C` of `HE.FourPointFast` is the value of the four-point identity, summed over the permutations of the points, at the point
`t_p = 2 ^ (b * e_p)`.
-/

@[expose] public section

namespace HE.FP

/-! ## Linear combinations -/

theorem dot_eq (w : ℕ) : ∀ (F : List ℤ) (P p n : ℕ), dot w (Nat.pow 2 w) F P p n = p - n + lcd w 0 F P
  | [], _, p, n => by simp [dot, lcd, Int.subNatNat_eq_coe]
  | .ofNat x :: F, P, p, n => by
    rw [dot, dot_eq w F, lcd]
    change ((p + x * (P % 2 ^ w) : ℕ) : ℤ) - n + lcd w 0 F (P >>> w) = p - n + ((((P % 2 ^ w : ℕ) : ℤ) - 0 : ℤ) * (x : ℤ) + _)
    push_cast
    ring
  | .negSucc x :: F, P, p, n => by
    rw [dot, dot_eq w F, lcd]
    change (p : ℤ) - ((n + (x + 1) * (P % 2 ^ w) : ℕ) : ℤ) + lcd w 0 F (P >>> w)
      = p - n + ((((P % 2 ^ w : ℕ) : ℤ) - 0 : ℤ) * (Int.negSucc x) + _)
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem lcd_off {A : Type} [CommRing A] (w : ℕ) (off : ℤ) : ∀ (F : List A) (P : ℕ), lcd w off F P = lcd w 0 F P - off * sumA F
  | [], _ => by simp [lcd, sumA]
  | x :: F, P => by
    rw [lcd, lcd, sumA, lcd_off w off F]
    push_cast
    ring

theorem dot_sub (w : ℕ) (F : List ℤ) (P : ℕ) : dot w (Nat.pow 2 w) F P 0 0 - ofs w * sumA F = lcd w (ofs w) F P := by
  rw [dot_eq, lcd_off w (ofs w)]
  simp

theorem sumA_tail (F : List ℤ) : sumA F - F.headD 0 = sumA F.tail := by
  cases F with
  | nil => simp [sumA]
  | cons x F => simp [sumA]

theorem pcols_eq (w : ℕ) : ∀ (Ps : List ℕ) (F G : List ℤ) (S T x y z : ℤ), S = sumA F → T = sumA G →
    pcols w (Nat.pow 2 w) (ofs w) Ps F G S T x y z
      = (x + bil w (ofs w) F G Ps, y + bil w (ofs w) F F Ps, z + bil w (ofs w) G G Ps)
  | [], F, G, S, T, x, y, z, _, _ => by simp [pcols, bil]
  | P :: Ps, F, G, S, T, x, y, z, hS, hT => by
    rw [pcols, pcols_eq w Ps _ _ _ _ _ _ _ (by rw [hS, sumA_tail]) (by rw [hT, sumA_tail]), hS, hT, dot_sub, dot_sub]
    simp only [bil, add_assoc]

theorem scols_eq (w : ℕ) : ∀ (Ps : List ℕ) (F : List ℤ) (S x : ℤ), S = sumA F →
    scols w (Nat.pow 2 w) (ofs w) Ps F S x = x + bil w (ofs w) F F Ps
  | [], F, S, x, _ => by simp [scols, bil]
  | P :: Ps, F, S, x, hS => by
    rw [scols, scols_eq w Ps _ _ _ (by rw [hS, sumA_tail]), hS, dot_sub]
    simp only [bil, add_assoc]

theorem pt_eq (b e : ℕ) : pt b e = (2 : ℤ) ^ (b * e) := by
  change ((2 ^ (b * e) : ℕ) : ℤ) = _
  push_cast
  rfl

theorem pt_zero (b : ℕ) : pt b 0 = 1 := by rw [pt_eq]; simp

theorem isTb_Tab (b : ℕ) (e : E6) : IsTb (Tab b e) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold Tab; congr 1; fin_cases i <;> fin_cases j <;> rfl
  · unfold Tab; rw [show e.at i i = 0 by fin_cases i <;> rfl, pt_zero]

theorem Tab_perm (b : ℕ) (e : E6) (g : Fin 4 → Fin 4) : Tab b (e.perm g) = act (Tab b e) g := by
  have h1 : ∀ i, e.at i i = 0 := fun i => by fin_cases i <;> rfl
  have h2 : ∀ i j, e.at i j = e.at j i := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  funext i j
  change pt b _ = pt b _
  congr 1
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h1 _).symm | exact h2 _ _

theorem Kt_eq (b : ℕ) (e : E6) : Kt b e = Tab b e := by
  funext i j
  unfold Kt Tab
  split_ifs with h
  · rw [h, show e.at j j = 0 by fin_cases j <;> rfl, pt_zero]
  · rw [e.at_eq i j h, pt_eq, pow_mul]

/-! ## Kernels around a pair -/

theorem pfF_eq (b : ℕ) (eps : Bool) (s a h : ℕ) (f : ℕ × ℕ × ℕ) : pfF b eps s a h f = pfn eps (pt b s) (pt b a) (pt b h) f := by
  obtain ⟨p, q, r⟩ := f
  cases eps
  · change Int.subNatNat (2 ^ (b * (r * s + (p * a + q * h)))) (2 ^ (b * (r * s + (q * a + p * h)))) = _
    simp only [pfn, pw_eq, pt_eq, Int.subNatNat_eq_coe, cond_false]
    push_cast
    ring
  · change ((2 ^ (b * (r * s + (p * a + q * h))) + 2 ^ (b * (r * s + (q * a + p * h))) : ℕ) : ℤ) = _
    simp only [pfn, pw_eq, pt_eq, cond_true]
    push_cast
    ring

theorem pairF_eq (N b : ℕ) (B : PB) (E : E6) :
    pairF N b B E = 2 * (pairP N B (Tab b E) + pairP N B (act (Tab b E) (mk4 0 1 3 2))) := by
  have hf : ∀ s a h, pfF b B.eps s a h = pfn B.eps (pt b s) (pt b a) (pt b h) := fun s a h => funext (pfF_eq b B.eps s a h)
  unfold pairF
  rw [pcols_eq _ _ _ _ _ _ _ _ _ rfl rfl]
  simp only [hf, zero_add]
  have h1 : pairP N B (act (Tab b E) (mk4 0 1 3 2)) = wt (pt b E.x0) B.wt *
      ((((N - 3 : ℕ) : ℤ) : ℤ) * (cheb (cc (pt b E.x0) (pt b E.x2) (pt b E.x1) (pt b E.x4) (pt b E.x3) (pt b E.x5))
        (rr (pt b E.x0) (pt b E.x2) (pt b E.x4) * rr (pt b E.x0) (pt b E.x1) (pt b E.x3)) B.m).1 *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x2) (pt b E.x4))) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x1) (pt b E.x3))) B.cols
      + pw (rr (pt b E.x0) (pt b E.x2) (pt b E.x4)) B.m *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x2) (pt b E.x4))) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x2) (pt b E.x4))) B.cols) := rfl
  have h2 : pairP N B (Tab b E) = wt (pt b E.x0) B.wt *
      ((((N - 3 : ℕ) : ℤ) : ℤ) * (cheb (cc (pt b E.x0) (pt b E.x1) (pt b E.x2) (pt b E.x3) (pt b E.x4) (pt b E.x5))
        (rr (pt b E.x0) (pt b E.x1) (pt b E.x3) * rr (pt b E.x0) (pt b E.x2) (pt b E.x4)) B.m).1 *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x1) (pt b E.x3))) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x2) (pt b E.x4))) B.cols
      + pw (rr (pt b E.x0) (pt b E.x1) (pt b E.x3)) B.m *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x1) (pt b E.x3))) (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x1) (pt b E.x3))) B.cols) := rfl
  have h3 : cc (pt b E.x0) (pt b E.x2) (pt b E.x1) (pt b E.x4) (pt b E.x3) (pt b E.x5)
      = cc (pt b E.x0) (pt b E.x1) (pt b E.x2) (pt b E.x3) (pt b E.x4) (pt b E.x5) := by unfold cc; ring
  have h4 : ∀ (F G : List ℤ) Ps, bil B.w (ofs B.w) F G Ps = bil B.w (ofs B.w) G F Ps := by
    intro F G Ps
    induction Ps generalizing F G with
    | nil => rfl
    | cons P Ps ih => simp only [bil]; rw [ih, mul_comm (lcd _ _ F P)]
  rw [h1, h2, h3, mul_comm (rr (pt b E.x0) (pt b E.x2) (pt b E.x4)), h4 (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x2) (pt b E.x4)))
    (B.fn.map (pfn B.eps (pt b E.x0) (pt b E.x1) (pt b E.x3)))]
  ring

section symmetry

variable {A : Type} [CommRing A]

theorem lcd_mul (w : ℕ) (off : ℤ) (c : A) {α : Type} (f : α → A) : ∀ (l : List α) (P : ℕ),
    lcd w off (l.map fun x => c * f x) P = c * lcd w off (l.map f) P
  | [], _ => by simp [lcd]
  | x :: l, P => by simp only [List.map_cons, lcd]; rw [lcd_mul w off c f l]; ring

theorem bil_mul (w : ℕ) (off : ℤ) (c : A) {α : Type} (f g : α → A) : ∀ (Ps : List ℕ) (l : List α),
    bil w off (l.map fun x => c * f x) (l.map fun x => c * g x) Ps = c * c * bil w off (l.map f) (l.map g) Ps
  | [], _ => by simp [bil]
  | P :: Ps, l => by
    simp only [bil, ← List.map_tail]
    rw [bil_mul w off c f g Ps l.tail, lcd_mul, lcd_mul]
    ring

/-- The kernel does not change if the two points of the pair are exchanged. -/
theorem pairP_swap (N : ℕ) (B : PB) {t : Tb A} (ht : IsTb t) : pairP N B (act t (mk4 1 0 2 3)) = pairP N B t := by
  let c : A := bif B.eps then 1 else -1
  have hc : c * c = 1 := by cases h : B.eps <;> simp [c, h]
  have hf : ∀ s a h : A, pfn B.eps s h a = fun f => c * pfn B.eps s a h f := by
    intro s a h
    funext f
    cases h' : B.eps
    · simp only [c, h', pfn, cond_false]; ring
    · simp only [c, h', pfn, cond_true]; ring
  have e0 : act t (mk4 1 0 2 3) 0 1 = t 0 1 := ht.symm 1 0
  have h1 : pairP N B (act t (mk4 1 0 2 3)) = wt (act t (mk4 1 0 2 3) 0 1) B.wt *
      ((((N - 3 : ℕ) : ℤ) : A) * (cheb (cc (act t (mk4 1 0 2 3) 0 1) (t 1 2) (t 1 3) (t 0 2) (t 0 3) (t 2 3))
        (rr (act t (mk4 1 0 2 3) 0 1) (t 1 2) (t 0 2) * rr (act t (mk4 1 0 2 3) 0 1) (t 1 3) (t 0 3)) B.m).1 *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (act t (mk4 1 0 2 3) 0 1) (t 1 2) (t 0 2))) (B.fn.map (pfn B.eps (act t (mk4 1 0 2 3) 0 1) (t 1 3) (t 0 3))) B.cols
      + pw (rr (act t (mk4 1 0 2 3) 0 1) (t 1 2) (t 0 2)) B.m *
        bil B.w (ofs B.w) (B.fn.map (pfn B.eps (act t (mk4 1 0 2 3) 0 1) (t 1 2) (t 0 2))) (B.fn.map (pfn B.eps (act t (mk4 1 0 2 3) 0 1) (t 1 2) (t 0 2))) B.cols) := rfl
  have h2 : cc (t 0 1) (t 1 2) (t 1 3) (t 0 2) (t 0 3) (t 2 3) = cc (t 0 1) (t 0 2) (t 0 3) (t 1 2) (t 1 3) (t 2 3) := by unfold cc; ring
  have h3 : ∀ a h : A, rr (t 0 1) h a = rr (t 0 1) a h := by intro a h; unfold rr; ring
  rw [h1, e0, h2, h3 (t 0 2), h3 (t 0 3), hf _ (t 0 2), hf _ (t 0 3), bil_mul, bil_mul, hc, one_mul, one_mul]
  rfl

theorem S4_swap : (S4.map fun σ => σ ∘ mk4 0 1 3 2).Perm S4 := by decide +kernel

theorem rep6_perm : S4.Perm (rep6.flatMap fun g => [mk4 0 1 2 3, mk4 0 1 3 2, mk4 1 0 2 3, mk4 1 0 3 2].map fun h => g ∘ h) := by
  decide +kernel

theorem mk4_id : mk4 0 1 2 3 = id := by funext i; fin_cases i <;> rfl

theorem pairP_symm (N : ℕ) (B : PB) {t : Tb A} (ht : IsTb t) :
    2 * symm (pairP N B) t = 4 * (rep6.map fun g => pairP N B (act t g) + pairP N B (act (act t g) (mk4 0 1 3 2))).sum := by
  let G : Tb A → A := fun t => pairP N B t + pairP N B (act t (mk4 0 1 3 2))
  have h1 : symm (fun t => pairP N B (act t (mk4 0 1 3 2))) t = symm (pairP N B) t := by
    unfold symm
    rw [sumA_eq, sumA_eq, ← (S4_swap.map fun σ => pairP N B (act t σ)).sum_eq, List.map_map]
    rfl
  have h2 : symm G t = 2 * symm (pairP N B) t := by
    rw [two_mul]
    nth_rewrite 2 [← h1]
    unfold symm
    simp only [sumA_eq]
    rw [← List.sum_map_add]
  have e1 : ∀ s : Tb A, act (act s (mk4 0 1 3 2)) (mk4 0 1 3 2) = s := by intro s; funext i j; fin_cases i <;> fin_cases j <;> rfl
  have e2 : ∀ s : Tb A, act (act s (mk4 1 0 2 3)) (mk4 0 1 3 2) = act (act s (mk4 0 1 3 2)) (mk4 1 0 2 3) := by
    intro s; funext i j; fin_cases i <;> fin_cases j <;> rfl
  have e3 : ∀ s : Tb A, act s (mk4 1 0 3 2) = act (act s (mk4 0 1 3 2)) (mk4 1 0 2 3) := by
    intro s; funext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← h2, symm_coset G t _ _ rep6_perm]
  · norm_num [G]
  · intro h hh g
    rw [← act_act]
    have hs := ht.act g
    generalize act t g = s at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · rw [mk4_id]; rfl
    · simp only [G]; rw [e1, add_comm]
    · simp only [G]; rw [e2, pairP_swap N B hs, pairP_swap N B (hs.act _)]
    · simp only [G]; rw [e3, e2, e1, pairP_swap N B hs, pairP_swap N B (hs.act _), add_comm]

end symmetry

theorem pairS_eq (N b : ℕ) (e : E6) (B : PB) : pairS N b e B = symm (pairP N B) (Tab b e) := by
  have h : 2 * pairS N b e B = 2 * symm (pairP N B) (Tab b e) := by
    have h1 : (rep6.map fun g => pairF N b B (e.perm g)) = rep6.map fun g =>
        2 * (pairP N B (act (Tab b e) g) + pairP N B (act (act (Tab b e) g) (mk4 0 1 3 2))) :=
      List.map_congr_left fun g _ => by rw [pairF_eq, Tab_perm]
    rw [pairP_symm N B (isTb_Tab b e), pairS, h1, sumA_eq, List.sum_map_mul_left]
    ring
  linarith

/-! ## Kernels of the second level -/

theorem polys_eq (b w top e : ℕ) (c : List ℕ) : polys b w top e c = c.map (lcd w (ofs w) ((List.range top).map (pw (pt b e)))) := by
  have h : (fun k => pt b (Nat.mul e k)) = pw (pt b e) := by
    funext k
    change pt b (e * k) = _
    rw [pw_eq, pt_eq, pt_eq, ← pow_mul, mul_assoc]
  unfold polys
  rw [h]
  exact List.map_congr_left fun P _ => dot_sub _ _ _

theorem levF_eq (b : ℕ) (B : LB) (e : E6) (σ : Fin 4 → Fin 4) : levF b B (e.perm σ) = levQ B (act (Tab b e) σ) := by
  unfold levF
  simp only [polys_eq]
  rfl

section symmetry

variable {A : Type} [CommRing A]

/-- The permutations that keep or exchange the pairs `0, 1` and `2, 3`. -/
def H8 : List (Fin 4 → Fin 4) :=
  [mk4 0 1 2 3, mk4 0 1 3 2, mk4 1 0 2 3, mk4 1 0 3 2, mk4 2 3 0 1, mk4 3 2 0 1, mk4 2 3 1 0, mk4 3 2 1 0]

theorem rep3_perm : S4.Perm (rep3.flatMap fun g => H8.map fun h => g ∘ h) := by decide +kernel

theorem rep12_perm : S4.Perm (rep12.flatMap fun g => [mk4 0 1 2 3, mk4 0 2 1 3].map fun h => g ∘ h) := by decide +kernel

theorem levQ_H4 (B : LB) (hB : B.Closed) {t : Tb A} (ht : IsTb t) :
    ∀ h ∈ [mk4 0 1 2 3, mk4 0 1 3 2, mk4 1 0 2 3, mk4 1 0 3 2], levQ B (act t h) = levQ B t := by
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · rw [mk4_id]; rfl
  · exact levQ_swap' B hB ht
  · exact levQ_swap B hB ht
  · have : act t (mk4 1 0 3 2) = act (act t (mk4 0 1 3 2)) (mk4 1 0 2 3) := by funext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [this, levQ_swap B hB (ht.act _), levQ_swap' B hB ht]

theorem levQ_H8 (B : LB) (hB : B.Closed) {t : Tb A} (ht : IsTb t) : ∀ h ∈ H8, levQ B (act t h) = levQ B t := by
  intro h hh
  have key : h ∈ [mk4 0 1 2 3, mk4 0 1 3 2, mk4 1 0 2 3, mk4 1 0 3 2] ∨
      ∃ h' ∈ [mk4 0 1 2 3, mk4 0 1 3 2, mk4 1 0 2 3, mk4 1 0 3 2], h = h' ∘ mk4 2 3 0 1 := by
    revert h; decide +kernel
  rcases key with h1 | ⟨h', h1, rfl⟩
  · exact levQ_H4 B hB ht h h1
  · rw [← act_act, levQ_exchange B (ht.act _), levQ_H4 B hB ht h' h1]

theorem levP_symm (N : ℕ) (B : LB) (hB : B.Closed) {t : Tb A} (ht : IsTb t) :
    symm (levP N B) t = 8 * (((N - 3) * (N - 2) : ℕ) : A) * (rep3.map fun g => levQ B (act t g)).sum
      + 2 * ((4 * (N - 2) : ℕ) : A) * (rep12.map fun g => levQ B (act t (g ∘ mk4 0 1 0 2))).sum
      + 4 * 2 * (rep6.map fun g => levQ B (act t (g ∘ mk4 0 1 0 1))).sum := by
  have h1 : symm (levQ B) t = 8 * (rep3.map fun g => levQ B (act t g)).sum := by
    rw [symm_coset (levQ B) t rep3 H8 rep3_perm fun h hh g => by rw [← act_act]; exact levQ_H8 B hB (ht.act g) h hh]
    norm_num [H8]
  have h2 : symm (fun t => levQ B (act t (mk4 0 1 0 2))) t = 2 * (rep12.map fun g => levQ B (act t (g ∘ mk4 0 1 0 2))).sum := by
    rw [symm_coset (fun t => levQ B (act t (mk4 0 1 0 2))) t _ _ rep12_perm]
    · norm_num; rfl
    · intro h hh g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · rw [mk4_id]; rfl
      · have : act (act t (g ∘ mk4 0 2 1 3)) (mk4 0 1 0 2) = act (act (act t g) (mk4 0 1 0 2)) (mk4 2 3 0 1) := by
          funext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [this, levQ_exchange B ((ht.act _).act _)]
  have h3 : symm (fun t => levQ B (act t (mk4 0 1 0 1))) t = 4 * (rep6.map fun g => levQ B (act t (g ∘ mk4 0 1 0 1))).sum := by
    rw [symm_coset (fun t => levQ B (act t (mk4 0 1 0 1))) t _ _ rep6_perm]
    · norm_num; rfl
    · intro h hh g
      have h13 : act (act t (g ∘ mk4 1 0 2 3)) (mk4 0 1 0 1) = act (act (act t g) (mk4 0 1 0 1)) (mk4 1 0 3 2) := by
        funext i j; fin_cases i <;> fin_cases j <;> rfl
      have h12 : act (act t (g ∘ mk4 1 0 3 2)) (mk4 0 1 0 1) = act (act (act t g) (mk4 0 1 0 1)) (mk4 1 0 3 2) := by
        funext i j; fin_cases i <;> fin_cases j <;> rfl
      have h14 : act (act t (g ∘ mk4 0 1 3 2)) (mk4 0 1 0 1) = act (act t g) (mk4 0 1 0 1) := by
        funext i j; fin_cases i <;> fin_cases j <;> rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · rw [mk4_id]; rfl
      · rw [h14]
      · rw [h13, levQ_H4 B hB ((ht.act _).act _) _ (by simp)]
      · rw [h12, levQ_H4 B hB ((ht.act _).act _) _ (by simp)]
  have h4 : symm (levP N B) t = (((N - 3) * (N - 2) : ℕ) : A) * symm (levQ B) t
      + ((4 * (N - 2) : ℕ) : A) * symm (fun t => levQ B (act t (mk4 0 1 0 2))) t + 2 * symm (fun t => levQ B (act t (mk4 0 1 0 1))) t := by
    unfold symm
    rw [mul_sumA, mul_sumA, mul_sumA]
    simp only [sumA_eq]
    rw [← List.sum_map_add, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun σ _ => ?_)
    unfold levP
    push_cast
    rfl
  rw [h4, h1, h2, h3]
  ring

end symmetry

theorem levS_eq (N b : ℕ) (e : E6) (B : LB) (hB : B.Closed) : levS N b e B = symm (levP N B) (Tab b e) := by
  rw [levP_symm N B hB (isTb_Tab b e), levS, levS3, levS12, levS6, sumA_eq, sumA_eq, sumA_eq]
  simp only [levF_eq]

/-! ## Squares -/

theorem grp_sign : ∀ k, ∀ h ∈ grp k, h.1 = 1 ∨ h.1 = -1
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | n + 4 => by change ∀ h ∈ grp 4, h.1 = 1 ∨ h.1 = -1; decide +kernel

theorem grp_mul : ∀ k, ∀ h ∈ grp k, ((grp k).map fun x => (h.1 * x.1, h.2 ∘ x.2)).Perm (grp k)
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | n + 4 => by change ∀ h ∈ grp 4, ((grp 4).map fun x => (h.1 * x.1, h.2 ∘ x.2)).Perm (grp 4); decide +kernel

theorem reps_perm : ∀ k, S4.Perm ((reps k).flatMap fun g => ((grp k).map Prod.snd).map fun h => g ∘ h)
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | n + 4 => by change S4.Perm ((reps 4).flatMap fun g => ((grp 4).map Prod.snd).map fun h => g ∘ h); decide +kernel

theorem Mo.dot_eq (m : Mo) (E : E6) : m.dot E = m.a0 * E.x0 + (m.a1 * E.x1 + (m.a2 * E.x2 + (m.a3 * E.x3 + (m.a4 * E.x4 + m.a5 * E.x5)))) := rfl

theorem orbF_eq (b : ℕ) (m : Mo) (e : E6) (g : Fin 4 → Fin 4) : ∀ (H : List (ℤ × (Fin 4 → Fin 4))) (p n : ℕ), (∀ h ∈ H, h.1 = 1 ∨ h.1 = -1) →
    m.c * orbF b m (H.map fun h => (h.1 == 1, e.perm (g ∘ h.2))) p n
      = m.c * (p - n) + sumA (H.map fun h => h.1 * mono (act (act (Tab b e) g) h.2) m)
  | [], p, n, _ => by simp [orbF, sumA, Int.subNatNat_eq_coe]
  | h :: H, p, n, hs => by
    have ih := fun p n => orbF_eq b m e g H p n fun x hx => hs x (by simp [hx])
    have hm : mono (act (act (Tab b e) g) h.2) m = m.c * 2 ^ (b * m.dot (e.perm (g ∘ h.2))) := by
      have : mono (act (act (Tab b e) g) h.2) m = m.c * (pw (pt b (e.perm (g ∘ h.2)).x0) m.a0 * (pw (pt b (e.perm (g ∘ h.2)).x1) m.a1
        * (pw (pt b (e.perm (g ∘ h.2)).x2) m.a2 * (pw (pt b (e.perm (g ∘ h.2)).x3) m.a3 * (pw (pt b (e.perm (g ∘ h.2)).x4) m.a4
        * pw (pt b (e.perm (g ∘ h.2)).x5) m.a5))))) := rfl
      rw [this, Mo.dot_eq]
      simp only [pw_eq, pt_eq]
      ring
    simp only [List.map_cons, sumA]
    rw [hm]
    rcases hs h (by simp) with h1 | h1
    · rw [h1]
      change m.c * orbF b m _ (p + 2 ^ (b * m.dot (e.perm (g ∘ h.2)))) n = _
      rw [ih]
      push_cast
      ring
    · rw [h1]
      change m.c * orbF b m _ p (n + 2 ^ (b * m.dot (e.perm (g ∘ h.2)))) = _
      rw [ih]
      push_cast
      ring

theorem sfnF_eq (b : ℕ) (e : E6) (B : SB) (g : Fin 4 → Fin 4) : sfnF b e B g = B.fn.map (sfn (grp B.grp) (act (Tab b e) g)) := by
  refine List.map_congr_left fun f _ => ?_
  unfold sfn grpF
  simp only [mul_sumA]
  rw [sumA_swap]
  refine congrArg sumA (List.map_congr_left fun m _ => ?_)
  rw [orbF_eq b m e g _ 0 0 (grp_sign _)]
  simp

theorem sqF_eq (b : ℕ) (e : E6) (B : SB) (g : Fin 4 → Fin 4) : sqF b e B g = sqP B (act (Tab b e) g) := by
  unfold sqF
  rw [scols_eq _ _ _ _ _ rfl, sfnF_eq, zero_add]
  rfl

section symmetry

variable {A : Type} [CommRing A]

theorem sfn_act (k : ℕ) {h : ℤ × (Fin 4 → Fin 4)} (hh : h ∈ grp k) (t : Tb A) (f : List Mo) :
    sfn (grp k) (act t h.2) f = (h.1 : A) * sfn (grp k) t f := by
  have hs : (h.1 : A) * (h.1 : A) = 1 := by rcases grp_sign k h hh with e | e <;> rw [e] <;> simp
  have h1 : sfn (grp k) t f = (h.1 : A) * sfn (grp k) (act t h.2) f := by
    unfold sfn
    rw [mul_sumA, sumA_eq, sumA_eq, ← ((grp_mul k h hh).map _).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp]
    push_cast
    rw [mul_assoc]
    rfl
  rw [h1, ← mul_assoc, hs, one_mul]

theorem sqP_symm (B : SB) (t : Tb A) : symm (sqP B) t = ((grp B.grp).length : A) * ((reps B.grp).map fun g => sqP B (act t g)).sum := by
  rw [symm_coset (sqP B) t _ _ (reps_perm B.grp), List.length_map]
  intro h hh g
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
  rw [← act_act]
  generalize act t g = s
  have hs : (x.1 : A) * (x.1 : A) = 1 := by rcases grp_sign B.grp x hx with e | e <;> rw [e] <;> simp
  unfold sqP
  rw [show sfn (grp B.grp) (act s x.2) = fun f => (x.1 : A) * sfn (grp B.grp) s f from funext (sfn_act B.grp hx s), bil_mul, hs, one_mul]

end symmetry

theorem sqS_eq (b : ℕ) (e : E6) (B : SB) : sqS b e B = symm (sqP B) (Tab b e) := by
  rw [sqP_symm, sqS, sumA_eq, show (reps B.grp).map (sqF b e B) = (reps B.grp).map fun g => sqP B (act (Tab b e) g) from
    List.map_congr_left fun g _ => sqF_eq _ _ _ _]

/-! ## The value -/

theorem tgtS_eq (b : ℕ) (e : E6) (tgt : List ℤ) : tgtS b e tgt = symm (fun t => pev tgt (t 0 1)) (Tab b e) := by
  rw [symm_coset (fun t => pev tgt (t 0 1)) (Tab b e) _ _ rep6_perm, tgtS, sumA_eq]
  · rfl
  · intro h hh g
    have hs := (isTb_Tab b e).act g
    rw [← act_act]
    generalize act (Tab b e) g = s at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change pev tgt (s 1 0) = pev tgt (s 0 1); rw [hs.symm]
    · change pev tgt (s 1 0) = pev tgt (s 0 1); rw [hs.symm]

theorem symm_sumA {A α : Type} [CommRing A] (F : α → Tb A → A) (l : List α) (t : Tb A) :
    symm (fun t => sumA (l.map fun a => F a t)) t = sumA (l.map fun a => symm (F a) t) := by
  unfold symm
  exact sumA_swap (fun σ a => F a (act t σ)) l S4

theorem symm_sub {A : Type} [CommRing A] (F G : Tb A → A) (t : Tb A) : symm (fun t => F t - G t) t = symm F t - symm G t := by
  unfold symm
  simp only [sumA_eq]
  induction S4 with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem gd_act {A : Type} [CommRing A] {t : Tb A} (ht : IsTb t) : ∀ σ ∈ S4, gd (act t σ) = gd t := by
  intro σ hσ
  have h1 := ht.symm 1 0
  have h2 := ht.symm 2 0
  have h3 := ht.symm 3 0
  have h4 := ht.symm 2 1
  have h5 := ht.symm 3 1
  have h6 := ht.symm 3 2
  simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  · simp only [gd, act, mk4, h1, h2, h3, h4, h5, h6, gdet]
    try (push_cast; ring)

theorem symm_gd {A : Type} [CommRing A] {t : Tb A} (ht : IsTb t) (F : Tb A → A) : symm (fun t => gd t * F t) t = gd t * symm F t := by
  unfold symm
  rw [mul_sumA]
  exact congrArg sumA (List.map_congr_left fun σ hσ => by change gd (act t σ) * _ = _; rw [gd_act ht σ hσ])

/-- **The fast evaluation is correct.** -/
theorem value_eq (b : ℕ) (e : E6) (C : Cert) (hcl : ∀ B ∈ C.lev, B.Closed) : value b e C = symm (total C) (Kt b e) := by
  have h : symm (total C) (Tab b e) = symm (fun t => pev C.tgt (t 0 1)) (Tab b e) - symm (fun _ => (C.lam : ℤ)) (Tab b e)
      - symm (fun t => sumA (C.pair.map fun B => pairP C.N B t)) (Tab b e) - symm (fun t => sumA (C.lev.map fun B => levP C.N B t)) (Tab b e)
      - symm (fun t => sumA (C.sq.map fun B => sqP B t)) (Tab b e) - symm (fun t => gd t * sumA (C.dsq.map fun B => sqP B t)) (Tab b e)
      - symm (fun t => sumA (C.wed.map fun B => wedP C.N B t)) (Tab b e) := by
    rw [← symm_sub, ← symm_sub, ← symm_sub, ← symm_sub, ← symm_sub, ← symm_sub]
    rfl
  have h1 : symm (fun _ => (C.lam : ℤ)) (Tab b e) = 24 * C.lam := by
    unfold symm; rw [sumA_eq, List.map_const', List.sum_replicate, S4_length, nsmul_eq_mul]; rfl
  have hq : ∀ l : List SB, l.map (sqS b e) = l.map fun B => symm (sqP B) (Tab b e) := fun l => List.map_congr_left fun B _ => sqS_eq _ _ _
  rw [Kt_eq, h, h1, symm_gd (isTb_Tab b e), symm_sumA, symm_sumA, symm_sumA, symm_sumA, symm_sumA, ← tgtS_eq, value]
  rw [show C.pair.map (pairS C.N b e) = C.pair.map fun B => symm (pairP C.N B) (Tab b e) from List.map_congr_left fun B _ => pairS_eq _ _ _ _,
    show C.lev.map (levS C.N b e) = C.lev.map fun B => symm (levP C.N B) (Tab b e) from List.map_congr_left fun B hB => levS_eq _ _ _ _ (hcl B hB), hq, hq]
  rfl

end HE.FP
