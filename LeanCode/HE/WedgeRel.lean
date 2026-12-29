module

public import HE.FourPointWedge
public import HE.FourPointLevel

/-!
# The kernels of the wedge blocks: relations and symmetry

`Rl.wK`: a relation that is compatible with the operations is compatible with the kernel. `wK_swap`, `wK_swap'`, `wK_exchange`: the exchange of
the two points of a pair and the exchange of the two pairs.
-/

@[expose] public section

namespace HE.FP

/-! ## Relations -/

namespace Rl

variable {A B : Type} [Add A] [Mul A] [Sub A] [IntCast A] [Add B] [Mul B] [Sub B] [IntCast B]
variable {r : A → B → Prop} (h : Rl r)

/-- The relation for pairs. -/
def PR (r : A → B → Prop) (p : A × A) (q : B × B) : Prop := r p.1 q.1 ∧ r p.2 q.2

/-- The relation for families. -/
def FR (r : A → B → Prop) (f : Fam A) (g : Fam B) : Prop := ∀ a b c d, PR r (f a b c d) (g a b c d)

include h

theorem zP : PR r (zP : A × A) (HE.FP.zP : B × B) := ⟨h.cst 0, h.cst 0⟩

theorem sh0 {f : Fam A} {g : Fam B} (H : FR r f g) : FR r (sh0 f) (HE.FP.sh0 g) := fun a b c d => by
  cases a with | zero => exact h.zP | succ a => exact H _ _ _ _
theorem sh1 {f : Fam A} {g : Fam B} (H : FR r f g) : FR r (sh1 f) (HE.FP.sh1 g) := fun a b c d => by
  cases b with | zero => exact h.zP | succ a => exact H _ _ _ _
theorem sh2 {f : Fam A} {g : Fam B} (H : FR r f g) : FR r (sh2 f) (HE.FP.sh2 g) := fun a b c d => by
  cases c with | zero => exact h.zP | succ a => exact H _ _ _ _
theorem sh3 {f : Fam A} {g : Fam B} (H : FR r f g) : FR r (sh3 f) (HE.FP.sh3 g) := fun a b c d => by
  cases d with | zero => exact h.zP | succ a => exact H _ _ _ _

/-- The relation for the numbers of a table. -/
structure WR (r : A → B → Prop) (w : Wd A) (v : Wd B) : Prop where
  l0 : r w.l0 v.l0
  l1 : r w.l1 v.l1
  l2 : r w.l2 v.l2
  l3 : r w.l3 v.l3
  S : r w.S v.S
  T : r w.T v.T
  F : r w.F v.F
  G : r w.G v.G
  D : r w.D v.D

theorem wst {w : Wd A} {v : Wd B} (H : WR r w v) {p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12 : A × A}
    {p0' p1' p2' p3' q00' q11' q22' q33' q01' q23' q02' q13' q03' q12' : B × B} (h0 : PR r p0 p0') (h1 : PR r p1 p1') (h2 : PR r p2 p2')
    (h3 : PR r p3 p3') (h00 : PR r q00 q00') (h11 : PR r q11 q11') (h22 : PR r q22 q22') (h33 : PR r q33 q33') (h01 : PR r q01 q01')
    (h23 : PR r q23 q23') (h02 : PR r q02 q02') (h13 : PR r q13 q13') (h03 : PR r q03 q03') (h12 : PR r q12 q12') :
    PR r (wst w p0 p1 p2 p3 q00 q11 q22 q33 q01 q23 q02 q13 q03 q12)
      (HE.FP.wst v p0' p1' p2' p3' q00' q11' q22' q33' q01' q23' q02' q13' q03' q12') := by
  constructor
  · exact h.sub (h.sub (h.mul (h.cst 2) (h.add (h.add (h.add (h.mul H.l0 h0.1) (h.mul H.l1 h1.1)) (h.mul H.l2 h2.1)) (h.mul H.l3 h3.1)))
      (h.add (h.add (h.add h00.1 h11.1) h22.1) h33.1)) (h.mul (h.cst 2) (h.add (h.add (h.add (h.add (h.mul H.T (h.add h01.1 h23.1))
      (h.mul H.S (h.add h02.1 h13.1))) (h.mul H.F h03.1)) (h.mul H.G h12.1)) (h.mul H.D (h.sub h03.2 h12.2))))
  · exact h.sub (h.sub (h.mul (h.cst 2) (h.add (h.add (h.add (h.mul H.l0 h0.2) (h.mul H.l1 h1.2)) (h.mul H.l2 h2.2)) (h.mul H.l3 h3.2)))
      (h.add (h.add (h.add h00.2 h11.2) h22.2) h33.2)) (h.mul (h.cst 2) (h.add (h.add (h.add (h.add (h.mul H.T (h.add h01.2 h23.2))
      (h.mul H.S (h.add h02.2 h13.2))) (h.mul H.F h03.2)) (h.mul H.G h12.2)) (h.sub h03.1 h12.1)))

theorem wstep {w : Wd A} {v : Wd B} (H : WR r w v) {f f' : Fam A} {g g' : Fam B} (h1 : FR r f g) (h2 : FR r f' g') :
    FR r (wstep w f f') (HE.FP.wstep v g g') := fun a b c d =>
  h.wst H (h.sh0 h1 a b c d) (h.sh1 h1 a b c d) (h.sh2 h1 a b c d) (h.sh3 h1 a b c d) (h.sh0 (h.sh0 h2) a b c d) (h.sh1 (h.sh1 h2) a b c d)
    (h.sh2 (h.sh2 h2) a b c d) (h.sh3 (h.sh3 h2) a b c d) (h.sh0 (h.sh1 h2) a b c d) (h.sh2 (h.sh3 h2) a b c d) (h.sh0 (h.sh2 h2) a b c d)
    (h.sh1 (h.sh3 h2) a b c d) (h.sh0 (h.sh3 h2) a b c d) (h.sh1 (h.sh2 h2) a b c d)

theorem wV0 : FR r (wV0 : Fam A) (HE.FP.wV0 : Fam B) := fun a b c d => by
  unfold HE.FP.wV0
  split
  · exact ⟨h.cst 1, h.cst 0⟩
  · exact h.zP

theorem wV {w : Wd A} {v : Wd B} (H : WR r w v) (k : ℕ) : FR r (wV w k).1 (HE.FP.wV v k).1 ∧ FR r (HE.FP.wV w k).2 (HE.FP.wV v k).2 := by
  induction k with
  | zero => exact ⟨h.wV0, h.wstep H h.wV0 fun _ _ _ _ => h.zP⟩
  | succ k ih => exact ⟨ih.2, h.wstep H ih.2 ih.1⟩

theorem wd {t : Tb A} {t' : Tb B} (ht : ∀ i j, r (t i j) (t' i j)) : WR r (wd t) (HE.FP.wd t') where
  l0 := ht _ _
  l1 := ht _ _
  l2 := ht _ _
  l3 := ht _ _
  S := ht _ _
  T := ht _ _
  F := h.sub (h.add (h.mul (ht _ _) (ht _ _)) (h.mul (ht _ _) (ht _ _))) (h.mul (ht _ _) (ht _ _))
  G := h.sub (h.add (h.mul (ht _ _) (ht _ _)) (h.mul (ht _ _) (ht _ _))) (h.mul (ht _ _) (ht _ _))
  D := by
    have sq : ∀ i j, r (t i j * t i j) (t' i j * t' i j) := fun i j => h.mul (ht _ _) (ht _ _)
    have mm : ∀ i j k l, r (t i j * t k l) (t' i j * t' k l) := fun i j k l => h.mul (ht _ _) (ht _ _)
    exact h.sub (h.add (h.add (h.add (h.add (h.sub (h.sub (h.sub (h.sub (h.sub (h.sub (h.cst 1) (sq _ _)) (sq _ _)) (sq _ _)) (sq _ _)) (sq _ _))
      (sq _ _)) (h.mul (sq _ _) (sq _ _))) (h.mul (sq _ _) (sq _ _))) (h.mul (sq _ _) (sq _ _)))
      (h.mul (h.cst 2) (h.add (h.add (h.add (h.mul (ht _ _) (mm _ _ _ _)) (h.mul (ht _ _) (mm _ _ _ _))) (h.mul (ht _ _) (mm _ _ _ _)))
        (h.mul (ht _ _) (mm _ _ _ _)))))
      (h.mul (h.cst 2) (h.add (h.add (h.mul (mm _ _ _ _) (mm _ _ _ _)) (h.mul (mm _ _ _ _) (mm _ _ _ _))) (h.mul (mm _ _ _ _) (mm _ _ _ _))))

theorem wX {t : Tb A} {t' : Tb B} (ht : ∀ i j, r (t i j) (t' i j)) (n m a b : ℕ) : r (wX n m a b t) (HE.FP.wX n m a b t') :=
  h.sum _ fun _ _ => h.sum _ fun _ _ => h.mul (h.cst _) ((h.wV (h.wd ht) _).1 _ _ _ _).1

/-- The kernel is compatible with every relation that is compatible with the operations. -/
theorem wK {t : Tb A} {t' : Tb B} (ht : ∀ i j, r (t i j) (t' i j)) (n m a b : ℕ) : r (wK n m a b t) (HE.FP.wK n m a b t') :=
  h.add (h.add (h.wX ht _ _ _ _) (h.wX (fun _ _ => ht _ _) _ _ _ _)) (h.add (h.wX (fun _ _ => ht _ _) _ _ _ _) (h.wX (fun _ _ => ht _ _) _ _ _ _))

end Rl

/-! ## Symmetry -/

section symmetry

variable {A : Type} [CommRing A]

omit [CommRing A] in
theorem act_mk (t : Tb A) (σ τ ρ : Fin 4 → Fin 4) (h : ∀ i, σ (τ i) = ρ i) : act (act t σ) τ = act t ρ := by
  funext i j
  simp only [act, h]

omit [CommRing A] in
theorem act_id (t : Tb A) (σ τ : Fin 4 → Fin 4) (h : ∀ i, σ (τ i) = i) : act (act t σ) τ = t := by
  funext i j
  simp only [act, h]

/-- The exchange of the points of the first pair. -/
theorem wK_swap (n m a b : ℕ) (t : Tb A) : wK n m a b (act t (mk4 1 0 2 3)) = wK n m a b t := by
  unfold wK
  rw [act_id t (mk4 1 0 2 3) (mk4 1 0 2 3) (by decide), act_mk t (mk4 1 0 2 3) (mk4 0 1 3 2) (mk4 1 0 3 2) (by decide),
    act_mk t (mk4 1 0 2 3) (mk4 1 0 3 2) (mk4 0 1 3 2) (by decide)]
  ring

/-- The exchange of the points of the second pair. -/
theorem wK_swap' (n m a b : ℕ) (t : Tb A) : wK n m a b (act t (mk4 0 1 3 2)) = wK n m a b t := by
  unfold wK
  rw [act_id t (mk4 0 1 3 2) (mk4 0 1 3 2) (by decide), act_mk t (mk4 0 1 3 2) (mk4 1 0 2 3) (mk4 1 0 3 2) (by decide),
    act_mk t (mk4 0 1 3 2) (mk4 1 0 3 2) (mk4 1 0 2 3) (by decide)]
  ring

/-- The exchange of the two middle indices. -/
def tw (f : Fam A) : Fam A := fun a b c d => f a c b d
def Wd.tw (w : Wd A) : Wd A := ⟨w.l0, w.l2, w.l1, w.l3, w.T, w.S, w.F, w.G, w.D⟩

omit [CommRing A] in
theorem sh_comm [IntCast A] (f : Fam A) : sh1 (sh2 f) = sh2 (sh1 f) := by
  funext a b c d
  cases b <;> cases c <;> rfl

theorem wstep_tw (w : Wd A) (f g : Fam A) : wstep w.tw (tw f) (tw g) = tw (wstep w f g) := by
  funext a b c d
  change wst w.tw (sh0 f a c b d) (sh2 f a c b d) (sh1 f a c b d) (sh3 f a c b d) (sh0 (sh0 g) a c b d) (sh2 (sh2 g) a c b d) (sh1 (sh1 g) a c b d)
    (sh3 (sh3 g) a c b d) (sh0 (sh2 g) a c b d) (sh1 (sh3 g) a c b d) (sh0 (sh1 g) a c b d) (sh2 (sh3 g) a c b d) (sh0 (sh3 g) a c b d)
    (sh2 (sh1 g) a c b d) = wst w (sh0 f a c b d) (sh1 f a c b d) (sh2 f a c b d) (sh3 f a c b d) (sh0 (sh0 g) a c b d) (sh1 (sh1 g) a c b d)
    (sh2 (sh2 g) a c b d) (sh3 (sh3 g) a c b d) (sh0 (sh1 g) a c b d) (sh2 (sh3 g) a c b d) (sh0 (sh2 g) a c b d) (sh1 (sh3 g) a c b d)
    (sh0 (sh3 g) a c b d) (sh1 (sh2 g) a c b d)
  rw [← sh_comm]
  unfold wst Wd.tw
  ext
  · dsimp only; ring
  · dsimp only; ring

theorem wV_tw (w : Wd A) (k : ℕ) : (wV w.tw k).1 = tw (wV w k).1 ∧ (wV w.tw k).2 = tw (wV w k).2 := by
  have h0 : (wV0 : Fam A) = tw wV0 := by
    funext a b c d
    unfold tw wV0
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  induction k with
  | zero => exact ⟨h0, by rw [wV, wV]; exact (congrArg (fun f => wstep w.tw f fun _ _ _ _ => zP) h0).trans (wstep_tw w wV0 fun _ _ _ _ => zP)⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [wV, wV, ih.1, ih.2]
    exact wstep_tw w _ _

theorem wcf_comm (n m a b i j : ℕ) : wcf n m a b i j = wcf n m b a i j := by
  unfold wcf
  by_cases h : i ≤ a ∧ i ≤ b ∧ a + b ≤ n + i
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, by omega⟩, add_comm b a, mul_comm (fct (b - i)) (fct (a - i)), mul_comm (fct (a - i + j)) (fct (b - i + j))]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.1, by omega⟩]

/-- The exchange of the two pairs. -/
theorem wX_exchange (n m a b : ℕ) {t : Tb A} (ht : IsTb t) : wX n m a b (act t (mk4 2 3 0 1)) = wX n m b a t := by
  have h : wd (act t (mk4 2 3 0 1)) = (wd t).tw := by
    simp only [wd, act, mk4, Wd.tw]
    rw [ht.symm 2 0, ht.symm 2 1, ht.symm 3 0, ht.symm 3 1]
    congr 1
    · ring
    · ring
    · unfold gdet; ring
  unfold wX
  rw [h, (wV_tw _ _).1]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [wcf_comm, add_comm a b]
  rfl

theorem wK_exchange (n m a b : ℕ) {t : Tb A} (ht : IsTb t) : wK n m a b (act t (mk4 2 3 0 1)) = wK n m b a t := by
  unfold wK
  have e1 : act (act t (mk4 2 3 0 1)) (mk4 1 0 2 3) = act (act t (mk4 0 1 3 2)) (mk4 2 3 0 1) := by
    rw [act_mk t _ _ (mk4 3 2 0 1) (by decide), act_mk t _ _ (mk4 3 2 0 1) (by decide)]
  have e2 : act (act t (mk4 2 3 0 1)) (mk4 0 1 3 2) = act (act t (mk4 1 0 2 3)) (mk4 2 3 0 1) := by
    rw [act_mk t _ _ (mk4 2 3 1 0) (by decide), act_mk t _ _ (mk4 2 3 1 0) (by decide)]
  have e3 : act (act t (mk4 2 3 0 1)) (mk4 1 0 3 2) = act (act t (mk4 1 0 3 2)) (mk4 2 3 0 1) := by
    rw [act_mk t _ _ (mk4 3 2 1 0) (by decide), act_mk t _ _ (mk4 3 2 1 0) (by decide)]
  rw [e1, e2, e3, wX_exchange n m a b ht, wX_exchange n m a b (ht.act _), wX_exchange n m a b (ht.act _), wX_exchange n m a b (ht.act _)]
  ring

end symmetry

end HE.FP
