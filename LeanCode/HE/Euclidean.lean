module

public import HE.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The theorems in Euclidean space

`HE.Statement` describes points by their coordinates and congruence by orthogonal matrices. The showcase files use the
Euclidean space `ℝ⁴` of Mathlib with its norm, and its linear isometries. `euclidean` translates a theorem of the first form
into the second one.
-/

@[expose] public section

namespace HE

open Finset

/-- The energy of points of the Euclidean space. -/
noncomputable def euclideanEnergy {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ‖Y i - Y j‖ ^ 2

theorem euclideanEnergy_eq {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 4)) : euclideanEnergy Y = energy fun i k => Y i k := by
  simp only [euclideanEnergy, energy, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Twice the sum over the pairs `i < j` is the sum over all pairs. -/
theorem two_mul_pairs {N : ℕ} (f : Fin N → Fin N → ℝ) (h0 : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j, f i j := by
  have h1 : ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j with j < i, f i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
  have h2 : ∀ i, ∑ j, f i j = ∑ j with i < j, f i j + ∑ j with j < i, f i j := fun i => by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [h0]
    · simp [h, h.not_gt]
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun i _ => h2 i).symm

/-- Isometries and relabellings do not change the energy. -/
theorem euclideanEnergy_congr {N : ℕ} {Y Z : Fin N → EuclideanSpace ℝ (Fin 4)}
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin N)) (h : ∀ i, Y i = U (Z (σ i))) :
    euclideanEnergy Y = euclideanEnergy Z := by
  have key : ∀ W : Fin N → EuclideanSpace ℝ (Fin 4), 2 * euclideanEnergy W = ∑ i, ∑ j, 1 / ‖W i - W j‖ ^ 2 := fun W =>
    two_mul_pairs _ (fun i => by simp) (fun i j => by rw [norm_sub_rev])
  have h1 : 2 * euclideanEnergy Y = 2 * euclideanEnergy Z := by
    rw [key, key]
    simp only [h, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [Equiv.sum_comp σ fun i => ∑ j, 1 / ‖Z i - Z (σ j)‖ ^ 2]
    exact sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => 1 / ‖Z i - Z j‖ ^ 2
  linarith

/-- An orthogonal matrix as an isometry of the Euclidean space. -/
theorem exists_isometry {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ V : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4), ∀ x k, V x k = U.mulVec (fun l => x l) k := by
  have h1 : star U * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hU
  have hn : ∀ x : EuclideanSpace ℝ (Fin 4), ‖Matrix.toEuclideanLin U x‖ = ‖x‖ := fun x => by
    have h2 : ‖Matrix.toEuclideanLin U x‖ ^ 2 = ‖x‖ ^ 2 := by
      have e1 : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ ^ 2 = (fun l => y l) ⬝ᵥ (fun l => y l) := fun y => by
        rw [EuclideanSpace.norm_sq_eq]
        exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, pow_two]
      rw [e1, e1]
      change U.mulVec (fun l => x l) ⬝ᵥ U.mulVec (fun l => x l) = _
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]
      rw [show U.transpose * U = 1 from h1, Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  exact ⟨(⟨Matrix.toEuclideanLin U, hn⟩ : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearIsometryEquiv rfl,
    fun x k => rfl⟩

/-- A theorem about the unique minimizer in terms of coordinates, in terms of the norm and the isometries of `ℝ⁴`. -/
theorem euclidean {N : ℕ} {X : Fin N → Fin 4 → ℝ} (h : UniqueMinimizer X) {Z : Fin N → EuclideanSpace ℝ (Fin 4)}
    (hZ : ∀ i k, Z i k = X i k) :
    ((∀ i, ‖Z i‖ = 1) ∧ Function.Injective Z) ∧
      ∀ Y : Fin N → EuclideanSpace ℝ (Fin 4), ((∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y) →
        euclideanEnergy Z ≤ euclideanEnergy Y ∧
          (euclideanEnergy Y = euclideanEnergy Z ↔
            ∃ (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin N)), ∀ i, Y i = U (Z (σ i))) := by
  obtain ⟨hs, hi, hmin⟩ := h
  have eZ : euclideanEnergy Z = energy X := by
    rw [euclideanEnergy_eq]
    exact congrArg energy (funext fun i => funext fun k => hZ i k)
  have n1 : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ = 1 ↔ ∑ k, y k ^ 2 = 1 := fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg y) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨⟨fun i => (n1 _).2 ?_, fun i j hij => hi (funext fun k => ?_)⟩, fun Y ⟨hY, hY'⟩ => ?_⟩
  · simp only [hZ]; exact hs i
  · rw [← hZ, ← hZ, hij]
  · obtain ⟨m1, m2⟩ := hmin (fun i k => Y i k) (fun i => (n1 _).1 (hY i))
      (fun i j hij => hY' (PiLp.ext fun k => congrFun hij k))
    rw [← euclideanEnergy_eq, ← eZ] at m1 m2
    refine ⟨m1, fun he => ?_, fun ⟨U, σ, hU⟩ => euclideanEnergy_congr U σ hU⟩
    obtain ⟨U, hU, σ, hc⟩ := m2 he
    obtain ⟨V, hV⟩ := exists_isometry hU
    refine ⟨V, σ, fun i => PiLp.ext fun k => ?_⟩
    rw [hV, show (fun l => Z (σ i) l) = X (σ i) from funext fun l => hZ _ l]
    exact congrFun (hc i) k

end HE
