module

public import HE.WedgeSeries

/-!
# Points of `ℝ⁴` as two by two matrices

A point `y` is the matrix `(y₀ + i y₁, -y₂ + i y₃; y₂ + i y₃, y₀ - i y₁)`. For two pairs of unit vectors the four products `y* u, y* v, z* u, z* v`
have the traces `2 ℓ_i`, and the determinant of `∑ s_i A_i` is `∑ g_ij s_i s_j` with the numbers of `HE.FourPointWedge`, where `E` is minus the
determinant of the four vectors.
-/

@[expose] public section

namespace HE.FP

open Finset MvPolynomial

/-- The entries of the matrix of a point. -/
def m00 (y : Fin 4 → ℝ) : ℂ := ⟨y 0, y 1⟩
def m01 (y : Fin 4 → ℝ) : ℂ := ⟨-y 2, y 3⟩
def m10 (y : Fin 4 → ℝ) : ℂ := ⟨y 2, y 3⟩
def m11 (y : Fin 4 → ℝ) : ℂ := ⟨y 0, -y 1⟩

/-- The entries of the product `y* u`. -/
noncomputable def a00 (y u : Fin 4 → ℝ) : ℂ := star (m00 y) * m00 u + star (m10 y) * m10 u
noncomputable def a01 (y u : Fin 4 → ℝ) : ℂ := star (m00 y) * m01 u + star (m10 y) * m11 u
noncomputable def a10 (y u : Fin 4 → ℝ) : ℂ := star (m01 y) * m00 u + star (m11 y) * m10 u
noncomputable def a11 (y u : Fin 4 → ℝ) : ℂ := star (m01 y) * m01 u + star (m11 y) * m11 u

/-- The four products. -/
noncomputable def Zq (y z u v : Fin 4 → ℝ) : Mats where
  a := ![a00 y u, a00 y v, a00 z u, a00 z v]
  b := ![a01 y u, a01 y v, a01 z u, a01 z v]
  c := ![a10 y u, a10 y v, a10 z u, a10 z v]
  d := ![a11 y u, a11 y v, a11 z u, a11 z v]

/-- The determinant of four vectors. -/
def dd (y z u v : Fin 4 → ℝ) : ℝ :=
  y 0 * (z 1 * (u 2 * v 3 - u 3 * v 2) - z 2 * (u 1 * v 3 - u 3 * v 1) + z 3 * (u 1 * v 2 - u 2 * v 1))
    - y 1 * (z 0 * (u 2 * v 3 - u 3 * v 2) - z 2 * (u 0 * v 3 - u 3 * v 0) + z 3 * (u 0 * v 2 - u 2 * v 0))
    + y 2 * (z 0 * (u 1 * v 3 - u 3 * v 1) - z 1 * (u 0 * v 3 - u 3 * v 0) + z 3 * (u 0 * v 1 - u 1 * v 0))
    - y 3 * (z 0 * (u 1 * v 2 - u 2 * v 1) - z 1 * (u 0 * v 2 - u 2 * v 0) + z 2 * (u 0 * v 1 - u 1 * v 0))

/-- The inner product. -/
def ipr (y z : Fin 4 → ℝ) : ℝ := ∑ r, y r * z r

/-- The table of the inner products of four vectors. -/
def gt (y z u v : Fin 4 → ℝ) : Tb ℝ := fun i j => ipr (![y, z, u, v] i) (![y, z, u, v] j)

/-- The square of the determinant is the determinant of the table. -/
theorem dd_sq {y z u v : Fin 4 → ℝ} (hy : ipr y y = 1) (hz : ipr z z = 1) (hu : ipr u u = 1) (hv : ipr v v = 1) :
    dd y z u v * dd y z u v = gdet (ipr y z) (ipr y u) (ipr y v) (ipr z u) (ipr z v) (ipr u v) := by
  have h : dd y z u v * dd y z u v = ipr y y * ipr z z * ipr u u * ipr v v - ipr y z ^ 2 * ipr u u * ipr v v - ipr u v ^ 2 * ipr y y * ipr z z
      - ipr y u ^ 2 * ipr z z * ipr v v - ipr y v ^ 2 * ipr z z * ipr u u - ipr z u ^ 2 * ipr y y * ipr v v - ipr z v ^ 2 * ipr y y * ipr u u
      + ipr y z ^ 2 * ipr u v ^ 2 + ipr y u ^ 2 * ipr z v ^ 2 + ipr y v ^ 2 * ipr z u ^ 2
      + 2 * (ipr y z * ipr y u * ipr z u * ipr v v + ipr y z * ipr y v * ipr z v * ipr u u + ipr u v * ipr y u * ipr y v * ipr z z
        + ipr u v * ipr z u * ipr z v * ipr y y)
      - 2 * (ipr y z * ipr u v * ipr y u * ipr z v + ipr y z * ipr u v * ipr y v * ipr z u + ipr y u * ipr z v * ipr y v * ipr z u) := by
    unfold dd ipr
    simp only [Fin.sum_univ_four]
    ring
  rw [h, hy, hz, hu, hv]
  unfold gdet
  push_cast
  ring

/-- The trace. -/
theorem tr_eq (y u : Fin 4 → ℝ) : a00 y u + a11 y u = 2 * (ipr y u : ℝ) := by
  unfold a00 a11 m00 m01 m10 m11 ipr
  apply Complex.ext <;> simp [Fin.sum_univ_four] <;> ring

/-- The polarized determinant. -/
noncomputable def pol (y u z v : Fin 4 → ℝ) : ℂ := a00 y u * a11 z v + a00 z v * a11 y u - a01 y u * a10 z v - a01 z v * a10 y u

theorem pol_same (y u v : Fin 4 → ℝ) : pol y u y v = 2 * (ipr y y * ipr u v : ℝ) := by
  unfold pol a00 a11 a01 a10 m00 m01 m10 m11 ipr
  apply Complex.ext <;> simp [Fin.sum_univ_four] <;> ring

theorem pol_same' (y z u : Fin 4 → ℝ) : pol y u z u = 2 * (ipr u u * ipr y z : ℝ) := by
  unfold pol a00 a11 a01 a10 m00 m01 m10 m11 ipr
  apply Complex.ext <;> simp [Fin.sum_univ_four] <;> ring

theorem pol_eq (y z u v : Fin 4 → ℝ) :
    pol y u z v = 2 * (ipr y u * ipr z v + ipr y z * ipr u v - ipr y v * ipr z u - dd y z u v : ℝ) := by
  unfold pol a00 a11 a01 a10 m00 m01 m10 m11 ipr dd
  apply Complex.ext <;> simp [Fin.sum_univ_four] <;> ring

/-- The table with complex numbers. -/
noncomputable def gtc (y z u v : Fin 4 → ℝ) : Tb ℂ := fun i j => ((gt y z u v i j : ℝ) : ℂ)

/-- The matrices fit to the table. -/
theorem fits {y z u v : Fin 4 → ℝ} (hy : ipr y y = 1) (hz : ipr z z = 1) (hu : ipr u u = 1) (hv : ipr v v = 1) :
    (Zq y z u v).Fits (wd (gtc y z u v)) (-(dd y z u v : ℝ)) where
  sq := by
    have h := congrArg (Complex.ofReal) (dd_sq hy hz hu hv)
    simp only [gdet, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_intCast] at h
    rw [neg_mul_neg, h]
    rfl
  tr := by
    have h : ∀ y u, C (a00 y u + a11 y u) = (C 2 * C ((ipr y u : ℝ) : ℂ) : C4) := fun y u => by rw [tr_eq, map_mul]
    unfold Mats.tr wtr
    rw [Fin.sum_univ_four]
    change _ = C (a00 y u + a11 y u) * X 0 + C (a00 y v + a11 y v) * X 1 + C (a00 z u + a11 z u) * X 2 + C (a00 z v + a11 z v) * X 3
    rw [h, h, h, h]
    change C 2 * (C ((ipr y u : ℝ) : ℂ) * X 0 + C ((ipr y v : ℝ) : ℂ) * X 1 + C ((ipr z u : ℝ) : ℂ) * X 2 + C ((ipr z v : ℝ) : ℂ) * X 3) = _
    ring
  dt := by
    have dg : ∀ {y u : Fin 4 → ℝ}, ipr y y = 1 → ipr u u = 1 → (C (a00 y u) * C (a11 y u) - C (a01 y u) * C (a10 y u) : C4) = 1 := by
      intro y u h1 h2
      have h := pol_same y u u
      rw [h1, h2, mul_one, Complex.ofReal_one, mul_one, pol] at h
      have h' : a00 y u * a11 y u - a01 y u * a10 y u = 1 := by linear_combination (1 / 2) * h
      rw [← map_mul, ← map_mul, ← map_sub, h', map_one]
    have q : ∀ {y u z v : Fin 4 → ℝ} {c : ℂ}, pol y u z v = 2 * c →
        (C (a00 y u) * C (a11 z v) + C (a00 z v) * C (a11 y u) - C (a01 y u) * C (a10 z v) - C (a01 z v) * C (a10 y u) : C4) = C 2 * C c :=
      fun h => by rw [← map_mul C 2, ← h]; simp only [pol, map_add, map_sub, map_mul]
    have g00 := dg hy hu
    have g11 := dg hy hv
    have g22 := dg hz hu
    have g33 := dg hz hv
    have g01 := q (c := ((ipr u v : ℝ) : ℂ)) (by rw [pol_same y u v, hy, one_mul])
    have g23 := q (c := ((ipr u v : ℝ) : ℂ)) (by rw [pol_same z u v, hz, one_mul])
    have g02 := q (c := ((ipr y z : ℝ) : ℂ)) (by rw [pol_same' y z u, hu, one_mul])
    have g13 := q (c := ((ipr y z : ℝ) : ℂ)) (by rw [pol_same' y z v, hv, one_mul])
    have g03 := q (pol_eq y z u v)
    have g12 : (C (a00 y v) * C (a11 z u) + C (a00 z u) * C (a11 y v) - C (a01 y v) * C (a10 z u) - C (a01 z u) * C (a10 y v) : C4)
        = C 2 * C ((ipr y v * ipr z u + ipr y z * ipr u v - ipr y u * ipr z v + dd y z u v : ℝ) : ℂ) := q (by
      rw [pol_eq y z v u]
      congr 2
      have : ipr v u = ipr u v := by unfold ipr; exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      unfold dd
      ring)
    have hF : (wd (gtc y z u v)).F + -(dd y z u v : ℝ) = ((ipr y u * ipr z v + ipr y z * ipr u v - ipr y v * ipr z u - dd y z u v : ℝ) : ℂ) := by
      change ((ipr y u : ℝ) : ℂ) * (ipr z v : ℝ) + (ipr y z : ℝ) * (ipr u v : ℝ) - (ipr y v : ℝ) * (ipr z u : ℝ) + _ = _
      push_cast
      ring
    have hG : (wd (gtc y z u v)).G - -(dd y z u v : ℝ) = ((ipr y v * ipr z u + ipr y z * ipr u v - ipr y u * ipr z v + dd y z u v : ℝ) : ℂ) := by
      change ((ipr y v : ℝ) : ℂ) * (ipr z u : ℝ) + (ipr y z : ℝ) * (ipr u v : ℝ) - (ipr y u : ℝ) * (ipr z v : ℝ) - _ = _
      push_cast
      ring
    unfold Mats.dt wdt
    rw [hF, hG]
    simp only [Fin.sum_univ_four]
    change X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3 + C 2 * (C ((ipr u v : ℝ) : ℂ) * (X 0 * X 1 + X 2 * X 3)
        + C ((ipr y z : ℝ) : ℂ) * (X 0 * X 2 + X 1 * X 3) + C _ * (X 0 * X 3) + C _ * (X 1 * X 2))
      = (C (a00 y u) * X 0 + C (a00 y v) * X 1 + C (a00 z u) * X 2 + C (a00 z v) * X 3)
        * (C (a11 y u) * X 0 + C (a11 y v) * X 1 + C (a11 z u) * X 2 + C (a11 z v) * X 3)
        - (C (a01 y u) * X 0 + C (a01 y v) * X 1 + C (a01 z u) * X 2 + C (a01 z v) * X 3)
        * (C (a10 y u) * X 0 + C (a10 y v) * X 1 + C (a10 z u) * X 2 + C (a10 z v) * X 3)
    linear_combination (-(X 0 * X 0 : C4)) * g00 - (X 1 * X 1 : C4) * g11 - (X 2 * X 2 : C4) * g22 - (X 3 * X 3 : C4) * g33
      - (X 0 * X 1 : C4) * g01 - (X 2 * X 3 : C4) * g23 - (X 0 * X 2 : C4) * g02 - (X 1 * X 3 : C4) * g13 - (X 0 * X 3 : C4) * g03
      - (X 1 * X 2 : C4) * g12

end HE.FP
