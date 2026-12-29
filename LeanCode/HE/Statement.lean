module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The minimal harmonic energy of 11, 12, 13 and 15 points on the three-sphere: the statements

This file contains the statements of the theorems and nothing else. It uses the real numbers, finite sums, the cosine
and the sine and the orthogonal group of Mathlib, and no other file of this project.

A configuration of `N` points is given by its coordinates, `x : Fin N → Fin 4 → ℝ`. Its harmonic energy is
`energy x = ∑_{i < j} 1 / |x i - x j|²`. All statements are about configurations of *distinct* points of the unit
sphere: for two equal points Lean evaluates `1 / 0` to `0`, whereas the energy of such a configuration is infinite.

* `Harmonic15`: the fifteen points `(-ω^j, 0)`, `(0, -ω^k)`, `(ω^j, ω^k) / √2` of `ℂ² = ℝ⁴`, `ω = exp (2 π i / 3)`, are
  the unique minimizer up to orthogonal maps and relabelling, and the minimum is `883 / 14 - 27 √2 / 7`.
* `Harmonic12`: the twelve points `(√p exp (π i j / 3), √(1 - p) exp (π i j / 2))` are the unique minimizer, where `p` is
  the unique minimum point on `(0, 1)` of their energy `G12 p`, an explicit rational function.
* `Harmonic13`: the thirteen points `(ω^j, ω^(5 j)) / √2`, `ω = exp (2 π i / 13)`, are the unique minimizer, and the minimum
  is `208 / 5`.
* `Harmonic11`: there is a critical configuration whose coordinates agree with a table up to `10⁻¹¹`; it is the unique
  minimizer, and its energy lies between `28.208956505018555` and `28.208956505018684`.
* `LowerBound N B`: the energy of `N` points is at least `B`.
-/

@[expose] public section

namespace HE

open Finset

/-! ## Definitions -/

/-- The harmonic energy of `N` points of `ℝ⁴` that are given by their coordinates. -/
noncomputable def energy {N : ℕ} (x : Fin N → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ∑ k, (x i k - x j k) ^ 2

/-- All points lie on the unit sphere. -/
def OnSphere {N : ℕ} (x : Fin N → Fin 4 → ℝ) : Prop := ∀ i, ∑ k, x i k ^ 2 = 1

/-- The configuration `y` arises from `x` by an orthogonal map and a relabelling of the points. -/
def Congruent {N : ℕ} (x y : Fin N → Fin 4 → ℝ) : Prop :=
  ∃ U ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ σ : Equiv.Perm (Fin N), ∀ i, y i = U.mulVec (x (σ i))

/-- The configuration `X` consists of distinct points of the unit sphere, every configuration of the same number of
distinct points of the unit sphere has at least the energy of `X`, and if the energies are equal, then it arises from
`X` by an orthogonal map and a relabelling. -/
def UniqueMinimizer {N : ℕ} (X : Fin N → Fin 4 → ℝ) : Prop :=
  OnSphere X ∧ Function.Injective X ∧
    ∀ x : Fin N → Fin 4 → ℝ, OnSphere x → Function.Injective x →
      energy X ≤ energy x ∧ (energy x = energy X → Congruent X x)

/-- The energy of `N` distinct points of the unit sphere is at least `B`. -/
def LowerBound (N : ℕ) (B : ℝ) : Prop :=
  ∀ x : Fin N → Fin 4 → ℝ, OnSphere x → Function.Injective x → B ≤ energy x

/-! ## Fifteen points -/

/-- The minimizer for fifteen points: with `ω = exp (2 π i / 3)` and `ℝ⁴ = ℂ²`, the points `0, 1, 2` are `(-ω^j, 0)`, the
points `3, 4, 5` are `(0, -ω^k)`, and the points `6 + 3 j + k` are `(ω^j, ω^k) / √2`, for `j, k = 0, 1, 2`. -/
noncomputable def X15 (n : Fin 15) : Fin 4 → ℝ :=
  if n.val < 3 then ![-Real.cos (2 * Real.pi * n.val / 3), -Real.sin (2 * Real.pi * n.val / 3), 0, 0]
  else if n.val < 6 then
    ![0, 0, -Real.cos (2 * Real.pi * (n.val - 3 : ℕ) / 3), -Real.sin (2 * Real.pi * (n.val - 3 : ℕ) / 3)]
  else
    ![1 / √2 * Real.cos (2 * Real.pi * ((n.val - 6) / 3 : ℕ) / 3), 1 / √2 * Real.sin (2 * Real.pi * ((n.val - 6) / 3 : ℕ) / 3),
      1 / √2 * Real.cos (2 * Real.pi * ((n.val - 6) % 3 : ℕ) / 3), 1 / √2 * Real.sin (2 * Real.pi * ((n.val - 6) % 3 : ℕ) / 3)]

/-- **The theorem for fifteen points on the three-sphere**, as a proposition. -/
def Harmonic15 : Prop := UniqueMinimizer X15 ∧ energy X15 = 883 / 14 - 27 * √2 / 7

/-! ## Twelve points -/

/-- The configurations `C_p`: with `ℝ⁴ = ℂ²`, the point `j` is `(√p exp (π i j / 3), √(1 - p) exp (π i j / 2))`. -/
noncomputable def X12 (p : ℝ) (j : Fin 12) : Fin 4 → ℝ :=
  ![√p * Real.cos (Real.pi * j.val / 3), √p * Real.sin (Real.pi * j.val / 3),
    √(1 - p) * Real.cos (Real.pi * j.val / 2), √(1 - p) * Real.sin (Real.pi * j.val / 2)]

/-- The energy of the configuration `C_p`. -/
noncomputable def G12 (p : ℝ) : ℝ :=
  24 / (2 - p) + 12 / (4 - p) + 6 / (1 + p) + 4 / p + 3 / (2 * (1 - p))

/-- **The theorem for twelve points on the three-sphere**, as a proposition: the function `G12` has a unique minimum point
`p` on `(0, 1)`, the configuration `C_p` is the unique minimizer, and the least energy is `G12 p = 34.4236445004…`. -/
def Harmonic12 : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < 1 ∧ (∀ q : ℝ, 0 < q → q < 1 → q ≠ p → G12 p < G12 q) ∧
    UniqueMinimizer (X12 p) ∧ energy (X12 p) = G12 p ∧
    0.5096860969 < p ∧ p < 0.5096860970 ∧ 34.4236445004 < G12 p ∧ G12 p < 34.4236445005

/-! ## Thirteen points -/

/-- The minimizer for thirteen points: with `ω = exp (2 π i / 13)` and `ℝ⁴ = ℂ²`, the point `j` is `(ω^j, ω^(5 j)) / √2`. -/
noncomputable def X13 (j : Fin 13) : Fin 4 → ℝ :=
  ![1 / √2 * Real.cos (2 * Real.pi * j.val / 13), 1 / √2 * Real.sin (2 * Real.pi * j.val / 13),
    1 / √2 * Real.cos (2 * Real.pi * (5 * j.val) / 13), 1 / √2 * Real.sin (2 * Real.pi * (5 * j.val) / 13)]

/-- **The theorem for thirteen points on the three-sphere**, as a proposition. -/
def Harmonic13 : Prop := UniqueMinimizer X13 ∧ energy X13 = 208 / 5

/-! ## Eleven points -/

/-- The table of the coordinates for eleven points: five points on a great sphere and three pairs of mirror images. -/
noncomputable def table11 : Fin 11 → Fin 4 → ℝ :=
  ![![1.000000000000, 0.000000000000, 0.000000000000, 0],
    ![0.204454030967, -0.572648350007, -0.793896981009, 0],
    ![0.037534199607, 0.999295343660, 0.000000000000, 0],
    ![0.329635517510, 0.162161623544, 0.930077434112, 0],
    ![-0.802319025204, -0.018255183326, -0.596616233502, 0],
    ![0.036946433900, -0.755382624726, 0.262788742166, 0.599144496991],
    ![0.036946433900, -0.755382624726, 0.262788742166, -0.599144496991],
    ![0.222436360676, 0.291555630657, -0.457910355427, 0.809836703338],
    ![0.222436360676, 0.291555630657, -0.457910355427, -0.809836703338],
    ![-0.639541758191, 0.181824347166, 0.425355742370, 0.614002230240],
    ![-0.639541758191, 0.181824347166, 0.425355742370, -0.614002230240]]

/-- The configuration `x` is a critical point of the energy on the product of the spheres: for every `i` the vector
`∑_{j ≠ i} |x i - x j|⁻⁴ x j` is a multiple of `x i`. -/
def Critical {N : ℕ} (x : Fin N → Fin 4 → ℝ) : Prop :=
  ∀ i, ∃ c : ℝ, ∀ l, ∑ j with j ≠ i, 1 / (∑ k, (x i k - x j k) ^ 2) ^ 2 * x j l = c * x i l

/-- **The theorem for eleven points on the three-sphere**, as a proposition: there is a critical configuration whose
coordinates agree with the table up to `10⁻¹¹`, it is the unique minimizer, and its energy is `28.208956505018…`. -/
def Harmonic11 : Prop :=
  ∃ X : Fin 11 → Fin 4 → ℝ, (∀ i k, |X i k - table11 i k| ≤ 1 / 10 ^ 11) ∧ Critical X ∧ UniqueMinimizer X ∧
    28.208956505018555 ≤ energy X ∧ energy X ≤ 28.208956505018684

end HE
