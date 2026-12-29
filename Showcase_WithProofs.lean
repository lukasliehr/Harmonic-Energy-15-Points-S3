import Mathlib
import HE.Euclidean
import N15.Main

/-!
# The minimal harmonic energy of 15 points on the three-sphere

The *harmonic energy* of distinct points on the unit sphere `S³` of `ℝ⁴` is the sum of `1 / |x - y|²`
over all pairs of points. Which positions of `n` points have the least energy? This file states the
solution for `n = 15`: two regular triangles on orthogonal great circles, together with nine points on
the torus between these circles, are the best configuration. It is unique up to orthogonal
transformations and relabelling of the points, and its energy is
`883 / 14 - 27 √2 / 7 = 57.6166048308…` (`minimal_energy_15_points`).

The definitions and the statement are the same as in `Showcase.lean`. The proof uses the theorem
`HE.harmonic15` of the library, which says the same in terms of coordinates and orthogonal matrices;
`HE.Euclidean` translates it into the language of Euclidean space.
-/

noncomputable section

namespace HarmonicEnergy15

/-! ## Configurations and their energy -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Fifteen distinct points on the unit sphere `S³` of `ℝ⁴`. The points have the labels `0, …, 14`,
and `Y i` is the point with the label `i`. -/
def IsConfiguration (Y : Fin 15 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The harmonic energy: the sum of `1 / |x - y|²` over all pairs of points. -/
def energy (Y : Fin 15 → Point) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ‖Y i - Y j‖ ^ 2

/-- The points of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 15)` is the type of the permutations
of the labels `0, …, 14`. -/
def Congruent (Y Z : Fin 15 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 15)), ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the least possible energy, and the configurations with the same
energy are exactly its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 15 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    energy Z ≤ energy Y ∧ (energy Y = energy Z ↔ Congruent Y Z)

/-! ## Two triangles and nine points on a torus -/

/-- The first coordinate of the vertex `ω ^ j` of a regular triangle, `ω = exp (2 π i / 3)`. -/
def c (j : ℕ) : ℝ := Real.cos (2 * Real.pi * j / 3)

/-- The second coordinate of the vertex `ω ^ j` of a regular triangle, `ω = exp (2 π i / 3)`. -/
def s (j : ℕ) : ℝ := Real.sin (2 * Real.pi * j / 3)

/-- The best configuration. With `ℝ⁴ = ℂ²` and `ω = exp (2 π i / 3)` it consists of the triangle of the
points `(-ω ^ j, 0)`, the triangle of the points `(0, -ω ^ k)` and the nine points `(ω ^ j, ω ^ k) / √2`,
for `j, k = 0, 1, 2`. Here `!₂[x, y, z, w]` is the Euclidean vector with coordinates `(x, y, z, w)`,
`a • v` is the multiple of the vector `v` by the number `a`, and `![x₀, …, x₁₄]` is the family with the
entries `x₀, …, x₁₄`. -/
def X : Fin 15 → Point :=
  ![!₂[-c 0, -s 0, 0, 0],
    !₂[-c 1, -s 1, 0, 0],
    !₂[-c 2, -s 2, 0, 0],
    !₂[0, 0, -c 0, -s 0],
    !₂[0, 0, -c 1, -s 1],
    !₂[0, 0, -c 2, -s 2],
    (1 / √2) • !₂[c 0, s 0, c 0, s 0],
    (1 / √2) • !₂[c 0, s 0, c 1, s 1],
    (1 / √2) • !₂[c 0, s 0, c 2, s 2],
    (1 / √2) • !₂[c 1, s 1, c 0, s 0],
    (1 / √2) • !₂[c 1, s 1, c 1, s 1],
    (1 / √2) • !₂[c 1, s 1, c 2, s 2],
    (1 / √2) • !₂[c 2, s 2, c 0, s 0],
    (1 / √2) • !₂[c 2, s 2, c 1, s 1],
    (1 / √2) • !₂[c 2, s 2, c 2, s 2]]

/-! ## The main theorem -/

/-- **The minimal harmonic energy of 15 points on `S³`.** The configuration `X` has the following
properties.

* No 15 distinct points of the sphere have a smaller energy than `X`, and a configuration `Y` has the
  same energy exactly when it arises from `X` by an orthogonal transformation and a relabelling of the
  points.
* The energy of `X` is `883 / 14 - 27 √2 / 7`.
* This number is `57.6166048308…`. -/
theorem minimal_energy_15_points :
    IsUniqueMinimizer X ∧
    energy X = 883 / 14 - 27 * √2 / 7 ∧
    57.6166048308 < energy X ∧ energy X < 57.6166048309 := by
  obtain ⟨unique, value⟩ := HE.harmonic15
  -- the coordinates of the points
  have coordinates : ∀ i k, X i k = HE.X15 i k := fun i k => by
    fin_cases i <;> fin_cases k <;> simp [X, HE.X15, c, s]
  have value' : energy X = 883 / 14 - 27 * √2 / 7 := by
    rw [← value]
    exact (HE.euclideanEnergy_eq X).trans
      (congrArg HE.energy (funext fun i => funext fun k => coordinates i k))
  have h1 : (1.41421356237 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < (1.41421356238 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨HE.euclidean unique coordinates, value', ?_, ?_⟩ <;> rw [value'] <;> norm_num <;> linarith

end HarmonicEnergy15

/-- info: 'HarmonicEnergy15.minimal_energy_15_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HarmonicEnergy15.minimal_energy_15_points
