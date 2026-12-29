# The minimal harmonic energy of 15 points on S³

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution to the minimization problem of the harmonic energy of
$N=15$ points on the sphere $S^3$. The main theorem says that two regular triangles on orthogonal
great circles together with nine points on the torus between them are the unique minimizer of the
harmonic energy, and that the minimal energy is $\frac{883}{14}-\frac{27\sqrt2}{7}$.

![The minimizer for 15 points on the three-sphere: a grid of nine points on a torus, a triangle on the middle circle of its tube and a triangle on its axis. The torus rotates about its axis.](Visualization/two-triangles-and-torus.svg)

## Preliminaries

The *harmonic energy* of a configuration $Y=(y_1,\ldots,y_{15})$ of fifteen distinct points on the
unit sphere $S^3\subset\mathbb{R}^4$ is

```math
E(Y)=\sum_{1\le i\lt j\le 15}\frac{1}{\lVert y_i-y_j\rVert^{2}}.
```

It is the electrostatic energy of unit charges at the points of $Y$: the potential of a point
charge in $\mathbb{R}^4$ is proportional to $1/r^2$.

In what follows, let $\mathbb{R}^4=\mathbb{C}^2$ and $\omega=e^{2\pi i/3}$, and let $X$ be the
configuration that consists of the fifteen points

```math
(-\omega^j,\,0),\qquad (0,\,-\omega^k),\qquad \tfrac{1}{\sqrt2}\,(\omega^j,\,\omega^k),\qquad j,k=0,1,2:
```

two regular triangles on orthogonal great circles of $S^3$, and nine points on the torus in the
middle between the two circles. The inner products of two different points of $X$ take the
following five values:

| Inner product | $-\frac{\sqrt2}{2}$ | $-\frac12$ | $0$ | $\frac14$ | $\frac{\sqrt2}{4}$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number of pairs | 18 | 24 | 9 | 18 | 36 |

## Formalized theorem

**Theorem.** The configuration $X$ from above has the following properties:

1. Every configuration $Y$ of 15 distinct points on $S^3$ satisfies $E(Y)\ge E(X)$, with equality
   if and only if $Y$ arises from $X$ by an orthogonal transformation and a relabelling of the
   points.
2. The minimal energy is $E(X)=\frac{883}{14}-\frac{27\sqrt2}{7}=57.6166048308\ldots$

`minimal_energy_15_points` is the Lean formulation of this theorem. The following declaration
is from [Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `energy` is the harmonic energy $E$.

```lean
theorem minimal_energy_15_points :
    IsUniqueMinimizer X ∧
    energy X = 883 / 14 - 27 * √2 / 7 ∧
    57.6166048308 < energy X ∧ energy X < 57.6166048309
```

<table><tr><td>

**Dependencies:** The proof of `minimal_energy_15_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/HE/Statement.lean](LeanCode/HE/Statement.lean): the theorem in the coordinates of
  the proof, `HE.Harmonic15`.
- [LeanCode/HE/FourPointTotal.lean](LeanCode/HE/FourPointTotal.lean): the identity between
  polynomials in the six inner products of four points which gives a lower bound for the energy,
  `HE.FP.total`.
- [LeanCode/HE/FourPointUnique.lean](LeanCode/HE/FourPointUnique.lean): the value of the identity
  at one point with very large integer coordinates bounds all its coefficients, `HE.FP.nrm_le`.
- [LeanCode/HE/FourPointTarget.lean](LeanCode/HE/FourPointTarget.lean): the lower bound for the
  energy with a penalty for every inner product that does not occur in the minimizer,
  `HE.FP.penaltyBound_of`.
- [LeanCode/HE/FrameSound.lean](LeanCode/HE/FrameSound.lean): the inner products of four points
  determine those of all points, `HE.Frame.found_of`.
- [LeanCode/HE/LocalApprox.lean](LeanCode/HE/LocalApprox.lean): uniqueness in a neighbourhood of
  the minimizer, `HE.Local.local_min`.
- [LeanCode/HE/Final.lean](LeanCode/HE/Final.lean): optimality and uniqueness from the parts of
  the proof, `HE.unique_of`.
- [Certificates/N15/Bound.lean](Certificates/N15/Bound.lean): the lower bound for the energy with
  the penalty, from the certificate of the four-point bound, `HE.FP.N15.penaltyBound`.
- [Certificates/N15/Main.lean](Certificates/N15/Main.lean): the theorem
  `HE.harmonic15 : HE.Harmonic15`. [LeanCode/HE/Euclidean.lean](LeanCode/HE/Euclidean.lean)
  translates it into the statement of the showcase file.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The proof for 15 points with its certificates: 8 Lean modules with exact data, the kernel checks and the statements that follow from them. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: statements, checkers, soundness theorems, and the general theorems of the proof. |
| [Visualization](Visualization) | The animation above, an SVG file of 77 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the library, the certificates and both
showcase files, run

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build --log-level=warning
```

`Showcase.lean` produces one expected `sorry` warning. `LEAN_NUM_THREADS` is the number of
modules compiled at a time. A complete build compiles the 66 modules of this repository on
top of Mathlib.
