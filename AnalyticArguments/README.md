# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |

The text covers the case of 15 points from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean), describes the
  configuration and its five inner products, and gives the structure of the proof.
  Lean files: `HE/Statement`, `N15/Exact`, `N15/Endgame`.
* Section 2 proves the lower bound for the energy with a penalty: the kernels around a pair of points, the
  kernels for pairs of pairs, the squares, and the polynomial below $1/(2-2t)$.
  Lean files: `HE/FourPointCore`, `HE/FourPointPair`, `HE/FourPointHarmonic`, `HE/FourPointLevel`,
  `HE/FourPointTotal`, `HE/FourPointTarget`, `N15/Certificate`.
* Section 3 shows why one evaluation of the identity at a point with integer coordinates bounds all its
  coefficients. Lean files: `HE/FourPointEval`, `HE/FourPointDigits`, `HE/FourPointUnique`, `HE/FourPointOrd12`,
  `HE/FourPointMain`, `N15/Value`, `N15/Bound`.
* Section 4 derives from the penalty that every inner product is close to one of the five values, and that one
  of the points has three neighbours of the same kind. Lean files: `HE/Penalty`, `N15/Data`.
* Section 5 determines the kinds of all pairs of points from four points and their Gram matrix.
  Lean files: `HE/FrameReal`, `HE/FrameSound`, `HE/CloseModel`, `N15/Colours`.
* Section 6 proves the local theorem and completes the proof.
  Lean files: `HE/LocalAlgebra`, `HE/LocalApprox`, `HE/FormCheck`, `HE/Final`, `N15/Data`, `N15/Endgame`.
* Section 7 compares the proof with the original proof of Lukas Liehr, and contains the references.

The files `HE/…` are in the folder [LeanCode](../LeanCode/README.md), the files `N15/…` in the folder
[Certificates](../Certificates/README.md).
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
