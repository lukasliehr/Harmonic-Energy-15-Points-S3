# LeanCode

The Lean code of the verification: the statements, the checkers with their soundness theorems, and
the general theorems of the proof. The data on which the checkers run and the modules of the proof
that are specific to 15 points are the Lean modules of [Certificates](../Certificates). The folder
is the source directory of three Lake libraries; the module `HE.Statement` is the file
`HE/Statement.lean`.

| Path | Files | Lines | Contents |
| --- | ---: | ---: | --- |
| [HE](HE) | 45 | 11,229 | The statements, the four-point bound, the way from the bound to the configuration, and the local theorem. |
| [CAP](CAP) | 10 | 2,124 | Modules of Lukas Liehr's library Lean4CAP: a checker for positive definite matrices of integers, vectors that are stored in one natural number, and positive definite polynomials on the sphere. |
| [CAPNumeral](CAPNumeral) | 1 | 75 | The notation `hex% "…"` for long numbers. |

No file uses `native_decide`, `sorry` or an additional axiom. The finite checks are statements that
the Lean kernel decides by evaluation (`decide +kernel`).
[Showcase_WithProofs.lean](../Showcase_WithProofs.lean) tests during the build that the theorem
depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only
(`#guard_msgs in #print axioms …`).

## The statements

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Statement](HE/Statement.lean) | The energy, the configurations, and the statement of the theorem in terms of coordinates. The file is that of the common library of several cases: it also contains the statements for 11, 12 and 13 points, whose proofs are not part of this repository. | `HE.energy`, `HE.UniqueMinimizer`, `HE.Harmonic15` |
| [Euclidean](HE/Euclidean.lean) | From coordinates and orthogonal matrices to the norm and the isometries of Euclidean space, the language of the showcase files. | `HE.euclidean` |

## The four-point bound

| Module | Contents | Main declarations |
| --- | --- | --- |
| [FourPointCore](HE/FourPointCore.lean), [FourPointTotal](HE/FourPointTotal.lean) | The polynomial identity in the six inner products of four points, for every type with addition and multiplication. | `HE.FP.Cert`, `HE.FP.total` |
| [FourPointPair](HE/FourPointPair.lean), [FourPointHarmonic](HE/FourPointHarmonic.lean), [FourPointLevel](HE/FourPointLevel.lean) | The kernels of the identity are positive definite. |  |
| [WedgeAlg](HE/WedgeAlg.lean), [WedgeGauss](HE/WedgeGauss.lean), [WedgePos](HE/WedgePos.lean) and the other files `Wedge…`, `FourPointWedge…` | A further family of positive definite kernels for pairs of pairs. The certificate for 15 points does not use it. | `HE.FP.wK_nonneg` |
| [FourPointSum](HE/FourPointSum.lean) | Sums over all choices of four points. |  |
| [FourPointFast](HE/FourPointFast.lean), [FourPointEval](HE/FourPointEval.lean) | The fast evaluation of the identity at one point, and the proof that it is correct. | `HE.FP.value_eq` |
| [FourPointDigits](HE/FourPointDigits.lean), [FourPointOrder](HE/FourPointOrder.lean), [FourPointSlots](HE/FourPointSlots.lean), [FourPointUnique](HE/FourPointUnique.lean), [FourPointOrd12](HE/FourPointOrd12.lean) | From the digits of one integer to a bound for all coefficients of a symmetric polynomial. | `HE.FP.nrm_le` |
| [FourPointRel](HE/FourPointRel.lean), [FourPointTotalRel](HE/FourPointTotalRel.lean) | The same formulas read with real numbers, polynomials, integers and bounds. |  |
| [FourPointMain](HE/FourPointMain.lean), [FourPointTarget](HE/FourPointTarget.lean) | The bound for the energy with the penalty, from the finite checks. | `HE.FP.resid_small`, `HE.FP.penaltyBound_of` |

## From the bound to the configuration

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Penalty](HE/Penalty.lean) | A small penalty puts every inner product close to one of the values, which is the colour of the pair. One of the points has three neighbours of a certain colour. | `HE.cells_sound`, `HE.exists_three` |
| [FrameKernel](HE/FrameKernel.lean), [FrameReal](HE/FrameReal.lean), [FrameCast](HE/FrameCast.lean), [FrameFast](HE/FrameFast.lean), [FrameCands](HE/FrameCands.lean), [FrameList](HE/FrameList.lean), [FrameSound](HE/FrameSound.lean) | The colours of four points determine the colours of all points: the checker and its soundness. | `HE.Frame.found_of` |
| [CloseModel](HE/CloseModel.lean) | A configuration of small energy is close to the best one, after a relabelling. | `HE.close_model` |

## The local theorem

| Module | Contents | Main declarations |
| --- | --- | --- |
| [LocalAlgebra](HE/LocalAlgebra.lean), [LocalApprox](HE/LocalApprox.lean) | Near the best configuration the energy is larger, if a quadratic form is positive definite. | `HE.Local.local_core`, `HE.Local.local_min` |
| [FormKernel](HE/FormKernel.lean), [FormSound](HE/FormSound.lean), [FormCheck](HE/FormCheck.lean) | The check of this quadratic form with integers. |  |
| [Final](HE/Final.lean) | The three parts together. | `HE.unique_of` |

## Lean4CAP

The folder [CAP](CAP) and the file [CAPNumeral/Hex.lean](CAPNumeral/Hex.lean) are unchanged modules of
Lukas Liehr's library Lean4CAP: a checker for positive definite matrices of integers (`CAP.PSD`),
vectors that are stored in one natural number (`CAP.Core`), the positive definiteness of the first Chebyshev
polynomials of the second kind on $S^3$ (`CAP.Schema.LP.Gegenbauer4`), and the notation `hex%` for long numbers.

## Differences from the development repository

The modules were developed in a repository that contains the proofs for 12, 13 and 15 points with
one common library. This folder contains the files of that library which the proof for 15 points
imports, without changes.
