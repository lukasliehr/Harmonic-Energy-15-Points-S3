# Certificates

The Lean modules of the proof for 15 points, with the data of its certificates: 8 modules
with 0.6 MB of source. They form the Lake library `N15`; the module `N15.Main` is the file
`N15/Main.lean`. The definitions, the checkers and the general theorems are in the folder
[LeanCode](../LeanCode).

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Certificate](N15/Certificate.lean) | The certificate of the four-point bound: matrices of integers, stored by columns, each column as one or a few natural numbers. | |
| [Value](N15/Value.lean) | The value of the identity at one point, in four parts, and the check of its digits. | `HE.FP.N15.value_ok` |
| [Bound](N15/Bound.lean) | The lower bound for the energy with the penalty. | `HE.FP.N15.penaltyBound` |
| [Exact](N15/Exact.lean) | Exact facts about the best configuration. | `HE.X15_eqZ`, `HE.gram15_ok`, `HE.crit15_ok` |
| [Data](N15/Data.lean) | The penalty and its tolerances, and the quadratic form of the local theorem. | `HE.psd15_ok` |
| [Colours](N15/Colours.lean) | The patterns of the colours of four points, with their certificates. | |
| [Endgame](N15/Endgame.lean) | The theorem from the lower bound. | `HE.harmonic15_of` |
| [Main](N15/Main.lean) | The theorem in the form of the library. | `HE.harmonic15` |

The showcase file [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) imports `N15.Main` and
`HE.Euclidean` and translates `HE.harmonic15` into the language of Euclidean space.

## The computer-assisted proof

Lukas Liehr solved the problem for 15 points with a computer-assisted proof in the repository
[HarmonicEnergy](https://github.com/lukasliehr/HarmonicEnergy). The formalization follows the plan
of that proof, with new certificates. Section 7 of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) compares
the two proofs.
