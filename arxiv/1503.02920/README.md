# Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm

Lean 4 formalization of Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An
Improved MaxSAT Algorithm* (`arXiv:1503.02920`), establishing the complete correctness and
multi-tape Turing-machine running-time bounds `O*(1.3226 ^ k)` for simplified MaxSAT and
`O*(1.3248 ^ k)` for general parameterized unweighted MaxSAT unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
- **Author(s)**: Jianer Chen, Chao Xu
- **Copyright**: Copyright © 2015 Jianer Chen, Chao Xu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1503.02920 (`arXiv:1503.02920`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reused Carriers

Every declaration in this package lives under `namespace Papers.arxiv_1503_02920` and is built
directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` definitions:

- **Propositional CNF & MaxSAT**: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause`,
  `Cslib.Logic.PL.Literal`, `Cslib.Complexity.MaxSATQuery`, `Cslib.Complexity.MaxSATThreshold`,
  `Cslib.Complexity.encMaxSATQuery`, `Cslib.Complexity.encCNF`.
- **Branching vectors**: `Cslib.BranchingVector.charSum`, `Cslib.BranchingVector.branchingRoot`,
  `Cslib.BranchingVector.charSum_antitone`.
- **Set Cover & polynomial-time base case**: `Cslib.Complexity.SetSystem`,
  `Cslib.Complexity.SetCover`, `Cslib.Complexity.encSetSystem`,
  `Cslib.Complexity.Graph.maximumMatching` (used to solve frequency-`≤ 2`, set-size-`≤ 2`
  reduced Set Cover instances in polynomial time via maximum matching).
- **Multi-tape Turing machine complexity & explicit-stack recursion**:
  `Cslib.Complexity.DecidableInTimeO`, `Cslib.Algorithms.StackRecursion.Scheme`,
  `Cslib.Algorithms.StackRecursion.Invariant`, `Turing.MultiTapeTM.ComputableInPolyTime`, and
  `Cslib.GenericRAM.NativeCertificate.FactorTimePolySpace`.

## Source-to-Lean Mapping

Every definition, reduction rule, branching lemma, and complexity theorem compiled from
`main.tex` is formalized 1:1 in `namespace Papers.arxiv_1503_02920`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 `O(k²)` kernelization | `yesInstance_of_two_mul_le_length`, `kernel_large_clause_safe` | `Reductions.lean` |
| Section 3 R-Rules 1–5 | `rRule1_taut_safe`, `rRule1_unit_safe`, `rRule2_safe`, `rRule3_safe`, `rRule4_safe`, `rRule5_safe` | `Reductions.lean` |
| Lemma 1 (`\label{lemchen1}`, line 354, R-Rule 6) | `lemma_lemchen1` (`rRule6_maxSatOpt`) | `Reductions.lean` |
| Lemma 2 (`\label{lemchen2}`, line 415, R-Rule 7) | `lemma_lemchen2` (`rRule7_maxSatOpt`) | `Reductions.lean` |
| Lemma 3 (`\label{br1}`, line 504, B-Rule 1) | `lemma_br1_deg6`, `lemma_br1_three_two` | `BranchingLow.lean` |
| Lemma 4 (`\label{br2}`, line 520, B-Rule 2) | `lemma_br2` | `BranchingRule2.lean` |
| Lemma 5 (`\label{br3}`, line 538, B-Rule 3) | `lemma_br3` | `BranchingMid.lean` |
| Lemma 6 (`\label{br4}`, line 567, B-Rule 4) | `lemma_br4` | `BranchingMid.lean` |
| Lemma 7 (`\label{br5}`, line 596, B-Rule 5) | `lemma_br5` | `BranchingMid.lean` |
| Lemma 8 (`\label{br6}`, line 610, B-Rule 6) | `lemma_br6` | `BranchingMid.lean` |
| Lemma 9 (`\label{br7}`, line 627, B-Rule 7) | `lemma_br7` | `BranchingSkew.lean` |
| Lemma 10 (`\label{br8}`, line 656, B-Rule 8) | `lemma_br8` | `BranchingSkew.lean` |
| Definition 1 (line 691, skewed / evened `(2,2)`-literal) | `IsSkewed`, `IsEvened`, `skewed_or_evened_of_noBRule1to8` | `BranchingSkew.lean` |
| Lemma 11 (`\label{br9}`, line 701, B-Rule 9) | `lemma_br9` | `BranchingHighA.lean` |
| Lemma 12 (`\label{br10}`, line 727, B-Rule 10) | `lemma_br10` | `BranchingHighA.lean` |
| Lemma 13 (`\label{br11}`, line 771, B-Rule 11) | `lemma_br11` | `BranchingHighA.lean` |
| Lemma 14 (`\label{br12}`, line 828, B-Rule 12) | `lemma_br12` | `BranchingHighB.lean` |
| Lemma 15 (`\label{br13}`, line 849, B-Rule 13) | `lemma_br13` | `BranchingHighB.lean` |
| Lemma 16 (`\label{br14}`, line 921, B-Rule 14) | `lemma_br14` | `BranchingHighB.lean` |
| Lemma 17 (`\label{yana}`, line 986) | `lemma_yana` | `Simplified.lean` |
| Theorem 1 (`\label{rooij}`, line 1023, van Rooij–Bodlaender) | `theorem_rooij` (`scScheme_eval`) | `PolyTimeSetCover.lean` |
| Lemma 18 (`\label{chennew}`, line 1038) | `lemma_chennew`, `lemma_chennew_finset`, `maxSatOpt_eq_sub_optCoverSize` | `Simplified.lean` |
| Theorem 2 (`\label{chenthm1}`, line 1080, Simplified MaxSAT) | `theorem_chenthm1` | `MaxSATEval.lean` |
| Theorem 3 (`\label{mainthm}`, line 1131, General MaxSAT) | `theorem_mainthm` (`maxSatScheme_eval`) | `MainAlgorithm.lean` |

### Non-Vacuity Witnesses

Two concrete, non-degenerate joint non-vacuity theorems in `MainAlgorithm.lean` verify that the
paper's structural predicates and languages are jointly inhabited on intended-domain instances:

- `witness_simplified_and_irreducible`: exhibits a 4-variable, 7-clause CNF formula that is
  simultaneously `IsSimplified` and `IsIrreducible`, belongs to `SimplifiedMaxSAT` (and
  `MaxSATThreshold`) at target `6`, and fails `MaxSATThreshold` at target `7`.
- `witness_reduced_setCover`: exhibits a 6-element, 6-set 3-uniform Set Cover instance that is
  `IsSCReduced`, lies in `Bounded4SetCover` at budget `2`, and fails at budget `1`.

## Module Structure

- `Papers/arxiv_1503_02920.lean`: top-level umbrella importing all 25 submodules.
- `Defs.lean`: CNF/MaxSAT semantics, `YesInstance`, `WellFormedCNF`, `cleanCNF`, `litOcc`,
  `unitOcc`, `varDeg`, `ValidBranching`, `mainBase := 21705 / 16384`, plastic-number bounds.
- `Reductions.lean`, `ReductionR1to6.lean`, `ReductionExec.lean`: kernelization, R-Rules 1–7
  (`lemma_lemchen1`, `lemma_lemchen2`), `IsIrreducible`, executable `reduceR1to6Step`, `reduceStep`,
  `reduceAll`, and their soundness/termination specifications.
- `BranchingLow.lean`, `BranchingRule2Helpers.lean`, `BranchingRule2.lean`, `BranchingMid.lean`,
  `BranchingSkew.lean`, `BranchingHighA.lean`, `BranchingHighB.lean`: Definition 1 (`IsSkewed`,
  `IsEvened`), B-Rules 1–14 (`lemma_br1_deg6`–`lemma_br14`), and unified `branchStep`.
- `SetCoverMeasure.lean`, `SetCoverReduce.lean`, `SetCoverBase.lean`,
  `SetCoverBranchHelpers.lean`, `SetCoverBranch.lean`: complete self-contained measure-and-conquer
  algorithm for bounded-4 Set Cover (`scBase := 394 / 393`, Rules 1–5, matching base case,
  branching analysis).
- `Simplified.lean`: `IsSimplified`, `SimplifiedMaxSAT`, `flipToSimplified`, `lemma_yana`,
  `toSetSystem`, and `lemma_chennew`.
- `PolyTimeSetCoverSteps.lean`, `PolyTimeSetCover.lean`: multi-tape polynomial-time step
  certificates, `scScheme`, and `theorem_rooij`.
- `PolyTimeMaxSATReduce.lean`, `PolyTimeMaxSATBranchLow.lean`, `PolyTimeMaxSATBranch.lean`,
  `PolyTimeMaxSAT.lean`: multi-tape polynomial-time certificates for `reduceAll`, `branchStep`,
  `flipToSimplified`, `toSetSystem`, and the unified recursion scheme `maxSatScheme`.
- `MaxSATEval.lean`: `theorem_chenthm1` and `maxSatScheme_eval`.
- `MainAlgorithm.lean`: encoding-length bounds, binary fuel, `theorem_mainthm`, and non-vacuity
  witnesses.
