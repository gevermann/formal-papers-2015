# A Combinatorial Model of Interference in Frequency Hopping Schemes (`arXiv:1508.02570v1`)

Lean 4 formalization of Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference in Frequency Hopping Schemes*, `arXiv:1508.02570v1`.

## Source & Attribution

- **Title**: *A Combinatorial Model of Interference in Frequency Hopping Schemes*
- **Author(s)**: Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M. Martin
- **Copyright**: Copyright © 2015 Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M. Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1508.02570 (`arXiv:1508.02570v1`); arXiv cs.IT (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, constructions, lemmas, theorems, corollaries, examples, and performance tables in `archive.tex` (`arXiv:1508.02570v1`, Sections 2–5) are formalized inside `namespace Papers.arxiv_1508_02570` and proved under standard Lean axioms. Three minor boundary/exponent statement discrepancies in the compiled source text are accompanied by compiling counterexamples and sharp repaired theorems under `## Formalization Notes` below.

## Shared Mathematical Foundations

- **Words, Hamming distance, and minimum distance**: `Fin v → F`, `hammingDist`, `hammingNorm` (`Mathlib.InformationTheory.Hamming`), and `Set.hammingMinDist` (`TauCeti.InformationTheory.Coding.MinimumDistance.Basic`).
- **MDS and Reed–Solomon codes**: `TauCeti.IsMDS`, `Set.natCard_le_pow_card_sub_hammingMinDist_add_one` (`PaperLib.InformationTheory.Coding.SingletonBound`), and `TauCeti.reedSolomonCode` (`PaperLib.InformationTheory.Coding.ReedSolomon`).
- **Frameproof and $(w, \delta)$-cover-free codes**: `Set.IsFrameproofCode` (`PaperLib.InformationTheory.SeparableCode.Basic`) and `Set.coordAgreement`, `Finset.coordAgreement`, `Set.IsCoverFreeCode`, `Finset.IsCoverFreeCode` (`PaperLib.InformationTheory.SeparableCode.CoverFreeCode`).
- **Orthogonal arrays and Latin squares**: `Matrix.IsOrthogonalArray` (`PaperLib.Combinatorics.BlockDesign.OrthogonalArray`), `OrthogonalArray.IsOrthogonalArray` (`PaperLib.Combinatorics.OrthogonalArray.Basic`), `Set.IsOrthogonalArray`, `Finset.IsOrthogonalArray` (`PaperLib.InformationTheory.Coding.OrthogonalArrayMDS`), and `IsLatinSquare`, `LatinSquare` (`PaperLib.Combinatorics.LatinSquare.Basic`).

## Module Map

| Module | Paper Section(s) | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_1508_02570.lean` | All | Top-level umbrella re-exporting all nine modules of the formalization. |
| `Papers/arxiv_1508_02570/Defs.lean` | Section 2 | `(v, k, m)`-frequency hopping schemes (`IsFHS`), `(v, k, m; d)`-codes (`IsFHSCode`), cyclic shifts (`periodicShift`), and periodic Hamming auto-/cross-correlations (`periodicHammingCorr`, `maxSetCorr`). |
| `Papers/arxiv_1508_02570/PairwiseCorrelation.lean` | Section 2 | Lempel–Greenberger bounds (`lempel_greenberger_bound_one`, `lempel_greenberger_bound_two`), Peng–Fan bound (`peng_fan_bound`), optimality predicates (`IsLGOptimalSeq`, `IsLGOptimalPair`, `IsPengFanOptimal`), and optimal sequence witnesses. |
| `Papers/arxiv_1508_02570/Throughput.lean` | Section 3.1 | Hamming group correlation (`hammingGroupCorr`) and individual, subset, and scheme-wide average and worst-case $w$-throughput (`seqThroughput`, `avgSchemeThroughput`, `worstSchemeThroughput`). |
| `Papers/arxiv_1508_02570/JammerModel.lean` | Section 3.2 | $(\theta_1, \theta_2)$-adaptive (`IsAdaptiveJammer`), broadband (`IsBroadbandJammer`), and constant (`IsConstantJammer`) jammers, jammed throughput (`jammedSeqThroughput`), all six Table 1 adversarial throughput measures, and singleton/broadband constant jammer witnesses. |
| `Papers/arxiv_1508_02570/CoverFreeEquivalence.lean` | Sections 4.1–4.2 | Equivalence between $(w, \alpha)$-cover-freeness and worst-case $w$-throughput $> \alpha$ (`isCoverFreeCode_iff_lt_worstSchemeThroughput`), constant-weight-one schemes (`weightOneFHS`), Staddon–Stinson–Wei minimum-distance criterion (`isCoverFreeCode_of_isFHSCode_hammingMinDist_gt`, `lt_worstSchemeThroughput_of_isFHSCode_hammingMinDist_gt`), Reed–Solomon cover-free schemes (`reedSolomonFHS`), and a ternary repetition witness. |
| `Papers/arxiv_1508_02570/ChannelMitigation.lean` | Section 4.3 | Channel multiplicities, jamming mitigation properties `MitigationM1`–`MitigationM3`, uniform-coalition channel guessing probability (`activeChannelProb`), equivalence between $\mathrm{OA}_1(m^{t'}, v, m, t')$ and $(v, m^{t'}, m; v - t' + 1)$-MDS codes (`isOrthogonalArray_one_iff_isFHSCode_mds`), and a joint `ZMod 3` witness. |
| `Papers/arxiv_1508_02570/JammingResistance.lean` | Section 4.3 | Adaptive $(1/m, 1/m)$-jammer search space (`jammerSearchSpace`), closed-form cardinality $(m - 1)^B m^{t' - t}$ (`card_jammerSearchSpace_eq`), $t'$-slot active-sequence identification lower bound (`jammerSearchSpace_gt_one_of_lt_strength`, `jammer_cannot_identify_active_lt_strength`), and the $(3, 3^2, 3)$ overflow example (`unluckyExampleFHS`). |
| `Papers/arxiv_1508_02570/ReedSolomonPerformance.lean` | Section 4.3 | Prime-field Reed–Solomon frequency hopping schemes (`reedSolomonZMod`) and verification of all 12 Table 2 parameter rows over $p \in \{23, 37, 59, 79\}$. |
| `Papers/arxiv_1508_02570/LatinSquareScheme.lean` | Section 5 | Strongly resilient Latin square (`sR-LS`) scheme (`shiftLatinSquare`, `srlsSeq`, `srlsFHS`), $(v, v, v; v)$ and $(v, v^v, v; 1)$ MDS/OA viewpoints, optimal worst-case $w$-throughput $1$, and full-session adaptive jammer resilience (`ambientZModFHS_full_session_resilience`). |

## Formalization Notes

Three minor boundary/exponent statement discrepancies in `archive.tex` (`arXiv:1508.02570v1`) are recorded with compiling counterexamples and sharp repaired theorems inside `namespace Papers.arxiv_1508_02570`:

1. **Strict inequality boundary in the $w = 1$ cover-free note (`archive.tex:328`, `arXiv:1508.02570v1`)**:
   Following Definition 4.1 (`\label{defCFC1}`, equation `\label{CFCs}`, line 325), which defines a $(w, \alpha)$-cover-free code via the strict inequality $\lvert I(\mathbf{Z}, \mathcal{S}')\rvert < (1 - \alpha)v$, line 328 states that a $(v, k, m; d)$-code is a $(1, d/v)$-CFC. For any nontrivial $(v, k, m; d)$-code ($k \ge 2$), choosing distinct codewords $\mathbf{Y}, \mathbf{Z} \in \mathcal{S}$ attaining $d_{\mathrm{H}}(\mathbf{Z}, \mathbf{Y}) = d$ gives $\lvert I(\mathbf{Z}, \{\mathbf{Y}\})\rvert = v - d = (1 - d/v)v$, which violates the strict inequality at $\alpha = d/v$. Under Theorem 4.2, a $(v, k, m; d)$-code has exact worst-case $1$-throughput $d/v$, so it is $(1, \alpha)$-cover-free if and only if $\alpha < d/v$ (and in particular for $\alpha = (d - 1)/v$).
   - Counterexample theorems: `Papers.arxiv_1508_02570.not_isCoverFreeCode_one_minDist_div_of_isFHSCode` and the concrete $(3, 2, 2; 2)$-code `Papers.arxiv_1508_02570.counterexample_line328_not_cfc_at_minDist_div` over `ZMod 2`.
   - Repaired theorems: `Papers.arxiv_1508_02570.isCoverFreeCode_one_iff_of_isFHSCode`, `Papers.arxiv_1508_02570.isCoverFreeCode_one_sub_one_div_of_isFHSCode`, and `Papers.arxiv_1508_02570.worstSchemeThroughput_one_of_isFHSCode`.

2. **Polynomial degree bound in the Reed–Solomon example (`archive.tex:360-362`, Example 4.6, `arXiv:1508.02570v1`)**:
   Lines 360–361 write the Reed–Solomon evaluation degree bound as $\deg f < \lceil v / w \rceil$, whereas line 362 states code cardinality $m^{\lceil v / w^2 \rceil}$ and $(w, 1 - 1/w)$-cover-freeness (applying Theorem 4.4 / Staddon–Stinson–Wei Construction 1, which requires $d = v - t + 1 > v(1 - 1/w^2)$, i.e., $t = \lceil v / w^2 \rceil$). Over $\mathbb{F}_5$ (`ZMod 5`) with $v = 4$, $w = 2$, and evaluation points $(0, 1, 2, 3)$, the un-squared bound $\deg f < \lceil 4 / 2 \rceil = 2$ yields $5^2 = 25 \ne 5^{\lceil 4 / 4 \rceil} = 5$ codewords and fails to be $(2, 1/2)$-cover-free (since $(0, 0, 0, 0)$ agrees with $\{(0, 1, 2, 3), (4, 0, 1, 2)\}$ on $2 \not< (1 - 1/2) \cdot 4$ coordinates).
   - Counterexample theorem: `Papers.arxiv_1508_02570.counterexample_reedSolomonFHS_ceil_div_w`.
   - Repaired theorems (at degree bound $\lceil v / w^2 \rceil$): `Papers.arxiv_1508_02570.isFHSCode_reedSolomonFHS_ceil_div_sq`, `Papers.arxiv_1508_02570.isCoverFreeCode_reedSolomonFHS_ceil_div_sq`, `Papers.arxiv_1508_02570.lt_worstSchemeThroughput_reedSolomonFHS_ceil_div_sq`, and `Papers.arxiv_1508_02570.exists_reedSolomonFHS_ceil_div_sq`.

3. **Coalition size hypothesis in the $(v, v^v, v; 1)$-MDS viewpoint (`archive.tex:488`, Section 5 `\label{Discuss}`, `arXiv:1508.02570v1`)**:
   Discussing the strongly resilient Latin square (`sR-LS`) scheme (where at most $v$ session sequences are active, so $1 \le w < v$), line 488 states that in the $(v, v^v, v; 1)$-MDS viewpoint a $(1/m, 1/m)$-adaptive jammer cannot identify an active sequence at a time slot if $w < v^v$. In the general $(v, v^v, v; 1)$-MDS code $\mathbb{Z}_v^v$ (`ambientZModFHS v`), Theorem 4.9 requires the unlucky-branch bound $w + 1 \le (v - 1)^v$ rather than $w < v^v$: for $v = 3$ and $w = 17 < 3^3 = 27$, taking the active set of size $w + 1 = 18 > (3 - 1)^3$ to be all sequences in $\mathbb{Z}_3^3$ with $X_0 \ne 0$ and probing channel $0$ at slot $0$ collapses $\mathcal{S}^*_1$ to exact equality with that active set in $t = 1 < 3$ slot. On the actual `sR-LS` session regime $w < v$, however, $w + 1 \le v \le (v - 1)^v$ holds automatically for every $v \ge 3$, and when all $v$ session sequences are active every channel is occupied at every slot so no slot is unlucky for any $v \ge 2$.
   - Counterexample theorem: `Papers.arxiv_1508_02570.counterexample_ambientZModFHS_unlucky_gt_pred_pow`.
   - Repaired theorems: `Papers.arxiv_1508_02570.ambientZModFHS_full_session_resilience`, `Papers.arxiv_1508_02570.ambientZModFHS_full_session_resilience_of_lt`, `Papers.arxiv_1508_02570.add_one_le_pred_pow_self`, and `Papers.arxiv_1508_02570.card_jammerSearchSpace_ambientZModFHS_srlsFHS`.
