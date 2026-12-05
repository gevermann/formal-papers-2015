# Formalization of `arXiv:1507.08337v1`

## Formalization Notes

### 1. Missing Factor `C` in the Conclusion of Theorem 1.4

- **Location:** `main.tex` (`arXiv:1507.08337v1`), Section 1, `Theorem 1.4` (lines 392–401) and Section 3, `Proof of the Theorem 1.4` (lines 1159–1181).
- **Discrepancy:** Theorem 1.4 states that if `f` is a nonconstant finite-order entire function with `Δ_c^n f ≢ 0`, `a ∈ S(f)` satisfies `Δ_c^m a ≡ 0` (`1 ≤ m ≤ n`), and `f - a`, `Δ_c^n f`, and `Δ_c^{n+1} f` share `0` CM, then
  $$\Delta_c f(z) \equiv C f(z) + \Delta_c a(z) - a(z)$$
  for some nonzero constant $C$. In the proof, setting $g(z) = f(z) - a(z)$ and applying Theorem 1.3 gives $\Delta_c g(z) \equiv C g(z)$, i.e.,
  $$\Delta_c f(z) - \Delta_c a(z) \equiv C (f(z) - a(z)) = C f(z) - C a(z),$$
  so the final term is $- C a(z)$ rather than $- a(z)$. (Lines 1165–1175 of the proof also contain copy-edit remnants `- b(z)` and `\Delta_c^n f(z)` from the proof of Theorem 1.2, whereas the intended identities are $\Delta_c^n g = \Delta_c^n f$ and $\Delta_c^{n+1} g = \Delta_c^{n+1} f$.)
- **Counterexample (`theorem_1_4_printed_counterexample` in `MainTheorems.lean`):** Take $f(z) = 2 e^{z \ln 3} + 1$, $a(z) = 1$, $c = 1$, and $m = n = 1$. Then $f$ is nonconstant entire of finite order $1$, $\Delta_1 f(z) = 4 e^{z \ln 3} \not\equiv 0$, $\Delta_1^2 f(z) = 8 e^{z \ln 3}$, $a \in S(f)$ satisfies $\Delta_1 a \equiv 0$, and $f - a = 2 e^{z \ln 3}$, $\Delta_1 f$, $\Delta_1^2 f$ are zero-free and hence share $0$ CM. However, $\Delta_1 f(z) = 2 f(z) - 2$, and evaluating $\Delta_1 f(z) = C f(z) + \Delta_1 a(z) - a(z) = C f(z) - 1$ at $z = 0$ ($f(0) = 3, \Delta_1 f(0) = 4$) and $z = 1$ ($f(1) = 7, \Delta_1 f(1) = 12$) gives $3 C = 5$ and $7 C = 13$, which has no solution $C \in \mathbb{C}$.
- **Amended statement (`theorem_1_4_repaired` in `MainTheorems.lean`):** Under the same hypotheses, there exists a nonzero constant $C \in \mathbb{C}$ such that
  $$\Delta_c f(z) \equiv C f(z) + \Delta_c a(z) - C a(z).$$

## Source & Attribution

- **Title**: *On The Problem Of Entire Functions That Share a Small Function With Their Difference Operators*
- **Author(s)**: Abdallah El Farissi, Zinelâabidine Latreuch, Benharrat Belaïdi, Asim Asiri
- **Copyright**: Copyright © 2015 Abdallah El Farissi, Zinelâabidine Latreuch, Benharrat Belaïdi, Asim Asiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.08337v1 (`arXiv:1507.08337v1`); arXiv math.CV (July 2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint, with the missing factor `C` in `Theorem 1.4` documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Axiom Footprint

This formalization covers all compiled mathematical statements of `arXiv:1507.08337v1`:

- Question 1 (`[17]`) negative example (`[18]`) and concrete witness (`n = 1, m = 3, b = -1`)
- All background uniqueness theorems stated in Section 1 (`Theorems A, B, C, D, E, F, G`)
- All Section 2 lemmas (`Lemmas 2.1–2.4`)
- All Section 1 main theorems and corollaries (`Theorems 1.1–1.3`, `Corollaries 1.1–1.2`, and the repaired `Theorem 1.4` together with an explicit counterexample to the printed conclusion of `Theorem 1.4` in `arXiv:1507.08337v1`)
- All Section 1 remarks and examples (`Remarks 1.2–1.4`, `Examples 1.1–1.4`) plus a non-degenerate witness for `Corollary 1.2`

**Formalization notes:**

- In `Theorem 1.2` (`main.tex:291-295`) and `Theorem 1.4` (`main.tex:394-396`), the compiled statements write `a(z) ∈ S(f)` without explicitly repeating `"entire"` on `a(z)`, whereas the paper's proofs (`main.tex:1057-1081, 1159-1181`) set `g = f + b - a` and `g = f - a` and apply `Theorem 1.1` and `Theorem 1.3` for entire functions (matching Remark 1.4 and Corollary 1.1). Both `theorem_1_2` and `theorem_1_4_repaired` make this tacit entireness assumption explicit via `(ha_diff : Differentiable ℂ a)`.
- In the Question 1 `[18]` negative example (`main.tex:135-140`), the tacit condition `b ≠ 0` (needed so that `a = b ^ n ≠ 0`) is made explicit.
- Every declaration lives inside `namespace Papers.arxiv_1507_08337` and is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or external megatheorems.

## Module Overview

- [`DifferencePrelims.lean`](Papers/arxiv_1507_08337/DifferencePrelims.lean): forward-difference calculus for entire and periodic functions, polynomial shift-difference degree formulas, and constant-term grouping for vanishing exponential-polynomial sums.
- [`AnalyticPrelims.lean`](Papers/arxiv_1507_08337/AnalyticPrelims.lean): small-function finiteness and transcendence, iterated logarithmic-difference proximity bounds, linear independence over small functions, and periodic zero-multiplicity obstructions.
- [`TheoremA.lean`](Papers/arxiv_1507_08337/TheoremA.lean): `theorem_A` (Li–Yang 2001 uniqueness theorem for entire functions sharing a nonzero constant CM with `iteratedDeriv n f` and `iteratedDeriv (n + 1) f`).
- [`BackgroundConsecutive.lean`](Papers/arxiv_1507_08337/BackgroundConsecutive.lean): `theorem_F`, `theorem_E`, and `theorem_B` (consecutive difference uniqueness results).
- [`BackgroundGap.lean`](Papers/arxiv_1507_08337/BackgroundGap.lean): `theorem_D` and `theorem_C` (gap uniqueness results for `f`, `Δ_[c] f`, and `(Δ_[c])^[n] f`).
- [`Section2Lemmas.lean`](Papers/arxiv_1507_08337/Section2Lemmas.lean): `lemma_2_1` (Chiang–Feng shift proximity estimate), `lemma_2_2` (exponent of convergence for inhomogeneous linear difference equations), `lemma_2_3` (Borel's lemma), `lemma_2_4`, and `theorem_G`.
- [`Theorem1_1.lean`](Papers/arxiv_1507_08337/Theorem1_1.lean): `theorem_1_1` (`Δ_[c] f = f` for finite-order entire functions sharing a nonzero `c`-periodic small function `a` CM with `(Δ_[c])^[n] f` and `(Δ_[c])^[n + 1] f`).
- [`MainTheorems.lean`](Papers/arxiv_1507_08337/MainTheorems.lean): `theorem_1_2`, `corollary_1_1`, `theorem_1_3`, `corollary_1_2`, `theorem_1_4_repaired`, and `theorem_1_4_printed_counterexample`.
- [`Examples.lean`](Papers/arxiv_1507_08337/Examples.lean): `question_1_counterexample`, `question_1_counterexample_witness`, `remark_1_2_necessity`, `remark_1_2_not_periodic`, `example_1_1`, `remark_1_3_necessity`, `remark_1_4_strict_generalization`, `example_1_2`, `example_1_3`, `example_1_4`, and `corollary_1_2_witness`.

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1507_08337`) | Module |
| --- | --- | --- |
| Question 1 (`[17]`) negative example (`[18]`) | `question_1_counterexample`, `question_1_counterexample_witness` | `Examples.lean` |
| Theorem A (`[14]`) | `theorem_A` | `TheoremA.lean` |
| Theorem B (`[2]`) | `theorem_B` | `BackgroundConsecutive.lean` |
| Theorem C (`[3]`) | `theorem_C` | `BackgroundGap.lean` |
| Theorem D (`[3]`) | `theorem_D` | `BackgroundGap.lean` |
| Theorem E (`[13]`) | `theorem_E` | `BackgroundConsecutive.lean` |
| Theorem F (`[13]`) | `theorem_F` | `BackgroundConsecutive.lean` |
| Theorem G / Remark 1.1 (`[6]`) | `theorem_G`, `lemma_2_4` | `Section2Lemmas.lean` |
| Theorem 1.1 | `theorem_1_1` | `Theorem1_1.lean` |
| Remark 1.2 | `remark_1_2_necessity`, `remark_1_2_not_periodic` | `Examples.lean` |
| Example 1.1 | `example_1_1` | `Examples.lean` |
| Theorem 1.2 | `theorem_1_2` | `MainTheorems.lean` |
| Remark 1.3 | `remark_1_3_necessity` | `Examples.lean` |
| Remark 1.4 | `remark_1_4_strict_generalization` | `Examples.lean` |
| Corollary 1.1 | `corollary_1_1` | `MainTheorems.lean` |
| Example 1.2 | `example_1_2` | `Examples.lean` |
| Example 1.3 | `example_1_3` | `Examples.lean` |
| Theorem 1.3 | `theorem_1_3` | `MainTheorems.lean` |
| Example 1.4 | `example_1_4` | `Examples.lean` |
| Corollary 1.2 | `corollary_1_2`, `corollary_1_2_witness` | `MainTheorems.lean`, `Examples.lean` |
| Theorem 1.4 (repaired + counterexample) | `theorem_1_4_repaired`, `theorem_1_4_printed_counterexample` | `MainTheorems.lean` |
| Lemma 2.1 (`[5]`) | `lemma_2_1` | `Section2Lemmas.lean` |
| Lemma 2.2 (`[4, 12]`) | `lemma_2_2` | `Section2Lemmas.lean` |
| Lemma 2.3 (`[17]`) | `lemma_2_3` | `Section2Lemmas.lean` |
| Lemma 2.4 (`[6]`) | `lemma_2_4` | `Section2Lemmas.lean` |
