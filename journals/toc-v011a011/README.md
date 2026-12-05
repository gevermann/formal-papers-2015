# New Lower Bounds for the Border Rank of Matrix Multiplication

Lean 4 (`v4.36.0`) formalization of Joseph M. Landsberg and Giorgio Ottaviani, *New Lower Bounds
for the Border Rank of Matrix Multiplication*, Theory of Computing 11(11), 285–298 (2015),
`doi:10.4086/toc.2015.v011a011`.

This package formalizes all definitions, theorems, propositions, lemmas, corollaries, examples,
and representation-theoretic identities from Sections 1–5 and Appendix A of the paper using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the main border rank
lower bound $\underline{\mathbf{R}}(M_{\langle m, n, l \rangle}) \ge \frac{nl(n + m - 1)}{m}$
for $1 \le n \le m$, Corollary 1.2 ($\underline{\mathbf{R}}(M_{\langle n, n, l \rangle}) \ge 2nl - l$
and $\underline{\mathbf{R}}(M_{\langle n, n, n \rangle}) \ge 2n^2 - n$), the $3 \times 3$ bound
$\underline{\mathbf{R}}(M_{\langle 3, 3, 3 \rangle}) \ge 15$, Theorem 2.1, Proposition 2.3 (both
polynomial minor equations and Stirling asymptotics), Lemma 3.1, Lemma 4.2, Example 4.1 (exact
kernel dimension $72 l$), Lickteig's subspace-variety inclusion and closed rank condition (eq. 5.1),
and Appendix A's Schur–Weyl, Cauchy, skew-Cauchy, and Pieri decompositions.

## Source & Attribution

- **Title**: *New Lower Bounds for the Border Rank of Matrix Multiplication*
- **Author(s)**: Joseph M. Landsberg and Giorgio Ottaviani
- **Copyright**: Copyright © Joseph M. Landsberg and Giorgio Ottaviani (retained under CC BY 3.0).
- **Source**: `toc-v011a011`; DOI: https://doi.org/10.4086/toc.2015.v011a011; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source Claim | Lean 4 Declaration | Module |
| :--- | :--- | :--- |
| Tensor rank & border rank, `Cslib.Tensor` bridge | `Papers.toc_v011a011.tensorRank`, `borderRank`, `hasBorderRankLe_iff_mem_closure`, `cslib_rank_iff`, `hasBorderRankLe_of_cslib_isDegen` | `Defs.lean` |
| Koszul flattening $T_A^{\wedge p}$ (eq. 2.1) | `Papers.toc_v011a011.koszulFlattening` | `Defs.lean` |
| Theorem 1.1 (eq. 1.1 & §3) | `Papers.toc_v011a011.theorem_1_1`, `theorem_1_1_mul`, `theorem_1_1_cslib_isDegen` | `MatrixMultiplication.lean` |
| Corollary 1.2 (eqs. 1.2–1.3) | `Papers.toc_v011a011.corollary_1_2_rect`, `corollary_1_2_square` | `MatrixMultiplication.lean` |
| $3 \times 3$ bound & beating Lickteig ($n \ge 3$) | `Papers.toc_v011a011.borderRank_mm_3_3_3`, `beats_lickteig_bound` | `MatrixMultiplication.lean` |
| Equation (1.4) | `Papers.toc_v011a011.equation_1_4` | `MatrixMultiplication.lean` |
| Theorem 2.1 & Strassen's $p = 1$ equations | `Papers.toc_v011a011.theorem_2_1`, `theorem_2_1_mul`, `strassen_borderRank_bound` | `KoszulFlattening.lean` |
| Proposition 2.3 (minors, degree, Stirling asymptotics) | `Papers.toc_v011a011.proposition_2_3_minors`, `proposition_2_3_asymptotics` | `KoszulFlattening.lean` |
| Section 2.2, eq. (2.2) | `Papers.toc_v011a011.equation_2_2_decomposition` | `RepTheory.lean` |
| Lemma 3.1 (projection monotonicity) | `Papers.toc_v011a011.lemma_3_1_rank`, `lemma_3_1_borderRank` | `KoszulFlattening.lean` |
| Factorization eq. (3.1) & injectivity of $\psi'_{n-1}$ (eq. 3.6) | `Papers.toc_v011a011.koszulFlattening_matrixMulTensor_factorization`, `psiProjMap_injective` | `MatrixMultiplication.lean` |
| Lemma 4.2 (kernel module lower bound) | `Papers.toc_v011a011.lemma_4_2_psi`, `lemma_4_2`, `lemma_4_2_finrank_ker` | `KernelRep.lean` |
| Example 4.1 (exact kernel dim $72 l$ for $m = n = 3, p = 4$) | `Papers.toc_v011a011.example_4_1_ext4_decomp`, `example_4_1_dom_decomp`, `example_4_1_finrank_ker_psi4_eq_72`, `example_4_1_finrank_ker_eq_72_mul_l` | `Example41Decomp.lean`, `Example41.lean` |
| Section 5: $\sigma_s(\mathrm{Seg}) \subseteq \mathrm{Sub}_s$ | `Papers.toc_v011a011.MemSubspaceVariety`, `hasBorderRankLe_memSubspaceVariety` | `LickteigReview.lean` |
| Section 5: Lickteig's closed condition (eq. 5.1) | `Papers.toc_v011a011.lickteig_eq_5_1` | `LickteigReview.lean` |
| Appendix A.1 (Schur–Weyl, $S_{(d)} V \cong S^d V$, $S_{(1^d)} V \cong \Lambda^d V$) | `Papers.toc_v011a011.appendix_A1_schur_weyl`, `appendix_A1_symPower_equiv`, `appendix_A1_extPower_equiv` | `RepTheory.lean` |
| Appendix A.2 (eqs. A.1–A.2, skew-Cauchy & Cauchy) | `Papers.toc_v011a011.appendix_A2_skew_cauchy`, `appendix_A2_sym_cauchy`, `appendix_A2_sym2_tprod`, `appendix_A2_ext2_tprod` | `RepTheory.lean` |
| Appendix A.3 (Pieri rules for $V$, $S^d V$, $\Lambda^d V$) | `Papers.toc_v011a011.appendix_A3_pieri_std`, `appendix_A3_pieri_sym`, `appendix_A3_pieri_ext` | `RepTheory.lean` |

## Module Structure

- [Papers/toc_v011a011.lean](Papers/toc_v011a011/): package entrypoint exporting all modules.
- [Defs.lean](Papers/toc_v011a011/Defs.lean): tensor rank, coordinate-free weak/topological border rank, naive and
  Koszul flattenings, and bridges to `Cslib.Tensor` and `Cslib.Tensor.mm`.
- [KoszulFlattening.lean](Papers/toc_v011a011/KoszulFlattening.lean): rank closedness, naive flattening bounds,
  Theorem 2.1, Proposition 2.3 (minor polynomials and Stirling asymptotics), and Lemma 3.1.
- [MatrixMultiplication.lean](Papers/toc_v011a011/MatrixMultiplication.lean): polynomial multiplication projection,
  injectivity of $(T')_{A'}^{\wedge (n-1)}$ and $\psi'_{n-1}$, Theorem 1.1, Corollary 1.2,
  eq. (1.4), and $\psi_p$ factorization.
- [RepTheory.lean](Papers/toc_v011a011/RepTheory.lean): dual Cauchy identity for Schur polynomials, two-factor
  unitarian trick for $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$, Appendix A,
  and Section 2.2 eq. (2.2).
- [KernelRep.lean](Papers/toc_v011a011/KernelRep.lean): $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-
  equivariance of $\psi_p$, target weight bound, and Lemma 4.2.
- [Example41Decomp.lean](Papers/toc_v011a011/Example41Decomp.lean): Example 4.1 Weyl module shapes, dimensions, and
  irreducible decomposition of $\Lambda^4(M \otimes U)$ and $\Lambda^4(M \otimes U) \otimes U$.
- [Example41.lean](Papers/toc_v011a011/Example41.lean): Example 4.1 exact kernel dimension $72 l$ and Lemma 4.2
  non-vacuity witness.
- [LickteigReview.lean](Papers/toc_v011a011/LickteigReview.lean): Section 5 ($\mathrm{Sub}_s$ inclusion and eq. 5.1)
  plus intended-domain joint non-vacuity witnesses.

## Formalization Notes

- **OCR transcription note for Theorem 1.1 / eq. (1.1)**: In the OCR text extract of the source
  article, display equation (1.1) omits the factor $\mathbf{l}$ from the numerator (printing
  $\frac{\mathbf{n}(\mathbf{n}+\mathbf{m}-1)}{\mathbf{m}}$) and prints $\mathbf{1} \ge 1$ in
  place of $\mathbf{l} \ge 1$. Both Corollary 1.2 (eq. 1.2, $2\mathbf{n}\mathbf{l} - \mathbf{l}$)
  and the conclusion of the proof of Theorem 1.1 at the end of Section 3 confirm the published
  formula $\underline{\mathbf{R}}(M_{\langle \mathbf{m}, \mathbf{n}, \mathbf{l} \rangle}) \ge
  \frac{\mathbf{n}\mathbf{l}(\mathbf{n} + \mathbf{m} - 1)}{\mathbf{m}}$, which is formalized in
  `Papers.toc_v011a011.theorem_1_1` and `Papers.toc_v011a011.theorem_1_1_mul`.
- **Lemma 4.2 equivariance scope**: In `KernelRep.lean`, `Papers.toc_v011a011.lemma_4_2_psi`
  proves the $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-equivariant injective
  intertwining map into $\ker(\psi_p)$, while `Papers.toc_v011a011.lemma_4_2` states the existence
  of a $\mathbb{C}$-linear injection into $\ker((M_{\langle m, n, l \rangle})_A^{\wedge p})$ (and
  `Papers.toc_v011a011.lemma_4_2_finrank_ker` gives the corresponding kernel dimension lower bound)
  rather than packaging the full $\mathrm{GL}(M) \times \mathrm{GL}(U) \times \mathrm{GL}(L)$-
  equivariance of the tensor-product transport.
