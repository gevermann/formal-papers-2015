# Analysis of Clause set Schema Aided by Automated Theorem Proving: A Case Study

Lean 4 formalization of *Analysis of Clause set Schema Aided by Automated Theorem Proving: A Case Study [Extended Paper]* by David Cerna and Alexander Leitsch (`arXiv:1503.08551v1`).

All definitions, schematic sequent proofs, characteristic clause-set extractions, resolution derivations, refutation trees, occurrence-count recurrences, and closed-form identities in the compiled paper are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one verified repair to the printed well-ordering relation in Section 7 (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Analysis of Clause set Schema Aided by Automated Theorem Proving: A Case Study [Extended Paper]*
- **Author(s)**: David Cerna, Alexander Leitsch
- **Copyright**: Copyright © 2015 David Cerna, Alexander Leitsch (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1503.08551v1 (`arXiv:1503.08551v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_1503_08551` and are re-exported by `Papers/arxiv_1503_08551.lean`:

- **`Papers/arxiv_1503_08551/MathNiA.lean`** — Section 3 mathematical proof of the Non-Injectivity Assertion (infinitary pigeonhole principle) for total functions `f : ℕ → Fin n`: range-reduction predicate `rr`, `nia_induc_base`, `nia_induc_step`, `nia_final`, and concrete witness `nia_final_witness`.
- **`Papers/arxiv_1503_08551/Language.lean`** — First-order language `niaLang` built on `Mathlib.ModelTheory.Syntax` (`FirstOrder.Language`, `Term`, `Formula`) and `Mathlib.ModelTheory.Semantics` (`Structure`, `Realize`) with `TauCeti.ModelTheory.Term.Substitution`, iterated maximum term `iterMaxTerm` (`m(k, x̄, t)`), equational theory `TermEpsEq` (`ε_m`), `IsEpsMaxStructure`, `AtomicFormula`, sequent `Clause`, and the standard `ℕ`-model `natStructure`.
- **`Papers/arxiv_1503_08551/Resolution.lean`** — Characteristic clause set `clauseSetC` (`C(n)`), resolution proof-tree calculus `ResProof`, occurrence counter `occ`, soundness `ResProof.sound`, consistency witnesses (`clauseSetC_without_C5_consistent`, `clauseSetC_without_C4_consistent`), preliminary derivations (`lem_first`, `cor_first`, `cor_second`, `cor_third`), and the ordering analysis on `IndexPair n` (`A_n`), including both the literal printed relation `paperClauseOrdering` with its disproofs and the repaired strict well-ordering `clauseOrdering`.
- **`Papers/arxiv_1503_08551/LKS.lean`** — Section 2 schematic sequent calculus `LKSProof` with `FormulaEpsEq` (`ε_∨`), proof schemas `ProofSchema`, characteristic clause-term extraction (`charTerm`, `evalClauseTerm`), the Section 4 NiA proof schema `niaProofSchema` (Figures 1–4), and the Section 5 extraction theorems `niaCharClauseSet_zero_eq` and `niaCharClauseSet_eq_clauseSetC`.
- **`Papers/arxiv_1503_08551/Refutation.lean`** — Section 7 and Appendix Section 8 resolution refutation of `C(n)`: literal clauses `clauseC` (`lem_lbase`), intermediate base clauses `clauseCBase` (`derivation_lbase_aux`), main induction clauses `clauseCPrime` (`lem_lbase2`, `lem_l13`), full refutation tree `refutationOfC` (`thm_refofC`, `clauseSetC_unsat`), exact `(C5)` leaf-count theorem `occ_clauseC5_refutationOfC`, concrete checks `occ_clauseC5_refutationOfC_examples` (`2` for `C(0)`, `65` for `C(3)` with 4 symbols `{0, 1, 2, 3}`), and closed-form identities over `ℚ`, `ℝ`, and `ℕ`.

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1503_08551.*`) | Notes |
| :--- | :--- | :--- |
| Sec. 2: Def. `ε`-rule (`L71-222`) | `FormulaEpsEq`, `LKSProof.epsL`, `LKSProof.epsR` | Includes `ε_∨` and congruence rules |
| Sec. 2: Def. `LKS`-calculus (`L231-235`) | `LKSSequent`, `LKSProof`, `LKSProof.AllLinks` | Sequent rules, eigenvariable checks, proof links |
| Sec. 2: Def. `def.proofschema` (`L237-246`) | `ProofSchemaPair`, `ProofSchema` | Acyclic link discipline on `Fin numSyms` |
| Sec. 2: Def. `def:charterm` (`L254-275`) | `Config`, `ClauseTerm`, `charTerm`, `charTermRoot`, `evalClauseTerm` | Cut-configuration `⊕`/`⊗` extraction |
| Sec. 3: `rr_f(m)` (`L284`) | `rr`, `rr_self` | Range-reduction predicate |
| Sec. 3: Lem. `lem:Inducbase` (`L286-292`) | `nia_induc_base` | Base case for total `f : ℕ → Fin n` |
| Sec. 3: Lem. `lem:inDucstep` (`L294-300`) | `nia_induc_step` | Generalizes `2 < m ≤ n` to all `m : ℕ` |
| Sec. 3: Thm. `thm:finalpart` (`L302-308`) | `nia_final`, `nia_final_witness` | Non-injectivity of `f : ℕ → Fin n` |
| Sec. 4: Figs. 1–4 NiA schema (`L315-411`) | `niaRangeToInv`, `niaIsToEq`, `niaSplitStep`, `niaPsiBase`, `niaPsiStep`, `niaOmegaBase`, `niaOmegaStep`, `niaProofSchema` | Verified `ProofSchema NiaVar` instance |
| Sec. 5: `CL_{NiA}(n)` extraction (`L414-445`) | `evalNiaPsi`, `evalNiaCL`, `niaCharClauseSet`, `niaCharClauseSet_zero_eq`, `niaCharClauseSet_eq_clauseSetC` | Equals `clauseSetC n` for `n ≥ 1`; `{C1, C4_0, C5(0)}` at `n = 0` |
| Sec. 7: Def. `def:maxterm` (`L503-508`) | `iterMaxTerm`, `TermEpsEq`, `IsEpsMaxStructure` | Primitive-recursive iterated maximum term |
| Sec. 7: Def. `def:resstep` (`L510-521`) | `ResProof`, `ResProof.sound` | Resolution with unifier and side-condition checks |
| Sec. 7: Lem. `lem:first` (`L524-546`) | `derivation_lem_first`, `lem_first`, `occ_clauseC5_lem_first` | Derives `⊢ t ≤ m(k, x̄, t)` with `0` uses of `(C5)` |
| Sec. 7: Cor. `cor:first` (`L548-551`, `L665-675`) | `derivation_cor_first`, `cor_first`, `occ_clauseC5_cor_first` | Derives `⊢ s(x_{k+1}) ≤ m(k, x̄, max(s(x_{k+1}), t))` |
| Sec. 7: Cor. `cor:second` (`L553-556`, `L677-687`) | `derivation_cor_second`, `cor_second`, `occ_clauseC5_cor_second` | Derives negated pair with `max(s(x_{k+1}), t)` |
| Sec. 7: Cor. `cor:third` (`L558-561`, `L689-699`) | `derivation_cor_third`, `cor_third`, `occ_clauseC5_cor_third` | Derives negated pair with `s(x_{k+1})` |
| Sec. 7: Def. `c_b(k, j, z)` (`L564-570`) | `clauseC` | Literal clause family for `-1 ≤ k ≤ j ≤ n` |
| Sec. 7: Lem. `lem:lbase` (`L572-578`, `L700-735`) | `lem_lbase`, `clauseCBase`, `derivation_lbase_aux`, `occ_clauseC5_lbase_aux` | Proves both literal `clauseC` and Appendix `clauseCBase` |
| Sec. 7: Def. `c'_b(k, j)` (`L580-587`) | `clauseCPrime` | Induction clause family for `0 ≤ k ≤ j ≤ n` |
| Sec. 7: Lem. `lem:lbase2` (`L588-594`, `L737-771`) | `derivation_lbase2`, `lem_lbase2`, `occ_clauseC5_lbase2` | Derives `c'_b(k, n)` with `1` use of `(C5)` |
| Sec. 7: Def. `def:importantordering` & Lem. (`L595-608`) | `IndexPair`, `paperClauseOrdering`, `clauseOrdering`, `clauseOrdering_isStrictTotalOrder`, `clauseOrdering_wellFounded`, `clauseOrdering_exists_least` | Repaired strict well-ordering (see Formalization Notes) |
| Sec. 7: Lem. `lem:l13` (`L612-637`) | `derivation_l13`, `lem_l13`, `occ_clauseC5_l13` | Well-founded recursion over `(A_n, clauseOrdering n)` |
| Sec. 7: Thm. `thm:refofC` (`L639-647`) | `refutationOfC`, `thm_refofC`, `clauseSetC_unsat` | Explicit refutation of `C(n)` and unsatisfiability |
| App. 8.7: Def. `Occ(x, r)` (`L854-857`) | `occ` | Leaf-occurrence count in `ResProof` |
| App. 8.7: Growth-Rate Thm. (`L859-865`) | `refutationRecurrence`, `occ_clauseC5_refutationOfC`, `occ_clauseC5_refutationOfC_examples` | `occ (clauseC5 n) (refutationOfC n) = a(n + 1)` |
| App. 8.7: Closed-Form Cor. (`L867-884`) | `refutationRecurrence_eq_factorial_sum_rat`, `refutationRecurrence_eq_factorial_sum_real`, `refutationRecurrence_eq_factorial_sum_nat` | `a(n) = n! ∑_{i=0}^n (1 / i!) = ∑_{i=0}^n (n! / i!)` |

## Formalization Notes

### Ordering relation `⋖_n` on `A_n` (`def:importantordering` and Lemma, `main.tex:595-608`, `arXiv:1503.08551v1`)

In Section 7 (`main.tex:595-608` of `arXiv:1503.08551v1`), Definition `def:importantordering` defines a binary relation `⋖_n` on `A_n = { (i, j) ∈ ℕ² | i ≤ j ≤ n }` by

> `(i, j) ⋖_n (l, k)` iff `i, k, l ≤ n`, `j < n`, `l ≤ i`, `k ≤ j`, `i = l ↔ j ≠ k`, and `j = k ↔ i ≠ l`,

and the immediately following Lemma (`main.tex:602-608`) asserts that `⋖_n` is a transitive, irreflexive, antisymmetric complete well-ordering on `A_n` in which the elements `(i, n)` are lower bounds for chains. Under the literal printed conditions (formalized as `Papers.arxiv_1503_08551.paperClauseOrdering`, with standing non-vacuity witness `indexPair_nonempty`), four properties do not hold:

1. **Failure of transitivity** (`Papers.arxiv_1503_08551.paperClauseOrdering_not_transitive`): at `n = 2`, the pairs `(1, 1)`, `(0, 1)`, `(0, 0)` in `A_2` satisfy `(1, 1) ⋖_2 (0, 1)` and `(0, 1) ⋖_2 (0, 0)`, yet `¬ ((1, 1) ⋖_2 (0, 0))` because the two biconditionals forbid simultaneous strict inequality in both coordinates.
2. **Emptiness and failure of trichotomy at `n = 1`** (`Papers.arxiv_1503_08551.paperClauseOrdering_empty_one`, `Papers.arxiv_1503_08551.paperClauseOrdering_not_trichotomous`): the side condition `j < n` together with the two biconditionals leaves `paperClauseOrdering 1` empty on `A_1`, so `(0, 0)` and `(0, 1)` are incomparable.
3. **Exclusion of `(i, n)` from the strict lower side** (`Papers.arxiv_1503_08551.paperClauseOrdering_no_max_snd_lt`): because `j < n` is required on the left operand, no pair `(i, n) ∈ A_n` satisfies `(i, n) ⋖_n q` for any `q ∈ A_n`.

**Repair used in the formalization.** Replacing `paperClauseOrdering n` with the reverse lexicographic order `Papers.arxiv_1503_08551.clauseOrdering n`,

> `(i, j) < (l, k)` iff `l < i ∨ (l = i ∧ k < j)`,

yields a strict total order (`clauseOrdering_isStrictTotalOrder`) and well-ordering (`clauseOrdering_wellFounded`) on `A_n` in which every nonempty subset has a unique least element (`clauseOrdering_exists_least`), every chain with fixed first coordinate `i` has `(i, n)` as its least element, and both inductive calls `(k, j + 1)` and `(k + 1, k + 1)` in Lemma `lem:l13` strictly precede `(k, j)` (`clauseOrdering_step_right`, `clauseOrdering_step_diag`). All downstream results (`lem_l13`, `thm_refofC`, `occ_clauseC5_refutationOfC`, and the closed-form corollaries) are proved without modification on top of `clauseOrdering`.
