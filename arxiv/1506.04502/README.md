# Steganography and Broadcasting (`arXiv:1506.04502`)

Lean 4 (`v4.36.0`) formalization of *Steganography and Broadcasting* by Fabrice P. Tachago,
Stephane G. R. Ekodeck, and René Ndoundam (`arXiv:1506.04502`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Steganography and Broadcasting*
- **Author(s)**: Fabrice P. Tachago, Stephane G. R. Ekodeck, René Ndoundam
- **Copyright**: Copyright © 2015 Fabrice P. Tachago, Stephane G. R. Ekodeck, René Ndoundam (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.04502 (`arXiv:1506.04502`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

The formalization covers all definitions, protocols, algorithms, lemmas, theorems, reliability
claims, and runtime complexity claims of Sections 3 and 4 of `main.tex`
(Section 1 is a state-of-the-art survey of prior systems `[key-3]`–`[key-6]` with no new proofs).
All declarations live in `namespace Papers.arxiv_1506_04502` and build directly on canonical
upstream definitions from Mathlib, CSLib, and `cslib-frontier`:

- `Cslib.Crypto.PRF` (`CslibFrontier.Crypto.Primitives.PRF.Finite`): finite PRF adversary
  `PRF.Adversary`, `PRF.realExperiment`, `PRF.idealExperiment`, `PRF.advantage`, and lazy random
  oracle equivalence `PRF.eval_idealExperiment_eq_runWith_memoize`.
- `Cslib.Crypto.Game` (`CslibFrontier.Crypto.Game`): Boolean security experiments and
  distinguishing advantage `Game.advantage`.
- `Cslib.ProbOracleComp` (`CslibFrontier.Languages.Probabilistic.*`): adaptive probabilistic
  oracle programs, stateful interpretation (`runState`, `runWith`), and pathwise query/step budgets
  (`OracleComp.IsCostBounded`, `ProbOracleComp.IsQueryBounded`).
- `Cslib.Algorithms.Lean.TimeM` & `Cslib.Algorithms.Lean.Sort.Merge`: time-complexity monad `TimeM`
  and monadic merge `List.mergeM` for the `O(1)` and `O(n)` runtime proofs.

## Modules & Source Correspondence

| Module | Contents & `main.tex` Locators |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_1506_04502/Defs.lean) | `Email`, `extractDocument`, `extractAddresses` (`main.tex:261, 303`); `Channel`, `ChannelSampler`, `uniformPairPMF`, `normalMailPMF`, `normalMailMultiPMF` (`main.tex:258–263, 279`); Protocol 1 (`proto1EmbedOneBit`, `proto1ExtractOneBit`, `proto1Embed`, `proto1Extract`, `main.tex:312–346, 405–438`); Protocol 2 (`proto2EmbedOneBit`, `proto2ExtractOneBit`, `proto2EmbedMultiBits`, `proto2ExtractMultiBits`, `main.tex:452–486, 497–529`); passive security games, `stegoOneBitInSec`, `stegoMultiBitInSec`, `prfInSec`, and PRF reductions `oneBitReduction`, `multiBitReduction` (`main.tex:275–299, 381–386`). |
| [Reliability.lean](Papers/arxiv_1506_04502/Reliability.lean) | Formatting convention `email_addrs_eq_iff` (`main.tex:255`); deterministic and probability-1 reliability for Protocol 1 (`proto1ExtractOneBit_embedOneBitWith`, `proto1_oneBit_reliable`, `proto1Extract_embedWith`, `proto1_multiBit_reliable`) and Protocol 2 (`proto2ExtractOneBit_embedOneBitWith`, `proto2_oneBit_reliable`, `proto2ExtractMultiBits_embedMultiBitsWith`, `proto2_multiBit_reliable`) (`main.tex:273, 355–357, 424–440, 452–529`); two-mailbox merge recovery (`mergeByDate_proto1_mailboxes`), broadcast single-mailbox recovery (`mailboxMails_proto2_eq_self`), transmission rate (`twoTagEmbedWith_length`), channel-sampling count (`twoTagEmbedOneBit_isQueryBounded`, `twoTagEmbed_isQueryBounded`), and `TimeM` runtime bounds (`twoTagEmbedOneBitTimed_ret_and_time`, `twoTagExtractOneBitTimed_ret_and_time`, `twoTagEmbedTimed_spec`, `mergeByDateTimed_spec`, `proto1ExtractTimed_spec`, `proto2ExtractMultiBitsTimed_spec`) (`main.tex:353, 442–445, 489, 532`). |
| [Security.lean](Papers/arxiv_1506_04502/Security.lean) | **Lemma 1** (`lemma1_proto1_doc_dist`, `lemma1_proto1_doc_prob`, `lemma1_proto2_doc_dist`, `lemma1_proto2_doc_prob`, `main.tex:364–369`); **Lemma 2** (`uniformPairPMF_eq_uniformOfFinset`, `twoTag_random_joint_dist`, `lemma2_proto1_addr_dist`, `lemma2_proto1_addr_prob`, `lemma2_proto2_addr_dist`, `lemma2_proto2_addr_prob`, `main.tex:371–376`); **Theorem 1** (`eval_realExperiment_oneBitReduction` Eq. (1), `eval_idealExperiment_oneBitReduction` Eq. (2), `advantage_oneBitReduction_eq`, `theorem1_proto1_insec_le`, `theorem1_proto2_insec_le`, `main.tex:379–400, 491–492`); multi-bit security reductions (`proto1_multiBit_insec_le`, `proto2_multiBit_insec_le`). |
| [Witnesses.lean](Papers/arxiv_1506_04502/Witnesses.lean) | Counterexamples establishing necessity of `q ≤ 2 ^ d` in Theorem 1 (`theorem1_proto1_counterexample_counter_wrap`, `theorem1_proto2_counterexample_counter_wrap`) and `addr1 ≠ addr2` for reliability (`proto1_reliability_fails_of_eq_addr`, `proto2_reliability_fails_of_eq_addr`), plus an unconditional non-degenerate joint non-vacuity witness (`nonvacuity_proto1_and_proto2`). |

## Formalization Notes

1. **Counter non-wraparound condition in Theorem 1 (`main.tex:374, 379, 491–492`, `arXiv:1506.04502`)**:
   In Section 4.1.1 (`main.tex:310`), the pseudorandom function takes a finite `d`-bit counter
   `N ∈ {0, 1}^d`, and the proof of Lemma 2 (`main.tex:374`) relies on each incremented counter
   yielding a fresh input `(N, d)` across adversary queries. For a `d`-bit counter incremented
   modulo `2^d`, freshness holds precisely when the query budget satisfies `q ≤ 2^d` (and, in the
   multi-bit setting, when the total hidden-bit budget satisfies `l ≤ 2^d`). Theorem 1
   (`main.tex:379`) omits this upper bound from its display statement. Under `q ≤ 2^d`, we prove the
   exact advantage equality (`Papers.arxiv_1506_04502.advantage_oneBitReduction_eq`) and insecurity
   inequalities (`Papers.arxiv_1506_04502.theorem1_proto1_insec_le`,
   `Papers.arxiv_1506_04502.theorem1_proto2_insec_le`, plus multi-bit generalizations
   `Papers.arxiv_1506_04502.proto1_multiBit_insec_le` and
   `Papers.arxiv_1506_04502.proto2_multiBit_insec_le`). Without `q ≤ 2^d`, the literal inequality
   fails: `Papers.arxiv_1506_04502.theorem1_proto1_counterexample_counter_wrap` and
   `Papers.arxiv_1506_04502.theorem1_proto2_counterexample_counter_wrap` construct a concrete
   3-query adversary on a uniform 2-document channel with `d = 1` (`q = 3 > 2^1 = 2`) and the ideal
   random-function family (whose PRF insecurity is `0` for all step budgets `t'`) achieving
   steganographic distinguishing advantage `1 / 4 > 0`.
2. **Parameter width notation (`main.tex:289, 310`, `arXiv:1506.04502`)**:
   Section 4.1.1 (`main.tex:310`) writes `F_K : {0, 1}^d × Σ → {0, 1}` together with
   `N ∈ {0, 1}^n` (and `main.tex:289` writes `K ∈ {0, 1}^n` vs. `main.tex:310` `K ∈ {0, 1}^k`).
   We align the counter type directly with the first argument of `F_K` (`BitVec d`) and parameterize
   over an arbitrary nonempty finite key type `[Fintype Key] [Nonempty Key]` (instantiating to
   `BitVec k`).
3. **Distinct recipient addresses (`main.tex:305`, `arXiv:1506.04502`)**:
   The assumption that Bob's two addresses `address1` and `address2` are distinct (`addr1 ≠ addr2`)
   is stated explicitly in the reliability and `1/2`-probability statements; its necessity is
   recorded in `Papers.arxiv_1506_04502.proto1_reliability_fails_of_eq_addr` and
   `Papers.arxiv_1506_04502.proto2_reliability_fails_of_eq_addr`.
4. **Step-count model (`IsStepBounded`) in security definitions (`main.tex:285–298`, `arXiv:1506.04502`)**:
   In `Defs.lean`, `Papers.arxiv_1506_04502.IsStepBounded` is defined as
   `OracleComp.IsQueryBounded`, which counts primitive random draws and external oracle calls along
   every execution path while assigning zero cost to deterministic local computation. Consequently,
   `Papers.arxiv_1506_04502.prfInSec`, `Papers.arxiv_1506_04502.stegoOneBitInSec`, and
   `Papers.arxiv_1506_04502.stegoMultiBitInSec` measure query-and-randomness-bounded insecurity,
   while `Papers.arxiv_1506_04502.advantage_oneBitReduction_eq` and
   `Papers.arxiv_1506_04502.advantage_multiBitReduction_eq` capture the exact black-box reduction
   for any adversary `G` without restricting deterministic local computation.
