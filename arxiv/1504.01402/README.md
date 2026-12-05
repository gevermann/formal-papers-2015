# Division by Four (`arXiv:1504.01402v1`)

Lean 4 formalization of **Peter G. Doyle and Cecil Qiu**, *"Division by four"* (`arXiv:1504.01402v1`, dated 6 April 2015).

## Formalization Notes

All theorems, propositions, algorithms, counterexamples, and worked tables in `four.tex` (`arXiv:1504.01402v1`) are formalized faithfully under standard Lean axioms. The following routine convention clarifications and minor source wording notes are recorded for precision:

- **Theorems 1 and 2 (`four.tex`, Section 2.1, lines 256–268)**: The paper states $n \times A \preceq n \times B \implies A \preceq B$ and $n \times A \asymp n \times B \implies A \asymp B$ "for any finite $n$", adopting the standard implicit convention $n \ge 1$ (since $0 \times A \asymp 0 \times B$ holds vacuously for all sets $A, B$). The Lean statements (`thleq`, `theq`, and their variants) explicitly include `(hn : 1 ≤ n)`.
- **Theorem 4 (`four.tex`, Section 2.1, lines 289–294)**: The omnibus division theorem $m \times A \asymp n \times B \implies \exists R,\, A \asymp (n/d) \times R \land B \asymp (m/d) \times R$ with $d = \gcd(m, n)$ is formalized (`omnibus_division`) with the standard positivity guard `(hd : 0 < Nat.gcd m n)` excluding $(m, n) = (0, 0)$.
- **Section 4 (`four.tex`, line 440)**: In the informal finite-$A$ summary of Short Division, the prose reads "bijection from ranks ($A$) to racks ($B$)" for a general injection $4 \times A \hookrightarrow 4 \times B$; in Section 7.1 (`four.tex`, line 1045) the authors write "injection from ranks to racks". The formalization proves the injection $A \hookrightarrow B$ (`shortDivideFinite`) together with the bijection between good ranks and good racks (`shortGood_equiv`).
- **Section 7.5 (`four.tex`, line 1210)**: The informal description of sequence trimming writes "all the spades after the last diamond" where the intended fourth suit is clubs (as in "hearts, then diamonds, then clubs" at `four.tex`, line 1222). The formalization (`trimmedSeq`, `shortDivideTrimmed`) works uniformly over all non-spade suits `Fin (m + 1)`.

## Source & Attribution

- **Title**: *Division by four*
- **Author(s)**: Peter G. Doyle, Cecil Qiu
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification ("The authors hereby waive all copyright and related or neighboring rights to this work, and dedicate it to the public domain. This applies worldwide.").
- **Source**: https://arxiv.org/abs/1504.01402 (`arXiv:1504.01402v1`); arXiv math.LO (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/, legal code: https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

Every formalizable mathematical definition, construction, proposition, theorem, algorithmic variant, and finite worked example in `four.tex` (`arXiv:1504.01402v1`) is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

Informal qualitative prose discussions of hypothetical transfinite hardware/message-passing crash conventions (Sections 7.2 and 7.7, where the paper explicitly notes *"This is as precise as we want to get here"*) and the historical/expository overview of Bernstein, Sierpiński, Lindenbaum, Tarski, Conway–Doyle, and Hinkis (Sections 8 and 9) contain no mathematical theorem statements beyond the algorithms and bounds formalized across Sections 1–7.6.

## Module Map

### Shared Library Prerequisite (`PaperLib`)

- `PaperLib/SetTheory/Cardinal/FiniteDivision.lean`: universe-polymorphic choice-free cardinal swallowing (`Set.Swallows`, Hilbert's Hotel characterization `Set.swallows_iff_prod_nat`, finite and `Fin`-indexed sums), Tarski–Lindenbaum subtraction and pre-swallowing laws (`Function.Embedding.sum_cancel_right_sub`, `Equiv.sum_cancel_right_sub`, `Function.Embedding.add_cancel_two_mul`, `Function.Embedding.add_mul_fin_le`, `Function.Embedding.add_mul_fin_cancel_le`, `Equiv.add_mul_fin_cancel`, `Set.Swallows.of_fin_mul_right`, `Equiv.add_mul_fin_remainder`), Conway–Doyle cancellation (`Function.Embedding.conway_doyle_cancel`), finite cardinal division (`Function.Embedding.fin_mul_cancel`, `Equiv.fin_mul_cancel`, `Cardinal.mul_nat_cancel_le`, `Cardinal.mul_nat_cancel`), and Euclidean cardinal division (`Equiv.euclidean_division_coprime`, `Equiv.euclidean_division`).

### Paper Formalization (`Papers/arxiv_1504_01402/`)

All declarations in `Papers/arxiv_1504_01402/` reside inside `namespace Papers.arxiv_1504_01402`:

1. `Papers/arxiv_1504_01402/Shipshaping.lean` (Sections 1 & 2.3):
   - Synchronous Long Division *Shipshaping* (`longSpotSwap`, `longShapeUp`, `longCardSwap`, `longShipOut`, `longSeq`) and the leftmost-bad-spade tie-breaking variant (`longShipOutLeftmost`, `longSeqLeftmost`).
   - Pointwise stabilization (`longSeq_eventually_const`), limit embeddings free of bad spades (`longLimit`, `longLimit_no_bad_spades`, `longLimitLeftmost`, `longLimitLeftmost_no_bad_spades`), suit-by-suit reduction (`longReduceStep`), and division by any $n \ge 1$ and by $4$ (`longDivide`, `longDivideFour`).
   - Full equivariance under arbitrary bijections of racks and ranks (`longShapeUp_conj`, `longShipOut_conj`, `longSeq_conj`, `longLimit_conj`, `longDivide_conj`).
2. `Papers/arxiv_1504_01402/ShipshapingTwoAndExamples.lean` (Sections 1, 2.4 & 3):
   - Division by two without Shape Up (`twoShipOut`, `TwoAcquiresSpade`, `twoLimit`, `twoLimit_rightmost_heart`, `twoDivide`) and repeated halving (`divideFourViaTwo`).
   - Asynchronous single-rack steps (`twoAsyncStep`), commutativity of enabled steps (`twoAsyncStep_comm`), confluence of all fair asynchronous schedules for $n = 2$ (`twoAsync_confluent`), and an explicit finite non-confluence counterexample for $n = 3$ (`threeAsync_not_confluent`).
   - Entry-for-entry verification of all seven worked $4 \times 10$ card tables (`workedStart_bijective`, `worked_tables_match`, `worked_stabilizes_at_4`, `worked_limit_eq`).
3. `Papers/arxiv_1504_01402/ShortDivision.lean` (Section 4):
   - Single-pass Short Division (`shortSpotSwap`, `shortShapeUp`, `shortCardSwap`, `shortShipOut`, `shortSeq`), good-rank/good-rack bijection (`shortGood_equiv`), direct finite-case division (`shortDivideFinite`), general division via disjoint bad-spade chains (`shortBadChain`, `shortDivide`, `shortDivideFour`), and the card-conserving stack-accumulating variant (`StackUnburied`, `stackSeq_spade_apply`, `stackSeq_unburied_apply`, `stackSeq_buried_eq_none`, `stackSeq_buried_mem_spade_stack`, `stackSeq_top_eq_shortSeq`, `stackSeq_good_eventually_const`, `stackSeq_bad_length`).
4. `Papers/arxiv_1504_01402/ShortDivisionAndSolitaire.lean` (Section 5):
   - *Pan Galactic Solitaire* (`SolitaireBoard`, `Solitaire52`, `IsFixedColumn`, `IsWonBoard`, `SolitaireMove`), suit-permutation invariance (`solitaireMove_suit_symm`), home-row and fixed-column locking (`solitaireMove_home_row_preserved`, `solitaire_fixed_column_preserved`), exact well-foundedness classification $n \le 2 \lor m \le 1$ (`solitaire_wellFounded_iff`) with explicit 6-cycles for $n \ge 3, m \ge 2$ (`solitaire_not_wellFounded_52`), and winning play witnesses (`solitaire_win_example_4x2`, `solitaire_win_example_52`).
5. `Papers/arxiv_1504_01402/CancellationAndDivision.lean` (Sections 2.1 & 6):
   - Theorems 1–4 (finite division for inequalities and equalities, coprime Euclidean division, and general $\gcd(m, n)$ omnibus division: `division_by_four_le`, `division_by_four_eq`, `thleq`, `theq`, `euclid`, `omnibus_division`).
   - Proposition 5 (forward and clawing-back Valentine-card proofs of Cantor–Bernstein: `valentineForwardMap_bijective`, `cantorBernstein_via_forward_valentine`, `valentineForwardApprox_bijective`, `clawBackMap_surjective_of_finiteToOne`, `cantorBernstein_via_clawBack`, and the non-finite-to-one counterexample `clawBackMap_not_surjective_counterexample`).
   - Propositions 6–15 (subtraction, swallowing, pre-swallowing, remainder, and Conway–Doyle cancellation in Section 6.1, including the explicit trimmed-chain proof `swallow_mul_right_via_trimmed_chains`) and recursive Euclidean division steps in Section 6.2 (`tarski_euclid_direct`, `euclidean_division_mul_step`).
6. `Papers/arxiv_1504_01402/TimingBounds.lean` (Sections 7.1, 7.3 & 7.4):
   - Exact finite per-round swap counts bounded by $(n + 1)|A|$ for Long and Short Division (`longSeq_totalSwaps_le`, `longSeq_stabilizes_finite`, `shortSeq_totalSwaps_le`, `shortSeq_stabilizes_finite`).
   - Sped-up Long Division reaching multiplier $1$ in at most $2 \lceil \log_2 n \rceil$ passes with at most $4 n |A|$ total swaps (`fastLongSuitSeq_reaches_one`, `fastLongSwapBound_le_four_mul`, `fastLongDivide_totalSwaps_le`).
   - Two-pass bijection division (`divideBijectionViaTwoPasses`), divisor reduction (`longReduceDivisor`, `longReduceHalf`), positive linear combination pasting (`pasteLinearCombination`), and the $\lceil \log_2 n \rceil$ pass lower bound (`longPassReachable_one_clog_le`).
7. `Papers/arxiv_1504_01402/SequenceTrimming.lean` (Section 7.5):
   - Trimmed indices (`IsTrimmedIndex`), minimal infinitely recurring suit (`limitingSuit`), strictly monotone trimmed-time enumeration (`trimmedTime`, `trimmedSeq`), suit monotonicity and eventual stabilization (`trimmedSeq_suit_monotone`, `trimmedSeq_suit_eventually_const`), and Short Division via trimmed chains (`shortBadRanks_swallows_of_trimming`, `shortDivideTrimmed`).
8. `Papers/arxiv_1504_01402/Chipshaping.lean` (Section 7.6):
   - Poker-chip variation of Shipshaping (`ChipBoard`, `initChipBoard`, `chipShapeUp`, `chipShipOut`, `chipTrimStep`, `chipTrimLoop`, `chipRound`), unconditional `Ship Out` injectivity (`chipShipOut_raw_injective`), the $r + 1$ `Trim` termination bound (`chipTrim_terminates_le`) with sharp 2-step finite witness (`chipTrim_two_step_round_example`), exact agreement of chip positions with Short Division (`chipRound_chipLoc_eq_shortSeq`, `chipRound_divide`), and the single-trim schedule (`singleTrimChipRound`, `singleTrim_strands_card_example`).
