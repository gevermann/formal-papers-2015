# Beyond One Third Byzantine Failures (`arXiv:1511.08232v1`)

Lean 4 (`v4.36.0`) formalization of Cheng Wang, Carole Delporte-Gallet, Hugues Fauconnier,
Rachid Guerraoui, and Anne-Marie Kermarrec, *"Beyond One Third Byzantine Failures"*
(`arXiv:1511.08232v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and zero external axiom pillars.

## Scope

This package formalizes the `(n, m, d, b)` partial-Byzantine agreement model and every sound
theorem, resilience characterization, signed-message bound, time lower bound, early-decision
result, and eventually synchronous characterization in `main.tex`,
reusing `CslibFrontier.Computability.Distributed.PartialSynchrony.{Basic,Liveness}` for the
eventually synchronous consensus layer.

Three compiled literal claims built on the multi-round `View-Transform` / `Scenario-Transform`
construction (Lemma 2, Theorem 1, and Section 5's `BA++` instantiated with `LM₂`) do not hold
for `k ≥ 4` rounds and are formally disproved under all standing hypotheses (see
[Refuted Key Results](#refuted-key-results)); the strictly dependent general `(b + 2)`-round
solvability claim for `b ≥ 1` via `View-Transform` is omitted, while sound `3(b + 1)`-round and
`2(b + 1)`-round macro-round compilers establish the exact resilience upper bounds unconditionally.
Two minor statement discrepancies in Appendices C and D are documented with compiling counterexamples
and proved in their repaired forms (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Beyond One Third Byzantine Failures*
- **Author(s)**: Cheng Wang, Carole Delporte-Gallet, Hugues Fauconnier, Rachid Guerraoui, Anne-Marie Kermarrec
- **Copyright**: Copyright © 2015 Cheng Wang, Carole Delporte-Gallet, Hugues Fauconnier, Rachid Guerraoui, Anne-Marie Kermarrec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.08232v1 (`arXiv:1511.08232v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All standing hypotheses of the `(n, m, d, b)`-system model are non-vacuously inhabited on concrete
non-degenerate finite systems (witnessed by
`Papers.arxiv_1511_08232.standing_hypotheses_inhabited` on `Fin 6` with `Bool`). Under all
standing and local hypotheses, the following compiled literal claims of `arXiv:1511.08232v1` are
disproved under standard Lean axioms:

- **Lemma 2 (`main.tex:586-594`, `arXiv:1511.08232v1`)**:
  disproved for `k ≥ 4` by `Papers.arxiv_1511_08232.scenarioTransformLM3_not_scenario_four_rounds`
  on `(n, m, d, b) = (4, 1, 1, 0)` and by
  `Papers.arxiv_1511_08232.scenarioTransformLM3_not_scenario_pos_b` on `(n, m, d, b) = (6, 1, 1, 1)`
  (its `k = 3` base case holds and is proved in
  `Papers.arxiv_1511_08232.scenarioTransformLM3_three_rounds`).
- **Theorem 1 (`main.tex:386-391`, `arXiv:1511.08232v1`)**:
  The literal `(b + 3)`-round algorithm `BA++` (Algorithms 1–3)
  violates Agreement on `(n, m, d, b) = (12, 3, 3, 1)` (`n = 12 > 11`), disproved by
  `Papers.arxiv_1511_08232.baPlusPlusLM3_not_solvesBA`. (Resilience sufficiency for Theorem 2 is
  proved unconditionally in `3(b + 1)` rounds via `Papers.arxiv_1511_08232.solvesBA_macroAlgLM3`.)
- **Section 5 `BA++` with `LM₂` (`main.tex:890-902`, `arXiv:1511.08232v1`)**:
  Replacing `LM₃` by `LM₂` (Algorithm 5) inside `View-Transform` and `BA++` violates Agreement on
  `(n, m, d, b) = (18, 4, 4, 1)` (`n = 18 ≥ 18 = max {2m + 2d, b + 1} + 2b`), disproved by
  `Papers.arxiv_1511_08232.baPlusPlusLM2_not_solvesBA`. (Sound `2(b + 1)`-round compilation via
  nested `LM₂` macro-rounds is proved unconditionally by
  `Papers.arxiv_1511_08232.solvesBA_macroAlgLM2`, matching `2` rounds when `b = 0`.)

Downstream results not formalized (depend on refuted Lemma 2 / `View-Transform`): the general
`(b + 2)`-round solvability bound of Section 5 Lemma 6 (`main.tex:890-893`, `arXiv:1511.08232v1`)
for `b ≥ 1` via `View-Transform` (its `b = 0` case of `2`-round solvability holds unconditionally
by `Papers.arxiv_1511_08232.solvesBA_macroAlgLM2`, and `3(b + 1)`-round / `2(b + 1)`-round
upper bounds hold for all `b` via `solvesBA_macroAlgLM3` and `solvesBA_macroAlgLM2`).

## Formalization Notes

1. **Multi-round `View-Transform` and `Scenario-Transform` (`main.tex:451-494, 586-594, 890-902`, `arXiv:1511.08232v1`)**:
   In `View-Transform` (Algorithm 2), step `i` updates entries of length `i + 1` by applying `LM₃`
   to entries of length `i + 3`. Consequently, for `k ≥ 4`, the first iteration `i = k - 3 ≥ 1`
   modifies length-`(k - 2)` entries without modifying length-`k` entries; subsequent iterations
   (`i = 0`) then invoke `LM₃` directly on raw length-`3` leaves, where a `d`-faulty process can
   deliver inconsistent values to a `d`-subset of relays. In `ST(σ)` (Lemma 2), `ST_0` preserves
   a length-`2` path ending at a `d`-faulty relay with a corrupted value while rewriting its prefix,
   violating the `(n, 0, 0, b)` consistency rule (proved for `k = 4` by
   `Papers.arxiv_1511_08232.scenarioTransformLM3_not_scenario_four_rounds` and
   `Papers.arxiv_1511_08232.scenarioTransformLM3_not_scenario_pos_b`, while the `k = 3` base
   case holds via `Papers.arxiv_1511_08232.scenarioTransformLM3_three_rounds`). This breaks
   Agreement in literal `BA++` at `b = 1` for both `LM₃`
   (`Papers.arxiv_1511_08232.baPlusPlusLM3_not_solvesBA`) and `LM₂`
   (`Papers.arxiv_1511_08232.baPlusPlusLM2_not_solvesBA`). Grouping physical rounds into disjoint `3`-round (`LM₃`) or `2`-round (`LM₂`) macro-rounds
   (`macroAlgLM3`, `macroAlgLM2`) cleanly simulates `b + 1` rounds of Lamport's `OM(b)` in
   `3(b + 1)` or `2(b + 1)` physical rounds, yielding a full constructive proof of Theorem 2
   (`solvableBA_iff`).
2. **Appendix C Early Decision upper-bound parameter (`main.tex:1216-1224`, `arXiv:1511.08232v1`)**:
   The statement of Theorem 6 in Appendix C writes `min {2(f + 2), 2(d + 1)}` and
   `min {3(f + 2), 3(d + 1)}` with `d` instead of `b`, whereas its proof (`main.tex:1242`) uses `b`.
   On `(n, m, d, b) = (32, 1, 1, 10)` (`n = 32 > 30 = 3b`, `n ≥ 24 = fastRoundBound 1 1 10`),
   the literal `d` expressions cap decisions at `4` and `6` rounds, which is impossible by
   Theorem 4 (`b + 2 = 12` rounds required); this is witnessed by
   `Papers.arxiv_1511_08232.not_earlyBA_literal_d_bound`. Replacing `d` with `b` yields the
   intended bounds `min (2 * (f + 2)) (2 * (b + 1))` and `min (3 * (f + 2)) (3 * (b + 1))`,
   proved unconditionally by `solvesEarlyBA_lm2` and `solvesEarlyBA_lm3` over a self-contained
   proof of early-stopping `OM` (`solvesEarlyBA_earlyOM`).
3. **Appendix D `RB₂` threshold inequality (`main.tex:1276`, `arXiv:1511.08232v1`)**:
   Algorithm 7 (`main.tex:1276`) literally waits for *"more than `n - m - d - b`"*
   (`>`) identical values, whereas its proof (`main.tex:1291-1294`) establishes at least
   `n - m - d - b` (`≥`) matching values. When `B`, `D`, and `T(p₀)` are disjoint of sizes
   `b`, `m`, `d` on `(6, 1, 1, 1)`, only `3 = n - m - d - b` relays deliver the correct value, so
   the strict `>` rule hangs (`Papers.arxiv_1511_08232.rb2Literal_hangs_counterexample`). Using
   `≥ n - m - d - b` (`rb2`) yields both pre-GST safety (`rb2_safety`) and post-GST liveness
   (`rb2_liveness`).
4. **Boundary and model precision notes**:
   - *Two-process boundary (`n = 2`)*: In Theorem 2 (`solvableBA_iff`), the standing assumptions
     are `3 ≤ n` and `m = 0 ↔ d = 0`. When `n = 2` and `(m, d, b) = (0, 0, 1)`, `3b = 3 ≥ 2` yet
     a `1`-round algorithm solves single-transmitter BA (`solvableBA_two_procs_zero_partial`)
     because `p₀` is either Byzantine (vacuous validity and at most one non-Byzantine process) or
     non-Byzantine (the other process adopts `p₀`'s direct message).
   - *Eventually synchronous validity (`Appendix D`)*: With unknown `GST` and `b ≥ 1`, single-source
     validity cannot coexist with termination when `p₀ ∈ B` is silent
     (`Papers.arxiv_1511_08232.not_singleTransmitter_esyn_of_pos_b`). Accordingly, Appendix D's
     PBFT-based sufficiency (`main.tex:1349-1361`) is formalized as multi-source eventually
     synchronous consensus (`SolvesStaticPartialSync`, compiling `byzQuorumProtocol` through `rb3`)
     paired with static Reliable Broadcast (`SolvesStaticRB`), yielding the tight characterization
     `Papers.arxiv_1511_08232.appendixD_static_esyn_iff`.

## Module Overview & Claim Map

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1511_08232.*`) | Module | Status |
| :--- | :--- | :--- | :--- |
| §2 Model (`L226-375`) | `IsScenarioWith`, `IsStaticScenarioWith`, `SolvesBA`, `SolvableBA`, `standing_hypotheses_inhabited` | `Defs.lean` | Formalized |
| Algorithm 1 `LM₃` (`L428-449`) | `lm3Step`, `lm3` | `LocalMajority.lean` | Formalized |
| Algorithm 2 `View-Transform` (`L451-476`) | `vtStepLM3`, `viewTransformLM3`, `vtStepLM2`, `viewTransformLM2` | `LocalMajority.lean` | Formalized |
| Algorithm 3 `BA++` (`L478-494`) | `baPlusPlusLM3`, `baPlusPlusLM2` | `LocalMajority.lean` | Formalized |
| Theorem 1 (`L386-391`) | `baPlusPlusLM3_not_solvesBA` (disproof); `solvesBA_macroAlgLM3` (`3(b+1)` rounds) | `LocalMajority.lean`, `UpperBound.lean` | Refuted / Macro-round upper bound proved |
| Lemma 1 (`L496-501`) | `lemma_lm3_step_valid`, `lemma_lm3_valid` | `LocalMajority.lean` | Formalized |
| Lemma 2 (`L586-594`) | `scenarioTransformLM3_three_rounds` (`k=3`); `scenarioTransformLM3_not_scenario_four_rounds`, `scenarioTransformLM3_not_scenario_pos_b` (`k≥4`) | `LocalMajority.lean` | Refuted for `k ≥ 4` (`k = 3` proved) |
| Lemma 3 (`L676-679`) | `exists_static_indist_two_m_add_d_add_two_b`, `not_solvesBA_of_le_two_m_add_d_add_two_b` | `ResilienceBounds.lean` | Formalized |
| Lemma 4 (`L718-721`, App. A `L1057-1091`) | `exists_static_indist_two_d_add_m_add_two_b`, `not_solvesBA_of_le_two_d_add_m_add_two_b` | `ResilienceBounds.lean` | Formalized |
| Theorem 2 (`L729-732`) | `solvableBA_iff` (plus `santoro_widmayer_impossibility`, `solvableBA_two_procs_zero_partial`) | `ResilienceBounds.lean` | Formalized |
| Algorithms 4 & 6 `SBA++` (`L758-777, 1120-1139`) | `sbaCollected`, `sbaDecide`, `sbaPlusPlus` | `SignedMessages.lean` | Formalized |
| App. B Lemma 8 (`L1141-1144`) | `solvesSignedBA_sbaPlusPlus` | `SignedMessages.lean` | Formalized |
| Theorem 3 / App. B Theorem 5 (`L819-822, 1115-1118`) | `not_solvesSignedBA_of_le`, `solvableSignedBA_iff` | `SignedMessages.lean` | Formalized |
| Algorithm 5 `LM₂` (`L839-855`) | `lm2Step`, `lm2` | `LocalMajority.lean` | Formalized |
| Lemma 5 (`L857-862`) | `lemma_lm2_step_valid`, `lemma_lm2_valid` | `LocalMajority.lean` | Formalized |
| §5 Lemma 6 (`L890-902`) | `baPlusPlusLM2_not_solvesBA` (disproof of literal `BA++`-`LM₂`); `solvesBA_macroAlgLM2` (`2(b+1)` rounds) | `LocalMajority.lean`, `UpperBound.lean` | Literal refuted; general `b+2` omitted |
| Theorem 4 (`L908-911`) | `not_solvesBA_b_add_one_rounds` | `TimeOptimality.lean` | Formalized |
| Lemma 7 (`L974-977`) | `not_solvesBA_two_rounds_zero_byz` | `TimeOptimality.lean` | Formalized |
| App. C Theorem 6 (`L1216-1224`) | `not_earlyBA_literal_d_bound` (counterexample); `solvesEarlyBA_earlyOM`, `solvesEarlyBA_lm2`, `solvesEarlyBA_lm3` | `EarlyDecision.lean` | Repaired & formalized |
| Algorithm 7 `RB₂` & Lemma 9 (`L1268-1295`) | `rb2Literal_hangs_counterexample` (counterexample); `rb2`, `rb2_safety`, `rb2_liveness` | `EventuallySynchronous.lean` | Repaired & formalized |
| Algorithm 8 `RB₃` & Lemma 10 (`L1297-1341`) | `rb3`, `rb3_safety`, `rb3_liveness` | `EventuallySynchronous.lean` | Formalized |
| App. D Theorem 7 (`L1352-1361`) | `compileRB3`, `solvesStaticPartialSync_compileRB3`, `exists_solvesStaticPartialSync_of_resilienceBound_lt`, `solvableStaticRB_iff`, `appendixD_static_esyn_iff` | `EventuallySynchronous.lean` | Formalized |

### Upstream `CslibFrontier` Declarations Reused

`EventuallySynchronous.lean` directly imports and reuses the partial-synchrony consensus library
from `CslibFrontier.Computability.Distributed.PartialSynchrony.{Basic,Liveness}`:

- `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol` and `IsGST`
- `Cslib.Distributed.PartialSynchrony.byzQuorumProtocol`, `ByzViewState`, and `ByzViewMsg`
- `Cslib.Distributed.PartialSynchrony.solvesByzantinePartialSync_byzQuorumProtocol`
- `Cslib.Distributed.PartialSynchrony.not_solvesByzantinePartialSync`
- `Cslib.Distributed.rotatingCoordinator`
