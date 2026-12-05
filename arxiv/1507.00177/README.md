# An exponential lower bound for homogeneous depth-5 circuits over finite fields

Lean 4 (`v4.36.0`) formalization of Mrinal Kumar and Ramprasad Saptharishi, *"An exponential lower
bound for homogeneous depth-5 circuits over finite fields"* (`arXiv:1507.00177`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`.

## Source & Attribution

- **Title**: *An exponential lower bound for homogeneous depth-5 circuits over finite fields*
- **Author(s)**: Mrinal Kumar, Ramprasad Saptharishi
- **Copyright**: Copyright © 2015 Mrinal Kumar, Ramprasad Saptharishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.00177 (`arXiv:1507.00177`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_1507_00177` and build directly on upstream
arithmetic circuit and complexity-class carriers from `Mathlib`, `Cslib`
(`Cslib.Circuits.Arithmetic`, `Cslib.Circuits.DepthFive.Circuit`), and `CslibFrontier`
(`CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin`,
`CslibFrontier.Computability.Complexity.Algebraic.VP`):

- **Explicit `VNP` family (`NisanWigdersonVNP.lean`)**: `nwFamily K` is a homogeneous polynomial
  family in `VNP` over every commutative ring `K` (`nwFamily_mem_VNP`, `isHomogeneous_nwPolyFin`,
  `isPFamily_nwFamily`), parameterized independently of the ground field `K`.
- **Main lower bound in the Goldilocks regime (`MainTheorem.lean`, `thm:mainthm`)**:
  `depthFive_size_gt_of_goldilocks` proves that every depth-5 circuit over a finite field `K` of
  size `q` with formal degree `≤ 2d` computing `nwPoly K ι p.e` has size strictly greater than
  `2 ^ (√d / 100)` (for `d ≥ D₀(q)`).
- **Universal finite-field lower bound (`UniversalMainTheorem.lean`, `thm:mainthm-all fields`)**:
  `nwFamily_depthFive_size_gt` and `nwFamily_homogeneous_depthFive_size_gt` (directly stated for
  `Cslib.Circuits.DepthFive.Circuit`) prove that over every fixed finite field `K`, every
  homogeneous depth-5 circuit computing `(nwFamily K).poly d` has size `> 2 ^ (√d / 200)` for all
  sufficiently large `d`.
- **Non-homogeneous bounded-upper-fan-in lower bound (`UniversalMainTheorem.lean`,
  `thm:mainthm-nonhom`)**: `nwFamily_depthFive_nonhom_size_gt` proves the same `2 ^ (√d / 200)`
  size lower bound for non-homogeneous depth-5 circuits whose upper product fan-in is `≤ C * √d`.
- **Characteristic-independent depth-6 reduction (`HomDag.lean`, `DepthSixReduction.lean`,
  `lem:depth 6 reduction`)**: `depth_six_reduction_poly` proves via Strassen homogenization and
  two-tier VSBR/Tavenas degree splitting that every degree-`d` polynomial in `poly(d)` variables
  with a `poly(d)`-size arithmetic circuit (`ComputedWithin P s`) has a homogeneous depth-6 circuit
  of size `exp(O(d^(1/3) log d))` and all product fan-ins `O(d^(1/3))` over every commutative
  semiring.
- **Characteristic-zero depth-5 reduction (`DepthFiveReduction.lean`, `lem:depth 5 reduction`)**:
  `depth_five_reduction_poly` combines the depth-6 reduction with Fischer's identity, finite-
  difference extraction, factorization of `1 ± (sL)^b` in a cyclotomic `AdjoinRoot` extension, and
  Lagrange field descent back to the base field to produce a non-homogeneous depth-5 circuit of
  size `exp(O(d^(1/3) log d))` and upper product fan-in `O(d^(1/3))` over every field of
  characteristic zero.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1507_00177.lean` | Umbrella re-exporting all 13 submodules |
| `BinomialEstimates.lean` | Stronger inclusion--exclusion (`lem:str-inc-exc`, `cor:inc-exc-str`) and binomial ratio bounds (`lem:binom-approx`) |
| `Defs.lean` | Multilinear projection, `nwPoly`, shifted partial evaluation measure `Γ_{k,ℓ,S}`, multiplicity at a point, `DepthFiveCircuit`, `GoldilocksParams` |
| `Multilinearization.lean` | Hypercube multilinearization (`lem:multilinearization`), Hamming-ball shift (`obs:redn-to-hypercube`), evaluation-matrix rank bounds (`lem:rank of shifted matrix`, `lem:rank-Vt`, `lem:rank-of-products`) |
| `CircuitUpperBound.lean` | Low-rank degree reduction (`lem:low-rank-to-low-degree`), high-multiplicity zeros (`obs:high multiplicity zeros`, `cor:corollarywp`), circuit measure upper bounds (`clm:internal 1`, `clm:internal 2`, `lem:upper-bound-circuit`, `ref:remk-nonhomogeneous`) |
| `NisanWigdersonDerivatives.lean` | Leading-monomial sets `A(α,β)` and `S(α,β)`, `lem:As-to-Ss`, `lem:T_1-value`, `obs:T3-proxy`, and NW derivative support structure |
| `NisanWigdersonLowerBound.lean` | `lem:T_2-for-NW`, `lem:T3-bound`, tight KS14 projected shifted partials lower bound (`lem:KS-tight-bound`), and `NW` evaluation-measure lower bounds (`lem:rank bound for nw`, `lem:complexity bound for nw`) |
| `NisanWigdersonVNP.lean` | Field-independent `nwFamily K`, homogeneity, `p`-family verification, and `VNP` membership (`nwFamily_mem_VNP`) |
| `MainTheorem.lean` | Analytic inequalities, pruning/degree tradeoff, and `thm:mainthm` (`depthFive_size_gt_of_goldilocks`) |
| `UniversalMainTheorem.lean` | Goldilocks projection (`lem:goldilocks-projection`), `thm:mainthm-all fields`, `thm:mainthm-nonhom`, and joint non-vacuity witnesses |
| `HomDag.lean` | `DepthSixCircuit`, homogeneous fan-in-2 DAG `HomDag`, VSBR/Tavenas heavy-child frontier identities, and two-tier degree splitting |
| `DepthSixReduction.lean` | Strassen homogenization (`exists_homDag_of_computedWithin`) and `lem:depth 6 reduction` (`depth_six_reduction_poly`) |
| `DepthThreeReduction.lean` | `DepthThreeRep`, `DepthFiveCircuit.ofDepthSix`, Fischer's identity, finite-difference power extraction, cyclotomic factorization, and Lagrange field descent |
| `DepthFiveReduction.lean` | GKKS13b depth-4 to depth-3 reduction for `DepthSixCircuit` middle gates and `lem:depth 5 reduction` (`depth_five_reduction_poly`) |

## Formalization Notes

Three minor statement-level slips in the compiled text of `arXiv:1507.00177` were noticed during
formalization; in each case the paper's own proof and downstream applications use the intended
strengthened statement. For each item we include a public `0`-`sorry` counterexample theorem under
standard Lean axioms alongside the repaired theorem used in the main proof:

1. **Reversed inequality in Corollary 4.6 (`cor:corollarywp`, `main.tex:292-301`, `arXiv:1507.00177`)**:
   The statement writes $\exp(\tau/(8q)) < 2^{\sqrt{d}/50}$ (with no separate proof displayed),
   whereas applying the union bound over at most $2^{\sqrt{d}/100}$ high-rank terms using
   Observation 4.5 (`obs:high multiplicity zeros`, with $\delta = 1/2$) gives failure probability at
   most $2^{\sqrt{d}/100} \cdot \exp(-\tau/(8q))$, which is bounded by $2^{-\sqrt{d}/50}$ under the
   opposite inequality $2^{3\sqrt{d}/100} \le \exp(\tau/(8q))$. Under the literal hypothesis
   $\exp(\tau/(8q)) < 2^{\sqrt{d}/50}$, taking $d = 40000$, $\tau = 1$, and a single rank-$2$ term
   $x_0 \cdot x_1$ gives a circuit of size $1 \le 2^{\sqrt{d}/100}$ whose bad set has probability
   exceeding $2^{-\sqrt{d}/50}$.
   - Counterexample: `Papers.arxiv_1507_00177.cor_corollarywp_literal_counterexample`
     (`CircuitUpperBound.lean`)
   - Repaired statement used downstream: `Papers.arxiv_1507_00177.card_badPoints_le_of_exp_ge`
     (`CircuitUpperBound.lean`)

2. **Missing Hamming-weight hypothesis in Lemma 5.6 (`lem:rank of shifted matrix`, `main.tex:525-530`,
   `arXiv:1507.00177`)**:
   The lemma states $\mathrm{rank}(V_t(S - \mathbf{c})) = |S|$ for an arbitrary subset
   $S \subseteq \{0,1\}^n$. The proof (`main.tex:532`) and downstream invocation in Lemma 5.7
   (`lem:rank-Vt`) restrict $S$ to points in the shifted Hamming ball $S \subseteq \mathbf{c} +
   \mathcal{H}_{\le t}$, so that $S - \mathbf{c} \subseteq \mathcal{H}_{\le t}$ and every row
   indicator is represented by a multilinear monomial of degree $\le t$. Without
   $S \subseteq \mathbf{c} + \mathcal{H}_{\le t}$, taking $t = 0$, $\mathbf{c} = \mathbf{0}$, and
   $S = \{0,1\}^n$ with $n \ge 1$ gives $\mathrm{rank}(V_0(S - \mathbf{c})) \le 1 < 2^n = |S|$.
   - Counterexample: `Papers.arxiv_1507_00177.rank_shifted_matrix_literal_counterexample`
     (`Multilinearization.lean`)
   - Repaired statement used downstream: `Papers.arxiv_1507_00177.rank_evalMatrixShifted_eq_card`
     (`Multilinearization.lean`)

3. **Missing positivity requirement on $k$ in Lemma 5.3 (`lem:KS-tight-bound`, `main.tex:479-489` and
   `main.tex:804-813`, `arXiv:1507.00177`)**:
   The statement allows any $k = O(\sqrt{d})$ (including $k = 0$), whereas the parameter
   construction at `main.tex:823` uses $k = \Theta(\sqrt{d})$ so that $m^k = \exp(\Theta(\sqrt{d}
   \log d))$ can dominate $(1+\varepsilon)^{2(d-k)}$. When $k = 0$, the required constraint
   $m^k \ge (1+\varepsilon)^{2(d-k)}$ reduces to $1 \ge (1+\varepsilon)^{2d}$, which fails for
   every $\varepsilon > 0$ and $d \ge 1$.
   - Counterexample: `Papers.arxiv_1507_00177.lem_ks_tight_bound_k_zero_counterexample`
     (`NisanWigdersonLowerBound.lean`)
   - Repaired statements used downstream: `Papers.arxiv_1507_00177.exists_goldilocksParams_of_k`
     and `Papers.arxiv_1507_00177.projectedShiftedPartials_nw_ge`
     (`NisanWigdersonLowerBound.lean`)

## Source-to-Lean Reference Table

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1507_00177.*`) | Module |
| :--- | :--- | :--- |
| Theorem `thm:mainthm-all fields` (L95-97, L671-673) | `nwFamily_mem_VNP`, `nwFamily_depthFive_size_gt`, `nwFamily_homogeneous_depthFive_size_gt` | `NisanWigdersonVNP`, `UniversalMainTheorem` |
| Theorem `thm:mainthm-nonhom` (L104-106, L688-694) | `nwFamily_depthFive_nonhom_size_gt` | `UniversalMainTheorem` |
| Definition `def:NW final` (L165-175) | `nwPoly`, `isHomogeneous_nwPoly`, `isMultilinear_nwPoly`, `nwFamily` | `Defs`, `NisanWigdersonVNP` |
| Definition "The complexity measure" (L213-218) | `evalOnSet`, `shiftedPartialsSpace`, `evalShiftedPartialMeasure` | `Defs` |
| Definition "Terms of a circuit, and rank" (L228-238) | `AffineForm`, `AffineProdTerm`, `AffineProdTerm.rank`, `DepthFiveCircuit`, `DepthFiveCircuit.circuitRank` | `Defs` |
| Lemma `lem:low-rank-to-low-degree` (L244-247) | `exists_totalDegree_le_eval_eq_of_rank_le` | `CircuitUpperBound` |
| Definition "Multiplicity at a point" (L266-269) | `VanishesWithMult`, `pointMult` | `Defs` |
| Observation `obs:high multiplicity zeros` (L273-279) | `card_hasLowPointMult_le_of_rank_ge` | `CircuitUpperBound` |
| Corollary `cor:corollarywp` (L292-301) | `card_badPoints_le_of_exp_ge`, `cor_corollarywp_literal_counterexample` | `CircuitUpperBound` |
| Lemma `lem:multilinearization` (L318-320) | `exists_unique_multilinear_eval_eq_on_cube` | `Multilinearization` |
| Lemma `lem:upper-bound-circuit` (L335-340) | `evalShiftedPartialMeasure_circuit_le` | `CircuitUpperBound` |
| Claim `clm:internal 1` (L353-355) | `evalShiftedPartialMeasure_prune_eq` | `CircuitUpperBound` |
| Claim `clm:internal 2` (L356-359) | `evalShiftedPartialMeasure_prune_upperPoly_le` | `CircuitUpperBound` |
| Remark `ref:remk-nonhomogeneous` (L416-427) | `evalShiftedPartialMeasure_circuit_le_of_upperArityLe` | `CircuitUpperBound` |
| Lemma `lem:rank-of-products` (L463-465) | `rank_mul_ge` | `Multilinearization` |
| Lemma `lem:KS-tight-bound` (L479-489, L804-813) | `exists_goldilocksParams_of_k`, `projectedShiftedPartials_nw_ge`, `lem_ks_tight_bound_k_zero_counterexample` | `NisanWigdersonLowerBound` |
| Observation `obs:redn-to-hypercube` (L495-501) | `exists_translate_inter_hammingBall_le` | `Multilinearization` |
| Observation `obs:rank-unchanged-by-shifting` (L515-517) | `rank_evalMatrix_shift_eq` | `Multilinearization` |
| Lemma `lem:rank of shifted matrix` (L525-530) | `rank_evalMatrixShifted_eq_card`, `rank_shifted_matrix_literal_counterexample` | `Multilinearization` |
| Lemma `lem:rank-Vt` (L543-549) | `exists_subset_rank_evalMatrix_ge` | `Multilinearization` |
| Lemma `lem:rank bound for nw` (L553-560) | `rank_coeffMatrix_nw_ge`, `exists_subset_evalShiftedPartialMeasure_nw_ge` | `NisanWigdersonLowerBound` |
| Lemma `lem:complexity bound for nw` (L579-585) | `exists_subset_evalShiftedPartialMeasure_nw_ge` | `NisanWigdersonLowerBound` |
| Theorem `thm:mainthm` (L588-596) | `depthFive_size_gt_of_goldilocks`, `depthFive_highRank_or_upper_ge_of_goldilocks` | `MainTheorem` |
| Definition `defn:goldilocks-zone` (L639-645) | `GoldilocksParams`, `goldilocksParams_nonempty_witness` | `Defs`, `UniversalMainTheorem` |
| Lemma `lem:goldilocks-projection` (L648-654) | `exists_goldilocks_projection_nw` | `UniversalMainTheorem` |
| Lemma `lem:depth 6 reduction` (L749-755) | `exists_depthSixCircuit_of_computedWithin`, `depth_six_reduction_poly` | `HomDag`, `DepthSixReduction` |
| Lemma `lem:depth 5 reduction` (L764-770) | `depth_five_reduction_poly` | `DepthFiveReduction` |
| Lemma `lem:str-inc-exc` (L872-881) | `card_biUnion_ge_of_pairwise_le` | `BinomialEstimates` |
| Corollary `cor:inc-exc-str` (L882-888) | `card_biUnion_ge_min`, `sq_div_add_le_card_biUnion` | `BinomialEstimates` |
| Lemma `lem:As-to-Ss` (L907-912) | `card_biUnion_Sset_le_sum_card_Aset` | `NisanWigdersonDerivatives` |
| Lemma `lem:T_1-value` (L935-939) | `sum_card_Sset_eq` | `NisanWigdersonDerivatives` |
| Lemma `lem:binom-approx` (L944-950) | `binom_approx_explicit` | `BinomialEstimates` |
| Lemma `lem:T_2-for-NW` (L977-982) | `nw_T2_bound` | `NisanWigdersonLowerBound` |
| Observation `obs:T3-proxy` (L1039-1044) | `card_inter_Aset_le` | `NisanWigdersonDerivatives` |
| Lemma `lem:T3-bound` (L1055-1060) | `nw_T3_pair_bound` | `NisanWigdersonLowerBound` |
