module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrice P. Tachago, Stephane G. R. Ekodeck,
   Rene Ndoundam, "Steganography and Broadcasting", arXiv:1506.04502,
   https://arxiv.org/abs/1506.04502. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_04502.Reliability
public import Papers.arxiv_1506_04502.Security
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Sharpness Counterexamples and Intended-Domain Non-Vacuity (`arXiv:1506.04502`)

This module provides:
1. **Counterexample to Theorem 1 without the counter non-wraparound hypothesis `q ≤ 2 ^ d`**
   (`theorem1_proto1_counterexample_counter_wrap`, `theorem1_proto2_counterexample_counter_wrap`):
   on a non-degenerate uniform 2-document channel (`Doc = Bool`) with distinct addresses
   (`false ≠ true`), 1-bit counter (`d = 1`, `2 ^ d = 2`), and the ideal perfectly-secure function
   family (`prfInSec = 0` for all `(t, q)`), an explicit 3-query adversary achieves advantage
   `1 / 4 > 0`, refuting `InSec^{SS}(3, 3, 3) ≤ InSec^{prf}(t', 3)` for every `t'`.
2. **Sharpness of distinct recipient addresses (`addr1 ≠ addr2`)**
   (`proto1_reliability_fails_of_eq_addr`, `proto2_reliability_fails_of_eq_addr`).
3. **Unconditional non-degenerate joint non-vacuity** (`nonvacuity_proto1_and_proto2`):
   explicitly inhabits all standing and theorem hypotheses simultaneously on `d = 4`,
   `Key = BitVec 4`, `Doc = Fin 4`, `Addr = Fin 3`, a history-dependent channel, a nontrivial keyed
   function, and a 4-bit secret message.
-/

public section

namespace Papers.arxiv_1506_04502

open Cslib Cslib.Crypto Cslib.Probability Cslib.Algorithms.Lean.TimeM
open scoped NNReal ENNReal

/-! ### Counterexample to Theorem 1 when `q > 2 ^ d` (counter wrap-around) -/

/-- The ideal uniformly random function family on `BitVec d × Doc → Bool`, where the key is the
entire function table (`F K x = K x`). -/
def idealFunctionFamily (d : ℕ) (Doc : Type) :
    (BitVec d × Doc → Bool) → BitVec d × Doc → Bool :=
  fun K x => K x

/-- Every adversary has PRF advantage `0` against `idealFunctionFamily`, so its PRF insecurity is
identically `0` for all step budgets `t` and query budgets `q`. -/
theorem prfInSec_idealFunctionFamily_eq_zero (d : ℕ) (Doc : Type) [Fintype Doc] [DecidableEq Doc]
    (t q : ℕ) :
    prfInSec (idealFunctionFamily d Doc) t q = 0 := by
  refine le_antisymm ?_ zero_le
  refine prfInSec_le (idealFunctionFamily d Doc) fun A _ _ => ?_
  have hself : PRF.advantage (idealFunctionFamily d Doc) A = 0 := Game.advantage_self _
  exact hself.le

/-- Non-degenerate uniform 2-document channel sampler (`Doc = Bool`). -/
noncomputable def uniformBoolChannel : ChannelSampler Bool :=
  fun _ => ProbComp.uniform Bool

/-- `uniformBoolChannel` uses 1 primitive sampling step per draw. -/
theorem isStepBounded_uniformBoolChannel : uniformBoolChannel.IsStepBounded 1 := by
  refine ChannelSampler.isStepBounded_of fun _ => ?_
  change OracleComp.IsCostBounded (fun _ => 1)
    (PFunctor.FreeM.map _ (ProbComp.unifFin _)) 1
  rw [PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query _

/-- Explicit 3-query adversary exploiting 1-bit counter wrap-around (`0#1 → 1#1 → 0#1`):
it queries `m = false` three times and outputs `true` iff the 1st and 3rd emails have the same
document and the same destination address array. -/
def wrapDistinguisher :
    ProbOracleComp (fun _ : StegoOneBitQuery Bool => Email Bool Bool) Bool := do
  let e0 ← ProbOracleComp.query (false, [], 0)
  let _ ← ProbOracleComp.query (false, [e0.doc], 1)
  let e2 ← ProbOracleComp.query (false, [e0.doc], 2)
  pure (decide (e0.doc = e2.doc ∧ e0.addrs = e2.addrs))

/-- `wrapDistinguisher` makes at most 3 external queries. -/
theorem isQueryBounded_wrapDistinguisher : wrapDistinguisher.IsQueryBounded 3 := by
  have h3 : (3 : ℕ) = 1 + (1 + (1 + 0)) := rfl
  rw [h3]
  refine (ProbOracleComp.IsQueryBounded.query (false, [], 0)).bind fun e0 => ?_
  refine (ProbOracleComp.IsQueryBounded.query (false, [e0.doc], 1)).bind fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query (false, [e0.doc], 2)).bind fun e2 => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- `wrapDistinguisher` executes in at most 3 steps. -/
theorem isStepBounded_wrapDistinguisher : IsStepBounded wrapDistinguisher 3 := by
  have h3 : (3 : ℕ) = 1 + (1 + (1 + 0)) := rfl
  rw [h3]
  refine (OracleComp.IsCostBounded.query (Sum.inr (false, [], 0))).bind fun e0 => ?_
  refine (OracleComp.IsCostBounded.query (Sum.inr (false, [e0.doc], 1))).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (Sum.inr (false, [e0.doc], 2))).bind fun e2 => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- For any fixed function `f : BitVec 1 × Bool → Bool`, running `wrapDistinguisher` against the
real oracle `ST(f)` from counter `0#1` outputs `true` with probability `1 / 2` (because counter
`0#1 + 1 + 1 = 0#1`, so equal documents force equal addresses). -/
private theorem eval_wrapDistinguisher_real_fixed (f : BitVec 1 × Bool → Bool)
    (tag0 tag1 : List Bool) :
    ((ProbOracleComp.runWith
        (fun qry state => ProbComp.eval (stegoOneBitRealOracle uniformBoolChannel f tag0 tag1
          qry state))
        wrapDistinguisher 0#1).map Prod.fst) true = (2 : ℝ≥0∞)⁻¹ := by
  have hwrap : ((0#1 : BitVec 1) + 1) + 1 = 0#1 := by decide
  rw [wrapDistinguisher]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    eval_stegoOneBitRealOracle, uniformBoolChannel, ProbComp.eval_uniform,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hwrap, twoTagEmbedOneBitWith_eq_mk,
    PMF.bind_const]
  simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, tsum_bool]
  simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_self, decide_true,
    decide_false, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
  have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [← mul_add, h2, mul_one]

/-- Against `ST` with `idealFunctionFamily 1 Bool`, `wrapDistinguisher` outputs `true` with
probability `1 / 2`. -/
theorem eval_wrapDistinguisher_real (tag0 tag1 : List Bool) :
    (ProbComp.eval (stegoOneBitRealExperiment uniformBoolChannel (idealFunctionFamily 1 Bool)
      tag0 tag1 0#1 wrapDistinguisher)) true = (2 : ℝ≥0∞)⁻¹ := by
  rw [eval_stegoOneBitRealExperiment, PMF.bind_apply]
  have hconst : ∀ K : BitVec 1 × Bool → Bool,
      ((ProbOracleComp.runWith
          (fun qry state => ProbComp.eval (stegoOneBitRealOracle uniformBoolChannel
            (idealFunctionFamily 1 Bool K) tag0 tag1 qry state))
          wrapDistinguisher 0#1).map Prod.fst) true = (2 : ℝ≥0∞)⁻¹ := fun K =>
    eval_wrapDistinguisher_real_fixed (idealFunctionFamily 1 Bool K) tag0 tag1
  simp_rw [hconst]
  rw [ENNReal.tsum_mul_right, (PMF.uniformOfFintype (BitVec 1 × Bool → Bool)).tsum_coe, one_mul]

/-- Against `CT` (normal emails) with `tag0 ≠ tag1`, `wrapDistinguisher` outputs `true` with
probability `1 / 4` (independent `1/2` document match times `1/2` address match). -/
theorem eval_wrapDistinguisher_ideal {tag0 tag1 : List Bool} (htag : tag0 ≠ tag1) :
    (ProbComp.eval (stegoOneBitIdealExperiment (d := 1) uniformBoolChannel
      tag0 tag1 0#1 wrapDistinguisher)) true = (4 : ℝ≥0∞)⁻¹ := by
  have hiff : ∀ b0 b2 : Bool,
      ((if b0 = true then tag0 else tag1) = (if b2 = true then tag0 else tag1)) ↔ b0 = b2 := by
    intro b0 b2
    cases b0 <;> cases b2 <;> simp [htag, htag.symm]
  rw [eval_stegoOneBitIdealExperiment, wrapDistinguisher]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    eval_stegoOneBitIdealOracle, uniformBoolChannel, ProbComp.eval_uniform,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hiff, PMF.bind_const]
  simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, tsum_bool]
  simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, and_self, decide_true,
    decide_false, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
  have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hsum : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + (4⁻¹ + 4⁻¹) = 1 := by
    rw [← two_mul, ← two_mul, ← mul_assoc]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  simp only [← mul_add, h4, hsum, mul_one]

/-- `wrapDistinguisher` achieves distinguishing advantage `1 / 4` whenever `tag0 ≠ tag1`. -/
theorem advantage_wrapDistinguisher {tag0 tag1 : List Bool} (htag : tag0 ≠ tag1) :
    stegoOneBitAdvantage uniformBoolChannel (idealFunctionFamily 1 Bool) tag0 tag1 0#1
      wrapDistinguisher = (4 : ℝ≥0)⁻¹ := by
  apply NNReal.eq
  rw [stegoOneBitAdvantage_eq_game, Game.coe_advantage, Game.succProbability, Game.succProbability,
    eval_wrapDistinguisher_real, eval_wrapDistinguisher_ideal htag]
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, NNReal.coe_inv, NNReal.coe_ofNat]
  norm_num

/-- **Counterexample to literal Theorem 1 without `q ≤ 2 ^ d`** for Protocol 1 (`𝒮`,
`main.tex:379`): on the uniform 2-document channel with `d = 1` (`2 ^ 1 = 2 < 3 = q`), distinct
addresses `false ≠ true`, and `idealFunctionFamily 1 Bool`, we have `InSec^{prf}(t', 3) = 0` for
every `t'`, while `InSec^{SS}_{𝒮, 𝒞}(3, 3, 3) ≥ 1 / 4 > 0`. -/
theorem theorem1_proto1_counterexample_counter_wrap (t' : ℕ) :
    ¬ (proto1OneBitInSec uniformBoolChannel (idealFunctionFamily 1 Bool) false true 0#1 3 3 ≤
      prfInSec (idealFunctionFamily 1 Bool) t' 3) := by
  rw [prfInSec_idealFunctionFamily_eq_zero]
  have hle : (4 : ℝ≥0)⁻¹ ≤
      proto1OneBitInSec uniformBoolChannel (idealFunctionFamily 1 Bool) false true 0#1 3 3 := by
    rw [← advantage_wrapDistinguisher (tag0 := [false]) (tag1 := [true]) (by decide)]
    exact advantage_le_stegoOneBitInSec uniformBoolChannel (idealFunctionFamily 1 Bool)
      [false] [true] 0#1 isStepBounded_wrapDistinguisher isQueryBounded_wrapDistinguisher
  intro hcontra
  have h0 : (4 : ℝ≥0)⁻¹ ≤ 0 := hle.trans hcontra
  norm_num at h0

/-- **Counterexample to literal Theorem 1 without `q ≤ 2 ^ d`** for Protocol 2 (`𝒮'`,
`main.tex:379, 491-492`). -/
theorem theorem1_proto2_counterexample_counter_wrap (t' : ℕ) :
    ¬ (proto2OneBitInSec uniformBoolChannel (idealFunctionFamily 1 Bool) false true 0#1 3 3 ≤
      prfInSec (idealFunctionFamily 1 Bool) t' 3) := by
  rw [prfInSec_idealFunctionFamily_eq_zero]
  have hle : (4 : ℝ≥0)⁻¹ ≤
      proto2OneBitInSec uniformBoolChannel (idealFunctionFamily 1 Bool) false true 0#1 3 3 := by
    rw [← advantage_wrapDistinguisher (tag0 := [false, true]) (tag1 := [true, false]) (by decide)]
    exact advantage_le_stegoOneBitInSec uniformBoolChannel (idealFunctionFamily 1 Bool)
      [false, true] [true, false] 0#1 isStepBounded_wrapDistinguisher
      isQueryBounded_wrapDistinguisher
  intro hcontra
  have h0 : (4 : ℝ≥0)⁻¹ ≤ 0 := hle.trans hcontra
  norm_num at h0

/-! ### Sharpness of distinct recipient addresses (`addr1 ≠ addr2`) -/

/-- When `addr1 = addr2`, Protocol 1 fails reliability whenever `m = f (N, doc)`. -/
theorem proto1_reliability_fails_of_eq_addr {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr : Addr) (N : BitVec d) (t : ℕ) (doc : Doc) :
    proto1ExtractOneBit f addr N (proto1EmbedOneBitWith f addr addr (f (N, doc)) N t doc) ≠
      f (N, doc) := by
  simp [twoTagExtractOneBit_eq_ite]

/-- When `addr1 = addr2`, Protocol 2 fails reliability whenever `m = f (N, doc)`. -/
theorem proto2_reliability_fails_of_eq_addr {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr : Addr) (N : BitVec d) (t : ℕ) (doc : Doc) :
    proto2ExtractOneBit f addr addr N (proto2EmbedOneBitWith f addr addr (f (N, doc)) N t doc) ≠
      f (N, doc) := by
  simp [twoTagExtractOneBit_eq_ite]

/-! ### Unconditional non-degenerate intended-domain joint non-vacuity witness -/

/-- History-dependent non-constant channel sampler on 4 documents (`Fin 4`). -/
noncomputable def concreteHistoryChannel : ChannelSampler (Fin 4) :=
  fun h => (fun x : Fin 4 => x + ⟨h.length % 4, Nat.mod_lt _ (by decide)⟩) <$>
    ProbComp.uniform (Fin 4)

/-- `concreteHistoryChannel` is 1-step-bounded. -/
theorem isStepBounded_concreteHistoryChannel : concreteHistoryChannel.IsStepBounded 1 := by
  refine ChannelSampler.isStepBounded_of fun h => ?_
  change OracleComp.IsCostBounded (fun _ => 1)
    (_ <$> PFunctor.FreeM.map _ (ProbComp.unifFin _)) 1
  rw [PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff,
    OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query _

/-- Concrete keyed function `F : BitVec 4 → BitVec 4 × Fin 4 → Bool`. -/
def concretePRF (K : BitVec 4) (x : BitVec 4 × Fin 4) : Bool :=
  (((K ^^^ x.1).toNat + x.2.val) % 2) == 1

/-- Unconditional joint non-vacuity witness on a non-degenerate intended-domain instance
(`d = 4`, `Key = BitVec 4`, `Doc = Fin 4`, `Addr = Fin 3`, `addr1 = 0 ≠ 1 = addr2`,
history-dependent channel, 4-bit secret message `[true, false, true, true]`, and `q = 4 ≤ 16`),
simultaneously instantiating Protocol 1 and Protocol 2 reliability, Lemma 1, Lemma 2, Theorem 1,
multi-bit security, and `TimeM` runtime bounds. -/
theorem nonvacuity_proto1_and_proto2 :
    let addr1 : Fin 3 := 0
    let addr2 : Fin 3 := 1
    let ms : List Bool := [true, false, true, true]
    let docs : List (Fin 4) := [0, 2, 1, 3]
    addr1 ≠ addr2 ∧
      concreteHistoryChannel.IsStepBounded 1 ∧
      4 ≤ 2 ^ 4 ∧
      (let mails := proto1EmbedWith (concretePRF 5#4) addr1 addr2 ms 0#4 10 docs
       proto1Extract (concretePRF 5#4) addr2 0#4
         (mailboxMails addr1 mails) (mailboxMails addr2 mails) = ms) ∧
      (let mails := proto2EmbedMultiBitsWith (concretePRF 5#4) addr1 addr2 ms 0#4 10 docs
       proto2ExtractMultiBits (concretePRF 5#4) addr1 addr2 0#4
         (mailboxMails addr1 mails) = ms) ∧
      proto1OneBitInSec concreteHistoryChannel concretePRF addr1 addr2 0#4 12 4 ≤
        prfInSec concretePRF (12 + 4 * 1) 4 ∧
      proto2OneBitInSec concreteHistoryChannel concretePRF addr1 addr2 0#4 12 4 ≤
        prfInSec concretePRF (12 + 4 * 1) 4 ∧
      proto1MultiBitInSec concreteHistoryChannel concretePRF addr1 addr2 0#4 12 2 4 ≤
        prfInSec concretePRF (12 + 4 * (1 + 1)) 4 ∧
      proto2MultiBitInSec concreteHistoryChannel concretePRF addr1 addr2 0#4 12 2 4 ≤
        prfInSec concretePRF (12 + 4 * (1 + 1)) 4 := by
  have hne : (0 : Fin 3) ≠ 1 := by decide
  have hS : concreteHistoryChannel.IsStepBounded 1 := isStepBounded_concreteHistoryChannel
  refine ⟨hne, hS, by decide,
    proto1Extract_embedWith (concretePRF 5#4) hne [true, false, true, true] 0#4 10 [0, 2, 1, 3] rfl,
    proto2ExtractMultiBits_embedMultiBitsWith (concretePRF 5#4) hne [true, false, true, true]
      0#4 10 [0, 2, 1, 3] rfl,
    theorem1_proto1_insec_le hS concretePRF 0 1 0#4 12 4 (by decide),
    theorem1_proto2_insec_le hS concretePRF 0 1 0#4 12 4 (by decide),
    proto1_multiBit_insec_le hS concretePRF 0 1 0#4 12 2 4 (by decide),
    proto2_multiBit_insec_le hS concretePRF 0 1 0#4 12 2 4 (by decide)⟩

end Papers.arxiv_1506_04502
