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

public import Papers.arxiv_1506_04502.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset

/-!
# Security Reductions: Lemma 1, Lemma 2, and Theorem 1 (`arXiv:1506.04502`)

This module proves the security results of Sections 4.1.1 and 4.2.1 (together with their multi-bit
generalizations for Sections 4.1.2 and 4.2.2) of *Steganography and Broadcasting*
(`arXiv:1506.04502`, `main.tex`):

* **Lemma 1** (`main.tex:364-369`): for any channel `C`, the marginal document distribution of
  `EmbedOneBit` equals `C h` (`lemma1_proto1_doc_dist`, `lemma1_proto2_doc_dist`).
* **Lemma 2** (`main.tex:371-376`): when `F_K` is replaced by a uniformly random function `f`, the
  address distribution of `EmbedOneBit` equals the uniform distribution `𝒜` (assigning probability
  `1/2` to each distinct address array), and the full email has the normal distribution
  (`lemma2_proto1_addr_dist`, `lemma2_proto1_addr_prob`, `lemma2_proto2_addr_dist`,
  `lemma2_proto2_addr_prob`).
* **Theorem 1** (`main.tex:379-400, 491-492`): for any `c`-step-bounded channel sampler `S` and
  query bound `q ≤ 2 ^ d` (ensuring the `d`-bit counter `N` does not wrap around across `q` calls),
  the PRF distinguisher `oneBitReduction` satisfies Equation (1)
  (`eval_realExperiment_oneBitReduction`), Equation (2) (`eval_idealExperiment_oneBitReduction`),
  exact advantage equality (`advantage_oneBitReduction_eq`), and the insecurity bound
  `InSec^{SS}(t, q, q) ≤ InSec^{prf}_F(t + q * c, q)` for both Protocol 1
  (`theorem1_proto1_insec_le`) and Protocol 2 (`theorem1_proto2_insec_le`).
* **Multi-bit security**: the analogous reduction `multiBitReduction` proves
  `InSec^{SS}(t, q, l) ≤ InSec^{prf}_F(t + l * (1 + c), l)` whenever `l ≤ 2 ^ d`
  (`proto1_multiBit_insec_le`, `proto2_multiBit_insec_le`).
-/

public section

namespace Papers.arxiv_1506_04502

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Helper lemmas on `BitVec`, `PMF`, and `OracleComp.IsCostBounded` -/

private theorem bitVec_add_ofNat_succ {d : ℕ} (N : BitVec d) (j : ℕ) :
    (N + 1) + BitVec.ofNat d j = N + BitVec.ofNat d (j + 1) := by
  rw [show (1 : BitVec d) = BitVec.ofNat d 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod, ← Nat.add_assoc,
    ← Nat.mod_add_mod (N.toNat + 1 % 2 ^ d), Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]

private theorem bitVec_add_ofNat_ne_self {d j : ℕ} (hj : 0 < j) (hlt : j < 2 ^ d)
    (N : BitVec d) : N + BitVec.ofNat d j ≠ N := by
  intro heq
  have hval := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hval
  have hmod : (N.toNat + j) % 2 ^ d = N.toNat % 2 ^ d := by
    rw [← Nat.add_mod_mod, hval, Nat.mod_eq_of_lt N.isLt]
  have hltN : N.toNat < 2 ^ d := N.isLt
  by_cases hsum : N.toNat + j < 2 ^ d
  · rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt hltN] at hmod
    omega
  · have hlt2 : N.toNat + j - 2 ^ d < 2 ^ d := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hltN] at hmod
    omega

private def equiv_decide_eq (m : Bool) : Bool ≃ Bool where
  toFun y := decide (y = m)
  invFun b := if b then m else !m
  left_inv y := by cases y <;> cases m <;> rfl
  right_inv b := by cases b <;> cases m <;> rfl

private theorem uniformOfFintype_pi_map_eval {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (x : ι) :
    (PMF.uniformOfFintype (ι → α)).map (fun f => f x) = PMF.uniformOfFintype α := by
  have heq : (PMF.uniformOfFintype (ι → α)).map (fun f => f x) =
      ((PMF.uniformOfFintype (ι → α)).map (Equiv.piSplitAt x (fun _ => α))).map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [heq, PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_prod_map_fst]

private theorem isCostBounded_mul {ι : Type*} {spec : OracleSpec ι} {α : Type}
    {cost : ι → ℕ} {program : OracleComp spec α} {n : ℕ} (c : ℕ)
    (h : OracleComp.IsCostBounded cost program n) :
    OracleComp.IsCostBounded (fun q => cost q * c) program (n * c) := by
  induction h with
  | pure a n => exact .pure a (n * c)
  | liftBind q cont n _ ih =>
    rw [Nat.add_mul]
    exact .liftBind q cont (n * c) ih

private theorem isStepBounded_sample {Query α : Type} {spec : Query → Type}
    {program : ProbComp α} {c : ℕ} (h : OracleComp.IsQueryBounded program c) :
    IsStepBounded (ProbOracleComp.sample (spec := spec) program) c := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind n cont k _ ih =>
    have hq : ProbOracleComp.sample (spec := spec) (OracleComp.query n) =
        OracleComp.query (Sum.inl n) := rfl
    change IsStepBounded (ProbOracleComp.sample (spec := spec) (OracleComp.query n >>= cont)) _
    rw [ProbOracleComp.sample_bind, hq]
    exact OracleComp.IsCostBounded.liftBind (Sum.inl n) _ k ih

private theorem interpret_sample_pmf {Query α : Type} {spec : Query → Type}
    (oracle : (q : Query) → PMF (spec q)) (p : ProbComp α) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle oracle)
      (ProbOracleComp.sample p) = ProbComp.eval p := by
  rw [ProbOracleComp.interpret_sample, ← OracleComp.evalWith_eq_interpret]
  rfl

private theorem runWith_memoize_bind {Query Value α β : Type} [BEq Query]
    (dist : Query → PMF Value) (program : ProbOracleComp (fun _ : Query => Value) α)
    (next : α → ProbOracleComp (fun _ : Query => Value) β) (cache : List (Query × Value)) :
    ProbOracleComp.runWith (memoize dist) (program >>= next) cache =
      (ProbOracleComp.runWith (memoize dist) program cache).bind fun p =>
        ProbOracleComp.runWith (memoize dist) (next p.1) p.2 :=
  ProbOracleComp.runWith_bind _ _ _ _

private theorem runWith_memoize_sample_bind {Query Value α β : Type} [BEq Query]
    (dist : Query → PMF Value) (sampler : ProbComp α)
    (next : α → ProbOracleComp (fun _ : Query => Value) β) (cache : List (Query × Value)) :
    ProbOracleComp.runWith (memoize dist) (ProbOracleComp.sample sampler >>= next) cache =
      (ProbComp.eval sampler).bind fun a =>
        ProbOracleComp.runWith (memoize dist) (next a) cache := by
  rw [runWith_memoize_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
  rfl

private theorem runWith_memoize_query_fresh {Query Value : Type} [BEq Query]
    (dist : Query → PMF Value) (q : Query) (cache : List (Query × Value))
    (hfresh : cache.lookup q = none) :
    ProbOracleComp.runWith (memoize dist) (ProbOracleComp.query q) cache =
      (dist q).map fun v => (v, (q, v) :: cache) := by
  rw [ProbOracleComp.runWith_query]
  simp only [memoize, hfresh, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]

private theorem isStepBounded_oneBitReductionHandler {d : ℕ} {Doc Addr : Type}
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c) (tag0 tag1 : List Addr)
    (qry : StegoOneBitQuery Doc) (N : BitVec d) :
    IsStepBounded ((oneBitReductionHandler S tag0 tag1 qry).run N) (1 + c) := by
  rcases qry with ⟨m, h, t⟩
  rw [oneBitReductionHandler_run, Nat.add_comm 1 c]
  refine (isStepBounded_sample (hS.queryBounded h)).bind fun doc => ?_
  rw [← Nat.add_zero 1]
  refine (OracleComp.IsCostBounded.query (Sum.inr (N, doc))).bind fun y => ?_
  exact OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_oneBitReductionHandler {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr)
    (qry : StegoOneBitQuery Doc) (N : BitVec d) :
    ((oneBitReductionHandler S tag0 tag1 qry).run N).IsQueryBounded 1 := by
  rcases qry with ⟨m, h, t⟩
  rw [oneBitReductionHandler_run, ← Nat.zero_add 1]
  refine (ProbOracleComp.IsQueryBounded.sample (S h)).bind fun doc => ?_
  rw [← Nat.add_zero 1]
  refine (ProbOracleComp.IsQueryBounded.query (N, doc)).bind fun y => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-! ### Lemma 1: Document Marginal Distribution (`main.tex:364-369`) -/

/-- Generic two-tag Lemma 1 (`main.tex:364-369`): for any channel `C`, the document distribution of
`twoTagEmbedOneBitPMF` equals `C h`. -/
theorem twoTag_doc_dist {d : ℕ} {Doc Addr : Type*} (C : Channel Doc) (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    (twoTagEmbedOneBitPMF C f tag0 tag1 m N h t).map extractDocument = C h := by
  rw [twoTagEmbedOneBitPMF_map]
  have hid : extractDocument ∘ twoTagEmbedOneBitWith f tag0 tag1 m N t = id := by
    funext doc
    exact twoTagEmbedOneBitWith_doc f tag0 tag1 m N t doc
  rw [hid, PMF.map_id]

/-- **Lemma 1** for Protocol 1 (`𝒮`, `main.tex:364-369`): the document distribution of
`𝒮.EmbedOneBit(K, m, N, h, t)` equals the channel distribution `𝒟_h`. -/
theorem lemma1_proto1_doc_dist {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (h : List Doc)
    (t : ℕ) :
    (proto1EmbedOneBitPMF C f addr1 addr2 m N h t).map extractDocument = C h :=
  twoTag_doc_dist C f (proto1Addr0 addr1) (proto1Addr1 addr2) m N h t

/-- Pointwise probability form of **Lemma 1** for Protocol 1 (`main.tex:369`):
`Pr_{(dᵢ, adrᵢ, tᵢ) ← 𝒮.EmbedOneBit(K, m, N, h, t)}[dᵢ = doc] = Pr_{𝒟_h}[doc]`. -/
theorem lemma1_proto1_doc_prob {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (h : List Doc)
    (t : ℕ) (doc : Doc) :
    ((proto1EmbedOneBitPMF C f addr1 addr2 m N h t).map extractDocument) doc = C h doc :=
  congrArg (fun p => p doc) (lemma1_proto1_doc_dist C f addr1 addr2 m N h t)

/-- **Lemma 1** for Protocol 2 (`𝒮'`, `main.tex:364-369, 491-492`): the document distribution of
`𝒮'.EmbedOneBit(K, m, N, h, t)` equals `𝒟_h`. -/
theorem lemma1_proto2_doc_dist {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (h : List Doc)
    (t : ℕ) :
    (proto2EmbedOneBitPMF C f addr1 addr2 m N h t).map extractDocument = C h :=
  twoTag_doc_dist C f (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) m N h t

/-- Pointwise probability form of **Lemma 1** for Protocol 2 (`main.tex:369, 491-492`). -/
theorem lemma1_proto2_doc_prob {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (h : List Doc)
    (t : ℕ) (doc : Doc) :
    ((proto2EmbedOneBitPMF C f addr1 addr2 m N h t).map extractDocument) doc = C h doc :=
  congrArg (fun p => p doc) (lemma1_proto2_doc_dist C f addr1 addr2 m N h t)

/-! ### Lemma 2: Random-Function Address Distribution and Normal Emails (`main.tex:371-376`) -/

/-- When `tag0 ≠ tag1`, `uniformPairPMF tag0 tag1` coincides with
`PMF.uniformOfFinset {tag0, tag1}`. -/
theorem uniformPairPMF_eq_uniformOfFinset {α : Type*} [DecidableEq α] {tag0 tag1 : α}
    (htag : tag0 ≠ tag1) :
    uniformPairPMF tag0 tag1 =
      PMF.uniformOfFinset ({tag0, tag1} : Finset α) (by simp) := by
  refine PMF.pmf_eq_uniformOfFinset_of_ite_const (by simp) (c := (2 : ℝ≥0∞)⁻¹) fun a => ?_
  rw [uniformPairPMF_apply htag a]
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- Generic two-tag joint normality under a uniformly random function `f`: for any channel `C`,
replacing `F_K` with a uniformly random function `f` yields the exact normal email distribution
`normalMailPMF C tag0 tag1 h t`. -/
theorem twoTag_random_joint_dist {d : ℕ} {Doc Addr : Type*} [Fintype Doc] [DecidableEq Doc]
    (C : Channel Doc) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    (PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
        (fun f => twoTagEmbedOneBitPMF C f tag0 tag1 m N h t) =
      normalMailPMF C tag0 tag1 h t := by
  simp_rw [twoTagEmbedOneBitPMF_eq_bind]
  rw [normalMailPMF_eq_bind_bool, PMF.bind_comm]
  refine congrArg ((C h).bind) (funext fun doc => ?_)
  have hpi : (PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
        (fun f => PMF.pure (twoTagEmbedOneBitWith f tag0 tag1 m N t doc)) =
      ((PMF.uniformOfFintype (BitVec d × Doc → Bool)).map (fun f => f (N, doc))).bind
        (fun y => PMF.pure ⟨doc, if y = m then tag0 else tag1, t⟩) := by
    simp only [PMF.bind_map, Function.comp_def, twoTagEmbedOneBitWith_eq_mk]
  rw [hpi, uniformOfFintype_pi_map_eval]
  have hreidx : (PMF.uniformOfFintype Bool).bind
        (fun y => PMF.pure ⟨doc, if y = m then tag0 else tag1, t⟩) =
      (PMF.uniformOfFintype Bool).bind
        (fun b => PMF.pure (⟨doc, if b then tag0 else tag1, t⟩ : Email Doc Addr)) := by
    refine (PMF.uniformOfFintype_bind_equiv (equiv_decide_eq m).symm _).symm.trans ?_
    refine congrArg ((PMF.uniformOfFintype Bool).bind) (funext fun y => ?_)
    cases y <;> cases m <;> rfl
  exact hreidx

/-- Generic two-tag **Lemma 2** (`main.tex:371-376`): under a uniformly random function `f`, the
marginal address distribution of `twoTagEmbedOneBitPMF` equals `uniformPairPMF tag0 tag1`. -/
theorem twoTag_random_addr_dist {d : ℕ} {Doc Addr : Type*} [Fintype Doc] [DecidableEq Doc]
    (C : Channel Doc) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
        (fun f => twoTagEmbedOneBitPMF C f tag0 tag1 m N h t)).map extractAddresses =
      uniformPairPMF tag0 tag1 := by
  rw [twoTag_random_joint_dist, normalMailPMF_eq_bind, PMF.map_bind]
  have hconst : ∀ doc : Doc,
      ((uniformPairPMF tag0 tag1).map fun addrs => (⟨doc, addrs, t⟩ : Email Doc Addr)).map
          extractAddresses =
        uniformPairPMF tag0 tag1 := by
    intro doc
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp_rw [hconst]
  exact PMF.bind_const _ _

/-- **Lemma 2** for Protocol 1 (`𝒮`, `main.tex:371-376`): under a uniformly random function `f`,
the address distribution of `𝒮.EmbedOneBit` equals `𝒜 = proto1AddrDist addr1 addr2`. -/
theorem lemma2_proto1_addr_dist {d : ℕ} {Doc Addr : Type*} [Fintype Doc] [DecidableEq Doc]
    (C : Channel Doc) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
        (fun f => proto1EmbedOneBitPMF C f addr1 addr2 m N h t)).map extractAddresses =
      proto1AddrDist addr1 addr2 :=
  twoTag_random_addr_dist C (proto1Addr0 addr1) (proto1Addr1 addr2) m N h t

/-- Explicit `1 / 2` probability statement of **Lemma 2** for Protocol 1 (`main.tex:375-376`):
each of `<address1>` and `<address2>` occurs with probability `1 / 2`. -/
theorem lemma2_proto1_addr_prob {d : ℕ} {Doc Addr : Type*} [Fintype Doc] [DecidableEq Doc]
    (C : Channel Doc) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    (((PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
        (fun f => proto1EmbedOneBitPMF C f addr1 addr2 m N h t)).map extractAddresses)
        [addr1] = (2 : ℝ≥0∞)⁻¹ ∧
      (((PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
          (fun f => proto1EmbedOneBitPMF C f addr1 addr2 m N h t)).map extractAddresses)
        [addr2] = (2 : ℝ≥0∞)⁻¹ := by
  classical
  rw [lemma2_proto1_addr_dist]
  have htag : ([addr1] : List Addr) ≠ [addr2] := by simpa using hne
  constructor <;> rw [uniformPairPMF_apply htag] <;> simp

/-- **Lemma 2** for Protocol 2 (`𝒮'`, `main.tex:371-376, 491-492`): under a uniformly random
function `f`, the address distribution of `𝒮'.EmbedOneBit` equals `𝒜 = proto2AddrDist addr1 addr2`.
-/
theorem lemma2_proto2_addr_dist {d : ℕ} {Doc Addr : Type*} [Fintype Doc] [DecidableEq Doc]
    (C : Channel Doc) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
        (fun f => proto2EmbedOneBitPMF C f addr1 addr2 m N h t)).map extractAddresses =
      proto2AddrDist addr1 addr2 :=
  twoTag_random_addr_dist C (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) m N h t

/-- Explicit `1 / 2` probability statement of **Lemma 2** for Protocol 2 (`main.tex:375-376,
491-492`): each of `<address1, address2>` and `<address2, address1>` occurs with probability `1/2`.
-/
theorem lemma2_proto2_addr_prob {d : ℕ} {Doc Addr : Type*} [Fintype Doc] [DecidableEq Doc]
    (C : Channel Doc) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    (((PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
        (fun f => proto2EmbedOneBitPMF C f addr1 addr2 m N h t)).map extractAddresses)
        [addr1, addr2] = (2 : ℝ≥0∞)⁻¹ ∧
      (((PMF.uniformOfFintype (BitVec d × Doc → Bool)).bind
          (fun f => proto2EmbedOneBitPMF C f addr1 addr2 m N h t)).map extractAddresses)
        [addr2, addr1] = (2 : ℝ≥0∞)⁻¹ := by
  classical
  rw [lemma2_proto2_addr_dist]
  have htag : ([addr1, addr2] : List Addr) ≠ [addr2, addr1] := by
    intro heq
    exact hne (List.cons.inj heq).1
  constructor <;> rw [uniformPairPMF_apply htag] <;> simp

/-! ### Theorem 1: One-Bit PRF Security Reduction (`main.tex:379-400, 491-492`) -/

/-- Query-budget preservation for `oneBitReduction`: if `G` makes at most `q` steganography
queries, then `A = oneBitReduction S tag0 tag1 N₀ G` makes at most `q` PRF queries. -/
theorem isQueryBounded_oneBitReduction {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) {G : StegoOneBitAdversary Doc Addr} {q : ℕ}
    (hG : G.IsQueryBounded q) :
    (oneBitReduction S tag0 tag1 N₀ G).IsQueryBounded q := by
  rw [oneBitReduction_eq_map_interpret]
  change OracleComp.IsCostBounded _ (Prod.fst <$> _) q
  rw [OracleComp.isCostBounded_map_iff]
  refine OracleComp.IsCostBounded.run_interpret (fun qry N => ?_) hG N₀
  rcases qry with n | qry
  · simpa [OracleComp.sumHandler, StateT.run, StateT.lift] using
      (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : BitVec d × Doc => Bool)
        (ProbComp.unifFin n)).bind fun a => OracleComp.IsCostBounded.pure (a, N) 0
  · exact isQueryBounded_oneBitReductionHandler S tag0 tag1 qry N

/-- Step-budget preservation for `oneBitReduction` (`t + q * O(1)`, `main.tex:379`): if `S` is
`c`-step-bounded, `G` runs in at most `t` steps, and `G` makes at most `q` queries, then
`A = oneBitReduction S tag0 tag1 N₀ G` runs in at most `t + q * c` steps. -/
theorem isStepBounded_oneBitReduction {d : ℕ} {Doc Addr : Type} {S : ChannelSampler Doc} {c : ℕ}
    (hS : S.IsStepBounded c) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    {G : StegoOneBitAdversary Doc Addr} {t q : ℕ}
    (ht : IsStepBounded G t) (hq : G.IsQueryBounded q) :
    IsStepBounded (oneBitReduction S tag0 tag1 N₀ G) (t + q * c) := by
  have hcomb : OracleComp.IsCostBounded
      (fun x : ℕ ⊕ StegoOneBitQuery Doc => 1 + Sum.elim (fun _ => 0) (fun _ => 1) x * c)
      G (t + q * c) :=
    ht.add (isCostBounded_mul c hq)
  rw [oneBitReduction_eq_map_interpret]
  change OracleComp.IsCostBounded _ (Prod.fst <$> _) (t + q * c)
  rw [OracleComp.isCostBounded_map_iff]
  refine OracleComp.IsCostBounded.run_interpret (fun qry N => ?_) hcomb N₀
  rcases qry with n | qry
  · simp only [Sum.elim_inl, Nat.zero_mul, Nat.add_zero]
    change IsStepBounded (do
      let a ← ProbOracleComp.sample (spec := fun _ : BitVec d × Doc => Bool) (ProbComp.unifFin n)
      pure (a, N)) 1
    simpa only [ProbComp.unifFin, Nat.add_zero] using
      (isStepBounded_sample (spec := fun _ : BitVec d × Doc => Bool)
        (OracleComp.IsCostBounded.query n)).bind fun a =>
        OracleComp.IsCostBounded.pure (a, N) 0
  · simp only [Sum.elim_inr, Nat.one_mul]
    exact isStepBounded_oneBitReductionHandler hS tag0 tag1 qry N

/-- Core real-world correspondence for fixed function `f`. -/
private theorem interpret_oneBitReduction_fixed {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr)
    (G : StegoOneBitAdversary Doc Addr) (N : BitVec d) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (oneBitReductionHandler S tag0 tag1)) G).run N) =
      ProbOracleComp.runWith
        (fun qry state => ProbComp.eval (stegoOneBitRealOracle S f tag0 tag1 qry state)) G N := by
  induction G using ProbOracleComp.induction generalizing N with
  | pure b =>
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    rw [ProbOracleComp.sample_unifFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    simp only [OracleComp.sumHandler, StateT.run, StateT.lift,
      ProbOracleComp.sample_unifFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin]
    refine congrArg ((PMF.uniformOfFintype (Fin (n + 1))).bind) (funext fun i => ?_)
    exact ih i N
  | query_bind qry cont ih =>
    rcases qry with ⟨m, h, t⟩
    rw [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, OracleComp.interpret_bind]
    simp only [OracleComp.sumHandler, oneBitReductionHandler_run,
      OracleComp.interpret_bind, OracleComp.interpret_pure,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    rw [interpret_sample_pmf, ← ProbOracleComp.query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, eval_stegoOneBitRealOracle, PMF.bind_map]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler,
      twoTagEmbedOneBitWith_eq_mk]
    refine congrArg ((ProbComp.eval (S h)).bind) (funext fun doc => ?_)
    exact ih ⟨doc, if f (N, doc) = m then tag0 else tag1, t⟩ (N + 1)

/-- **Equation (1)** of Theorem 1 (`main.tex:390`): against `F_K`, the PRF adversary
`oneBitReduction` produces the exact same output distribution as `G` against `ST`. -/
theorem eval_realExperiment_oneBitReduction {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) :
    ProbComp.eval (PRF.realExperiment F (oneBitReduction S tag0 tag1 N₀ G)) =
      ProbComp.eval (stegoOneBitRealExperiment S F tag0 tag1 N₀ G) := by
  rw [PRF.eval_realExperiment, eval_stegoOneBitRealExperiment]
  refine congrArg ((PMF.uniformOfFintype Key).bind) (funext fun K => ?_)
  rw [oneBitReduction_eq_map_interpret, OracleComp.interpret_map, _root_.PMF.monad_map_eq_map,
    interpret_oneBitReduction_fixed]

/-- Core ideal-world simulation invariant: while the next `q` counter values
`N, N + 1, ..., N + q - 1` are absent from `cache` and `q ≤ 2 ^ d`, running `oneBitReduction`
against the lazy random oracle produces the exact same result distribution as running `G` against
`CT`. -/
private theorem runWith_memoize_oneBitReduction {d : ℕ} {Doc Addr : Type} [DecidableEq Doc]
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr)
    {G : StegoOneBitAdversary Doc Addr} {q : ℕ} (hG : G.IsQueryBounded q) (hq : q ≤ 2 ^ d)
    (N : BitVec d) (cache : List ((BitVec d × Doc) × Bool))
    (hfresh : ∀ i < q, ∀ doc : Doc, cache.lookup (N + BitVec.ofNat d i, doc) = none) :
    (ProbOracleComp.runWith (memoize fun _ : BitVec d × Doc => PMF.uniformOfFintype Bool)
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (oneBitReductionHandler S tag0 tag1)) G).run N) cache).map (fun x => x.1.1) =
      (ProbOracleComp.runWith
        (fun qry state => ProbComp.eval (stegoOneBitIdealOracle (d := d) S tag0 tag1 qry state))
        G N).map Prod.fst := by
  induction hG generalizing N cache with
  | pure b n =>
    simp [ProbOracleComp.runWith_pure]
  | liftBind qry cont q' hcont ih =>
    rcases qry with n | ⟨m, h, t⟩
    · simp only [Sum.elim_inl, Nat.add_zero] at hq hfresh ⊢
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      simp only [OracleComp.sumHandler, StateT.run, StateT.lift,
        ← ProbOracleComp.sample_unifFin, bind_assoc, pure_bind]
      rw [runWith_memoize_sample_bind, ProbComp.eval_unifFin, PMF.map_bind,
        ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin, PMF.map_bind]
      refine congrArg ((PMF.uniformOfFintype (Fin (n + 1))).bind) (funext fun i => ?_)
      exact ih i hq N cache hfresh
    · simp only [Sum.elim_inr] at hq hfresh ⊢
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      simp only [OracleComp.sumHandler, oneBitReductionHandler_run, bind_assoc, pure_bind]
      rw [runWith_memoize_sample_bind, PMF.map_bind,
        show (OracleComp.query (Sum.inr (m, h, t)) : ProbOracleComp _ _) =
          ProbOracleComp.query (m, h, t) from rfl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
        eval_stegoOneBitIdealOracle, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def]
      refine congrArg ((ProbComp.eval (S h)).bind) (funext fun doc => ?_)
      have hfresh0 : cache.lookup (N, doc) = none := by
        simpa using hfresh 0 (by omega) doc
      rw [runWith_memoize_bind, runWith_memoize_query_fresh _ (N, doc) cache hfresh0,
        PMF.bind_map, PMF.map_bind]
      have hstep : ∀ y : Bool,
          let H := OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (oneBitReductionHandler S tag0 tag1)
          (ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Bool)
            ((OracleComp.interpret H (cont ⟨doc, if y = m then tag0 else tag1, t⟩)).run (N + 1))
            (((N, doc), y) :: cache)).map (fun x => x.1.1) =
          (ProbOracleComp.runWith
            (fun qry state => ProbComp.eval (stegoOneBitIdealOracle (d := d) S tag0 tag1 qry state))
            (cont ⟨doc, if y = m then tag0 else tag1, t⟩) (N + 1)).map Prod.fst := by
        intro y _
        refine ih ⟨doc, if y = m then tag0 else tag1, t⟩ (by omega) (N + 1) (((N, doc), y) :: cache)
          fun j hj doc' => ?_
        have hne : ((N + 1) + BitVec.ofNat d j, doc') ≠ (N, doc) := by
          intro heq
          have hfst := (Prod.mk.inj heq).1
          rw [bitVec_add_ofNat_succ] at hfst
          exact bitVec_add_ofNat_ne_self (by omega) (by omega) N hfst
        have hbeq : (((N + 1) + BitVec.ofNat d j, doc') == (N, doc)) = false :=
          beq_false_of_ne hne
        change (match ((N + 1) + BitVec.ofNat d j, doc') == (N, doc) with
          | true => some y
          | false => cache.lookup ((N + 1) + BitVec.ofNat d j, doc')) = none
        rw [hbeq, bitVec_add_ofNat_succ]
        exact hfresh (j + 1) (by omega) doc'
      have hbind := congrArg ((PMF.uniformOfFintype Bool).bind) (funext hstep)
      refine hbind.trans ?_
      refine (PMF.uniformOfFintype_bind_equiv (equiv_decide_eq m).symm _).symm.trans ?_
      refine congrArg ((PMF.uniformOfFintype Bool).bind) (funext fun y => ?_)
      cases y <;> cases m <;> rfl

/-- **Equation (2)** of Theorem 1 (`main.tex:394`): when `q ≤ 2 ^ d` (no counter wrap-around),
against a uniformly random function `f`, `oneBitReduction` produces the exact same output
distribution as `G` against the normal-mail oracle `CT`. -/
theorem eval_idealExperiment_oneBitReduction {d : ℕ} {Doc Addr : Type}
    [Fintype Doc] [DecidableEq Doc] (S : ChannelSampler Doc) (tag0 tag1 : List Addr)
    (N₀ : BitVec d) {G : StegoOneBitAdversary Doc Addr} {q : ℕ}
    (hG : G.IsQueryBounded q) (hq : q ≤ 2 ^ d) :
    ProbComp.eval (PRF.idealExperiment (oneBitReduction S tag0 tag1 N₀ G)) =
      ProbComp.eval (stegoOneBitIdealExperiment (d := d) S tag0 tag1 N₀ G) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, oneBitReduction_eq_map_interpret,
    ProbOracleComp.runWith_map, PMF.map_comp, eval_stegoOneBitIdealExperiment]
  exact runWith_memoize_oneBitReduction S tag0 tag1 hG hq N₀ [] (fun _ _ _ => rfl)

/-- **Advantage equality** of Theorem 1 (`main.tex:397`): for any `q`-query adversary `G` with
`q ≤ 2 ^ d`, `Adv^{prf}_F(A) = Adv^{SS}_{𝒮, 𝒞}(G)`. -/
theorem advantage_oneBitReduction_eq {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) {G : StegoOneBitAdversary Doc Addr} {q : ℕ}
    (hG : G.IsQueryBounded q) (hq : q ≤ 2 ^ d) :
    PRF.advantage F (oneBitReduction S tag0 tag1 N₀ G) =
      stegoOneBitAdvantage S F tag0 tag1 N₀ G := by
  rw [PRF.advantage, stegoOneBitAdvantage_eq_game,
    eval_realExperiment_oneBitReduction, eval_idealExperiment_oneBitReduction S tag0 tag1 N₀ hG hq]

/-- Generic two-tag **Theorem 1** (`main.tex:379`): for any `c`-step-bounded channel sampler `S`
and `q ≤ 2 ^ d`, `InSec^{SS}(t, q, q) ≤ InSec^{prf}_F(t + q * c, q)`. -/
theorem theorem1_twoTag_insec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c)
    (F : Key → BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    (t q : ℕ) (hq : q ≤ 2 ^ d) :
    stegoOneBitInSec S F tag0 tag1 N₀ t q ≤ prfInSec F (t + q * c) q := by
  refine stegoOneBitInSec_le S F tag0 tag1 N₀ fun G htG hqG => ?_
  rw [← advantage_oneBitReduction_eq S F tag0 tag1 N₀ hqG hq]
  exact advantage_le_prfInSec F (isStepBounded_oneBitReduction hS tag0 tag1 N₀ htG hqG)
    (isQueryBounded_oneBitReduction S tag0 tag1 N₀ hqG)

/-- **Theorem 1** for Protocol 1 (`𝒮`, `main.tex:379`):
`InSec^{SS}_{𝒮, 𝒞}(t, q, q) ≤ InSec^{prf}_F(t + q * c, q)` whenever `S` is `c`-step-bounded and
`q ≤ 2 ^ d`. -/
theorem theorem1_proto1_insec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c)
    (F : Key → BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N₀ : BitVec d)
    (t q : ℕ) (hq : q ≤ 2 ^ d) :
    proto1OneBitInSec S F addr1 addr2 N₀ t q ≤ prfInSec F (t + q * c) q :=
  theorem1_twoTag_insec_le hS F (proto1Addr0 addr1) (proto1Addr1 addr2) N₀ t q hq

/-- **Theorem 1** for Protocol 2 (`𝒮'`, `main.tex:379, 491-492`):
`InSec^{SS}_{𝒮', 𝒞}(t, q, q) ≤ InSec^{prf}_F(t + q * c, q)` whenever `S` is `c`-step-bounded and
`q ≤ 2 ^ d`. -/
theorem theorem1_proto2_insec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c)
    (F : Key → BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N₀ : BitVec d)
    (t q : ℕ) (hq : q ≤ 2 ^ d) :
    proto2OneBitInSec S F addr1 addr2 N₀ t q ≤ prfInSec F (t + q * c) q :=
  theorem1_twoTag_insec_le hS F (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) N₀ t q hq

/-! ### Multi-Bit Security Reduction (§3.3, §4.1.2, §4.2.2) -/

private theorem isQueryBounded_multiBitReductionLoop {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr) (ms : List Bool) (h : List Doc) (t : ℕ)
    (N : BitVec d) :
    ((multiBitReductionLoop S tag0 tag1 ms h t).run N).IsQueryBounded ms.length := by
  induction ms generalizing h t N with
  | nil =>
    rw [multiBitReductionLoop_nil, List.length_nil]
    exact OracleComp.IsCostBounded.pure ([], N) 0
  | cons m ms ih =>
    rw [multiBitReductionLoop_cons, List.length_cons, Nat.add_comm ms.length 1]
    refine (isQueryBounded_oneBitReductionHandler S tag0 tag1 (m, h, t) N).bind fun p => ?_
    rw [← Nat.add_zero ms.length]
    refine (ih (h ++ [extractDocument p.1]) (t + 1) p.2).bind fun q => ?_
    exact OracleComp.IsCostBounded.pure (p.1 :: q.1, q.2) 0

private theorem isStepBounded_multiBitReductionLoop {d : ℕ} {Doc Addr : Type}
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c) (tag0 tag1 : List Addr)
    (ms : List Bool) (h : List Doc) (t : ℕ) (N : BitVec d) :
    IsStepBounded ((multiBitReductionLoop S tag0 tag1 ms h t).run N) (ms.length * (1 + c)) := by
  induction ms generalizing h t N with
  | nil =>
    rw [multiBitReductionLoop_nil, List.length_nil, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure ([], N) 0
  | cons m ms ih =>
    rw [multiBitReductionLoop_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (ms.length * (1 + c)) (1 + c)]
    refine (isStepBounded_oneBitReductionHandler hS tag0 tag1 (m, h, t) N).bind fun p => ?_
    rw [← Nat.add_zero (ms.length * (1 + c))]
    refine (ih (h ++ [extractDocument p.1]) (t + 1) p.2).bind fun q => ?_
    exact OracleComp.IsCostBounded.pure (p.1 :: q.1, q.2) 0

/-- Query-budget preservation for `multiBitReduction`: an adversary totaling at most `l` hidden
bits yields a PRF adversary making at most `l` PRF queries. -/
theorem isQueryBounded_multiBitReduction {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) {G : StegoMultiBitAdversary Doc Addr} {l : ℕ}
    (hl : IsBitBounded G l) :
    (multiBitReduction S tag0 tag1 N₀ G).IsQueryBounded l := by
  rw [multiBitReduction_eq_map_interpret]
  change OracleComp.IsCostBounded _ (Prod.fst <$> _) l
  rw [OracleComp.isCostBounded_map_iff]
  refine OracleComp.IsCostBounded.run_interpret (fun qry N => ?_) hl N₀
  rcases qry with n | ⟨ms, h, t⟩
  · simpa [OracleComp.sumHandler, StateT.run, StateT.lift] using
      (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : BitVec d × Doc => Bool)
        (ProbComp.unifFin n)).bind fun a => OracleComp.IsCostBounded.pure (a, N) 0
  · rw [multiBitReductionHandler_run]
    exact isQueryBounded_multiBitReductionLoop S tag0 tag1 ms h t N

/-- Step-budget preservation for `multiBitReduction`: an adversary running in at most `t` steps and
totaling at most `l` hidden bits yields a PRF adversary running in at most `t + l * (1 + c)` steps.
-/
theorem isStepBounded_multiBitReduction {d : ℕ} {Doc Addr : Type} {S : ChannelSampler Doc} {c : ℕ}
    (hS : S.IsStepBounded c) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    {G : StegoMultiBitAdversary Doc Addr} {t l : ℕ}
    (ht : IsStepBounded G t) (hl : IsBitBounded G l) :
    IsStepBounded (multiBitReduction S tag0 tag1 N₀ G) (t + l * (1 + c)) := by
  have hcomb : OracleComp.IsCostBounded
      (fun x : ℕ ⊕ StegoMultiBitQuery Doc =>
        1 + Sum.elim (fun _ => 0) (fun qry => qry.1.length) x * (1 + c))
      G (t + l * (1 + c)) :=
    ht.add (isCostBounded_mul (1 + c) hl)
  rw [multiBitReduction_eq_map_interpret]
  change OracleComp.IsCostBounded _ (Prod.fst <$> _) (t + l * (1 + c))
  rw [OracleComp.isCostBounded_map_iff]
  refine OracleComp.IsCostBounded.run_interpret (fun qry N => ?_) hcomb N₀
  rcases qry with n | ⟨ms, h, t⟩
  · simp only [Sum.elim_inl, Nat.zero_mul, Nat.add_zero]
    change IsStepBounded (do
      let a ← ProbOracleComp.sample (spec := fun _ : BitVec d × Doc => Bool) (ProbComp.unifFin n)
      pure (a, N)) 1
    simpa only [ProbComp.unifFin, Nat.add_zero] using
      (isStepBounded_sample (spec := fun _ : BitVec d × Doc => Bool)
        (OracleComp.IsCostBounded.query n)).bind fun a =>
        OracleComp.IsCostBounded.pure (a, N) 0
  · simp only [Sum.elim_inr]
    rw [multiBitReductionHandler_run]
    exact (isStepBounded_multiBitReductionLoop hS tag0 tag1 ms h t N).mono (Nat.le_add_left _ 1)

private theorem interpret_multiBitReductionLoop_fixed {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr)
    (ms : List Bool) (h : List Doc) (t : ℕ) (N : BitVec d) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
      ((multiBitReductionLoop S tag0 tag1 ms h t).run N) =
      ProbComp.eval (stegoMultiBitRealOracle S f tag0 tag1 (ms, h, t) N) := by
  induction ms generalizing h t N with
  | nil =>
    rw [multiBitReductionLoop_nil, eval_stegoMultiBitRealOracle, twoTagEmbed_nil]
    simp [Probability.PMF.monad_pure_eq_pure, PMF.map]
  | cons m ms ih =>
    rw [multiBitReductionLoop_cons, oneBitReductionHandler_run, eval_stegoMultiBitRealOracle,
      twoTagEmbed_cons, List.length_cons]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    rw [interpret_sample_pmf]
    simp only [ProbComp.eval_bind, eval_twoTagEmbedOneBit, twoTagEmbedOneBitPMF_eq_bind,
      ChannelSampler.dist_apply, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler,
      twoTagEmbedOneBitWith_eq_mk]
    refine congrArg ((ProbComp.eval (S h)).bind) (funext fun doc => ?_)
    have hrec := ih (h ++ [doc]) (t + 1) (N + 1)
    rw [eval_stegoMultiBitRealOracle] at hrec
    rw [hrec]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, bitVec_add_ofNat_succ]

private theorem interpret_multiBitReduction_fixed {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr)
    (G : StegoMultiBitAdversary Doc Addr) (N : BitVec d) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (multiBitReductionHandler S tag0 tag1)) G).run N) =
      ProbOracleComp.runWith
        (fun qry state => ProbComp.eval (stegoMultiBitRealOracle S f tag0 tag1 qry state)) G N := by
  induction G using ProbOracleComp.induction generalizing N with
  | pure b =>
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    rw [ProbOracleComp.sample_unifFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    simp only [OracleComp.sumHandler, StateT.run, StateT.lift,
      ProbOracleComp.sample_unifFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin]
    refine congrArg ((PMF.uniformOfFintype (Fin (n + 1))).bind) (funext fun i => ?_)
    exact ih i N
  | query_bind qry cont ih =>
    rcases qry with ⟨ms, h, t⟩
    rw [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, OracleComp.interpret_bind]
    simp only [OracleComp.sumHandler, Probability.PMF.monad_bind_eq_bind]
    have hloop := interpret_multiBitReductionLoop_fixed S f tag0 tag1 ms h t N
    rw [multiBitReductionHandler_run, hloop, ← ProbOracleComp.query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query]
    refine congrArg ((ProbComp.eval (stegoMultiBitRealOracle S f tag0 tag1 (ms, h, t) N)).bind)
      (funext fun p => ?_)
    exact ih p.1 p.2

/-- Real-world equality for `multiBitReduction`. -/
theorem eval_realExperiment_multiBitReduction {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoMultiBitAdversary Doc Addr) :
    ProbComp.eval (PRF.realExperiment F (multiBitReduction S tag0 tag1 N₀ G)) =
      ProbComp.eval (stegoMultiBitRealExperiment S F tag0 tag1 N₀ G) := by
  rw [PRF.eval_realExperiment, eval_stegoMultiBitRealExperiment]
  refine congrArg ((PMF.uniformOfFintype Key).bind) (funext fun K => ?_)
  rw [multiBitReduction_eq_map_interpret, OracleComp.interpret_map, _root_.PMF.monad_map_eq_map,
    interpret_multiBitReduction_fixed]

private theorem runWith_memoize_multiBitLoop {d : ℕ} {Doc Addr : Type} [DecidableEq Doc]
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr)
    (ms : List Bool) (h : List Doc) (t : ℕ) (rem : ℕ) (hbound : rem + ms.length ≤ 2 ^ d)
    (N : BitVec d) (cache : List ((BitVec d × Doc) × Bool))
    (hfresh : ∀ i < rem + ms.length, ∀ doc : Doc, cache.lookup (N + BitVec.ofNat d i, doc) = none)
    (cont : List (Email Doc Addr) → BitVec d → List ((BitVec d × Doc) × Bool) → PMF Bool)
    (idealCont : List (Email Doc Addr) → BitVec d → PMF Bool)
    (hcont : ∀ mails cache',
      (∀ j < rem, ∀ doc : Doc,
        cache'.lookup ((N + BitVec.ofNat d ms.length) + BitVec.ofNat d j, doc) = none) →
      cont mails (N + BitVec.ofNat d ms.length) cache' =
        idealCont mails (N + BitVec.ofNat d ms.length)) :
    (ProbOracleComp.runWith (memoize fun _ : BitVec d × Doc => PMF.uniformOfFintype Bool)
        ((multiBitReductionLoop S tag0 tag1 ms h t).run N) cache).bind
        (fun p => cont p.1.1 p.1.2 p.2) =
      (ProbComp.eval (stegoMultiBitIdealOracle (d := d) S tag0 tag1 (ms, h, t) N)).bind
        (fun p => idealCont p.1 p.2) := by
  induction ms generalizing h t N cache cont idealCont with
  | nil =>
    rw [multiBitReductionLoop_nil, eval_stegoMultiBitIdealOracle, List.length_nil,
      normalMailMultiSample_zero]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def]
    have h0 : N + BitVec.ofNat d 0 = N := by simp
    have hc := hcont [] cache (by simpa [h0] using hfresh)
    simpa [h0] using hc
  | cons m ms ih =>
    simp only [List.length_cons] at hbound hfresh hcont ⊢
    rw [multiBitReductionLoop_cons, oneBitReductionHandler_run, eval_stegoMultiBitIdealOracle,
      List.length_cons, normalMailMultiSample_succ]
    simp only [bind_assoc, pure_bind]
    rw [runWith_memoize_sample_bind, PMF.bind_bind]
    simp only [ProbComp.eval_bind, eval_normalMailSample, normalMailPMF_eq_bind_bool,
      ChannelSampler.dist_apply, ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind,
      Function.comp_def, PMF.pure_bind]
    refine congrArg ((ProbComp.eval (S h)).bind) (funext fun doc => ?_)
    have hfresh0 : cache.lookup (N, doc) = none := by
      simpa using hfresh 0 (by omega) doc
    rw [runWith_memoize_bind, runWith_memoize_query_fresh _ (N, doc) cache hfresh0,
      PMF.bind_map, PMF.bind_bind]
    have hstep : ∀ y : Bool,
        let s : Email Doc Addr := ⟨doc, if y = m then tag0 else tag1, t⟩
        (ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Bool)
          ((multiBitReductionLoop S tag0 tag1 ms (h ++ [doc]) (t + 1)).run (N + 1) >>=
            fun q => pure (s :: q.1, q.2)) (((N, doc), y) :: cache)).bind
          (fun p => cont p.1.1 p.1.2 p.2) =
        (ProbComp.eval (normalMailMultiSample S tag0 tag1 ms.length (h ++ [doc]) (t + 1))).bind
          (fun rest => idealCont (s :: rest) (N + BitVec.ofNat d (ms.length + 1))) := by
      intro y s
      rw [runWith_memoize_bind, PMF.bind_bind]
      simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
      have hrec := ih (h ++ [doc]) (t + 1) (by omega) (N + 1) (((N, doc), y) :: cache)
        (fun i hi doc' => by
          have hne : ((N + 1) + BitVec.ofNat d i, doc') ≠ (N, doc) := by
            intro heq
            have hfst := (Prod.mk.inj heq).1
            rw [bitVec_add_ofNat_succ] at hfst
            exact bitVec_add_ofNat_ne_self (by omega) (by omega) N hfst
          have hbeq : (((N + 1) + BitVec.ofNat d i, doc') == (N, doc)) = false :=
            beq_false_of_ne hne
          change (match ((N + 1) + BitVec.ofNat d i, doc') == (N, doc) with
            | true => some y
            | false => cache.lookup ((N + 1) + BitVec.ofNat d i, doc')) = none
          rw [hbeq, bitVec_add_ofNat_succ]
          exact hfresh (i + 1) (by omega) doc')
        (fun rest N' cache' => cont (s :: rest) N' cache')
        (fun rest N' => idealCont (s :: rest) N')
        (fun rest cache' hrem => by
          rw [bitVec_add_ofNat_succ] at hrem ⊢
          exact hcont (s :: rest) cache' hrem)
      rw [hrec, eval_stegoMultiBitIdealOracle, PMF.bind_map]
      congr 1
      funext rest
      rw [Function.comp_def, bitVec_add_ofNat_succ]
    have hbind := congrArg ((PMF.uniformOfFintype Bool).bind) (funext hstep)
    refine hbind.trans ?_
    refine (PMF.uniformOfFintype_bind_equiv (equiv_decide_eq m).symm _).symm.trans ?_
    refine congrArg ((PMF.uniformOfFintype Bool).bind) (funext fun y => ?_)
    cases y <;> cases m <;> rfl

private theorem runWith_memoize_multiBitReduction {d : ℕ} {Doc Addr : Type} [DecidableEq Doc]
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr)
    {G : StegoMultiBitAdversary Doc Addr} {l : ℕ} (hl : IsBitBounded G l) (hld : l ≤ 2 ^ d)
    (N : BitVec d) (cache : List ((BitVec d × Doc) × Bool))
    (hfresh : ∀ i < l, ∀ doc : Doc, cache.lookup (N + BitVec.ofNat d i, doc) = none) :
    (ProbOracleComp.runWith (memoize fun _ : BitVec d × Doc => PMF.uniformOfFintype Bool)
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (multiBitReductionHandler S tag0 tag1)) G).run N) cache).map (fun x => x.1.1) =
      (ProbOracleComp.runWith
        (fun qry state => ProbComp.eval (stegoMultiBitIdealOracle (d := d) S tag0 tag1 qry state))
        G N).map Prod.fst := by
  induction hl generalizing N cache with
  | pure b n =>
    simp [ProbOracleComp.runWith_pure]
  | liftBind qry cont rem hcont ih =>
    rcases qry with n | ⟨ms, h, t⟩
    · simp only [Sum.elim_inl, Nat.add_zero] at hld hfresh ⊢
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      simp only [OracleComp.sumHandler, StateT.run, StateT.lift,
        ← ProbOracleComp.sample_unifFin, bind_assoc, pure_bind]
      rw [runWith_memoize_sample_bind, ProbComp.eval_unifFin, PMF.map_bind,
        ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin, PMF.map_bind]
      refine congrArg ((PMF.uniformOfFintype (Fin (n + 1))).bind) (funext fun i => ?_)
      exact ih i hld N cache hfresh
    · simp only [Sum.elim_inr] at hld hfresh ⊢
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      simp only [OracleComp.sumHandler]
      rw [multiBitReductionHandler_run, runWith_memoize_bind, PMF.map_bind,
        show (OracleComp.query (Sum.inr (ms, h, t)) : ProbOracleComp _ _) =
          ProbOracleComp.query (ms, h, t) from rfl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      let H := OracleComp.sumHandler
        (m := StateT (BitVec d) (ProbOracleComp (fun _ : BitVec d × Doc => Bool)))
        (fun n => StateT.lift
          (ProbOracleComp.sample (spec := fun _ : BitVec d × Doc => Bool) (ProbComp.unifFin n)))
        (multiBitReductionHandler (d := d) S tag0 tag1)
      exact runWith_memoize_multiBitLoop S tag0 tag1 ms h t rem hld N cache hfresh
        (fun mails N' cache' =>
          (ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Bool)
            ((OracleComp.interpret H (cont mails)).run N') cache').map (fun x => x.1.1))
        (fun mails N' =>
          (ProbOracleComp.runWith
            (fun qry state =>
              ProbComp.eval (stegoMultiBitIdealOracle (d := d) S tag0 tag1 qry state))
            (cont mails) N').map Prod.fst)
        (fun mails cache' hrem =>
          ih mails (by omega) (N + BitVec.ofNat d ms.length) cache' hrem)

/-- Ideal-world equality for `multiBitReduction` when total hidden bits `l ≤ 2 ^ d`. -/
theorem eval_idealExperiment_multiBitReduction {d : ℕ} {Doc Addr : Type}
    [Fintype Doc] [DecidableEq Doc] (S : ChannelSampler Doc) (tag0 tag1 : List Addr)
    (N₀ : BitVec d) {G : StegoMultiBitAdversary Doc Addr} {l : ℕ}
    (hl : IsBitBounded G l) (hld : l ≤ 2 ^ d) :
    ProbComp.eval (PRF.idealExperiment (multiBitReduction S tag0 tag1 N₀ G)) =
      ProbComp.eval (stegoMultiBitIdealExperiment (d := d) S tag0 tag1 N₀ G) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, multiBitReduction_eq_map_interpret,
    ProbOracleComp.runWith_map, PMF.map_comp, eval_stegoMultiBitIdealExperiment]
  exact runWith_memoize_multiBitReduction S tag0 tag1 hl hld N₀ [] (fun _ _ _ => rfl)

/-- Multi-bit advantage equality: `Adv^{prf}_F(A) = Adv^{SS}_{𝒮, 𝒞}(G)` whenever `l ≤ 2 ^ d`. -/
theorem advantage_multiBitReduction_eq {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) {G : StegoMultiBitAdversary Doc Addr} {l : ℕ}
    (hl : IsBitBounded G l) (hld : l ≤ 2 ^ d) :
    PRF.advantage F (multiBitReduction S tag0 tag1 N₀ G) =
      stegoMultiBitAdvantage S F tag0 tag1 N₀ G := by
  rw [PRF.advantage, stegoMultiBitAdvantage_eq_game, eval_realExperiment_multiBitReduction,
    eval_idealExperiment_multiBitReduction S tag0 tag1 N₀ hl hld]

/-- Generic multi-bit security bound: `InSec^{SS}(t, q, l) ≤ InSec^{prf}_F(t + l * (1 + c), l)`
whenever `S` is `c`-step-bounded and `l ≤ 2 ^ d`. -/
theorem multiBit_twoTag_insec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c)
    (F : Key → BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    (t q l : ℕ) (hld : l ≤ 2 ^ d) :
    stegoMultiBitInSec S F tag0 tag1 N₀ t q l ≤ prfInSec F (t + l * (1 + c)) l := by
  refine stegoMultiBitInSec_le S F tag0 tag1 N₀ fun G htG _ hlG => ?_
  rw [← advantage_multiBitReduction_eq S F tag0 tag1 N₀ hlG hld]
  exact advantage_le_prfInSec F (isStepBounded_multiBitReduction hS tag0 tag1 N₀ htG hlG)
    (isQueryBounded_multiBitReduction S tag0 tag1 N₀ hlG)

/-- Protocol 1 (`𝒮`) multi-bit insecurity bound:
`InSec^{SS}_{𝒮, 𝒞}(t, q, l) ≤ InSec^{prf}_F(t + l * (1 + c), l)` for `l ≤ 2 ^ d`. -/
theorem proto1_multiBit_insec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c)
    (F : Key → BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N₀ : BitVec d)
    (t q l : ℕ) (hld : l ≤ 2 ^ d) :
    proto1MultiBitInSec S F addr1 addr2 N₀ t q l ≤ prfInSec F (t + l * (1 + c)) l :=
  multiBit_twoTag_insec_le hS F (proto1Addr0 addr1) (proto1Addr1 addr2) N₀ t q l hld

/-- Protocol 2 (`𝒮'`) multi-bit insecurity bound:
`InSec^{SS}_{𝒮', 𝒞}(t, q, l) ≤ InSec^{prf}_F(t + l * (1 + c), l)` for `l ≤ 2 ^ d`. -/
theorem proto2_multiBit_insec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] [Fintype Doc] [DecidableEq Doc]
    {S : ChannelSampler Doc} {c : ℕ} (hS : S.IsStepBounded c)
    (F : Key → BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N₀ : BitVec d)
    (t q l : ℕ) (hld : l ≤ 2 ^ d) :
    proto2MultiBitInSec S F addr1 addr2 N₀ t q l ≤ prfInSec F (t + l * (1 + c)) l :=
  multiBit_twoTag_insec_le hS F (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) N₀ t q l hld

end Papers.arxiv_1506_04502
