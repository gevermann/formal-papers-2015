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

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Mathlib.Data.FinEnum
import CslibFrontier.Probability.PMF.Uniform

/-!
# Core Definitions for "Steganography and Broadcasting" (`arXiv:1506.04502`)

This module defines the communication channel, email records, steganographic protocols 1 (`𝒮`) and
2 (`𝒮'`), security games (`ST` vs. `CT`), pseudorandom-function insecurity, and PRF reductions from
Sections 3 and 4 of Fabrice P. Tachago, Stephane G. R. Ekodeck, and Rene Ndoundam,
*Steganography and Broadcasting* (`arXiv:1506.04502`, `main.tex`).

## Main definitions

* `Papers.arxiv_1506_04502.Email`: an email triplet `(d, adr, t)` with primitives
  `extractDocument` and `extractAddresses` (`main.tex:261, 303`).
* `Papers.arxiv_1506_04502.Channel`, `ChannelSampler`: history-dependent document distribution
  `𝒟_h` and finite-coin probabilistic sampling procedure `𝐒` (`main.tex:258, 267`).
* `Papers.arxiv_1506_04502.uniformPairPMF`, `normalMailPMF`, `normalMailMultiPMF`: uniform
  distribution on a pair of address arrays and normal email distributions (`main.tex:261-262, 279`).
* `Papers.arxiv_1506_04502.proto1EmbedOneBit`, `proto1ExtractOneBit`, `proto1Embed`,
  `proto1Extract`: Steganographic Protocol 1 (`𝒮`, §4.1, `main.tex:312-346, 405-438`).
* `Papers.arxiv_1506_04502.proto2EmbedOneBit`, `proto2ExtractOneBit`, `proto2EmbedMultiBits`,
  `proto2ExtractMultiBits`: Steganographic Protocol 2 (`𝒮'`, §4.2, `main.tex:452-486, 497-529`).
* `Papers.arxiv_1506_04502.stegoOneBitAdvantage`, `stegoOneBitInSec`, `stegoMultiBitAdvantage`,
  `stegoMultiBitInSec`, `prfInSec`: passive steganography advantage and insecurity built directly on
  `Cslib.Crypto.Game` and `Cslib.Crypto.PRF` (`main.tex:275-299`).
* `Papers.arxiv_1506_04502.oneBitReduction`, `multiBitReduction`: the PRF distinguishers `A`
  simulating `EmbedOneBit` and `Embed` from Theorem 1 (`main.tex:381-386`).
-/

public section

namespace Papers.arxiv_1506_04502

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Emails, channels, and normal mail distributions (§3.1, §4) -/

/-- An email triplet `(d, adr, t)` (`main.tex:261`), consisting of a document `d ∈ Σ`, an array of
destination email addresses `adr ∈ 𝔸`, and a sent date `t`. -/
@[ext]
structure Email (Doc Addr : Type*) where
  /-- The document payload `d ∈ Σ`. -/
  doc : Doc
  /-- The array of destination email addresses `adr ∈ 𝔸`. -/
  addrs : List Addr
  /-- The sent date `t` of the message. -/
  sentDate : ℕ
  deriving DecidableEq

/-- Primitive `extractDocument` (`main.tex:303`): returns the document contained in an email. -/
abbrev extractDocument {Doc Addr : Type*} (s : Email Doc Addr) : Doc := s.doc

/-- Primitive `extractAddresses` (`main.tex:303`): returns the array of destination addresses
contained in an email. -/
abbrev extractAddresses {Doc Addr : Type*} (s : Email Doc Addr) : List Addr := s.addrs

/-- A communication channel `𝒞` (`main.tex:258`): takes a history `h ∈ Σ*` of sent documents and
produces a probability distribution `𝒟_h` on documents. -/
abbrev Channel (Doc : Type*) := List Doc → PMF Doc

/-- A concrete probabilistic sampling algorithm `𝐒` for a channel (`main.tex:267, 316`), drawing a
document from `ProbComp Doc` given history `h ∈ Σ*`. -/
abbrev ChannelSampler (Doc : Type) := List Doc → ProbComp Doc

/-- The channel distribution `𝒟_h` induced by a probabilistic channel sampler `S`. -/
noncomputable def ChannelSampler.dist {Doc : Type} (S : ChannelSampler Doc) : Channel Doc :=
  fun h => ProbComp.eval (S h)

/-- Evaluating the induced channel at history `h` equals `ProbComp.eval (S h)`. -/
theorem ChannelSampler.dist_apply {Doc : Type} (S : ChannelSampler Doc) (h : List Doc) :
    S.dist h = ProbComp.eval (S h) := by
  rw [ChannelSampler.dist]

/-- A channel sampler `S` is `c`-step-bounded when every draw `S h` uses at most `c` primitive
sampling operations, uniformly over all histories `h`. -/
def ChannelSampler.IsStepBounded {Doc : Type} (S : ChannelSampler Doc) (c : ℕ) : Prop :=
  ∀ h, OracleComp.IsQueryBounded (S h) c

/-- Extracting the query-count bound of a `c`-step-bounded channel sampler at history `h`. -/
theorem ChannelSampler.IsStepBounded.queryBounded {Doc : Type} {S : ChannelSampler Doc} {c : ℕ}
    (hS : S.IsStepBounded c) (h : List Doc) : OracleComp.IsQueryBounded (S h) c :=
  hS h

/-- Constructing a `ChannelSampler.IsStepBounded` witness from a pointwise query bound. -/
theorem ChannelSampler.isStepBounded_of {Doc : Type} {S : ChannelSampler Doc} {c : ℕ}
    (hS : ∀ h, OracleComp.IsQueryBounded (S h) c) : S.IsStepBounded c :=
  hS

/-- Uniform distribution on the two-element set `{tag0, tag1}` of address arrays (`main.tex:310,
449`). When `tag0 ≠ tag1`, this equals `PMF.uniformOfFinset {tag0, tag1}`. -/
noncomputable def uniformPairPMF {α : Type*} (tag0 tag1 : α) : PMF α :=
  (PMF.uniformOfFintype Bool).map fun b => if b then tag0 else tag1

/-- Mapping a function over `uniformPairPMF` maps the fair-coin selector. -/
theorem uniformPairPMF_map {α β : Type*} (tag0 tag1 : α) (g : α → β) :
    (uniformPairPMF tag0 tag1).map g =
      (PMF.uniformOfFintype Bool).map fun b => g (if b then tag0 else tag1) := by
  rw [uniformPairPMF, PMF.map_comp]
  rfl

/-- Binding over `uniformPairPMF` binds over a fair Boolean coin. -/
theorem uniformPairPMF_bind {α β : Type*} (tag0 tag1 : α) (g : α → PMF β) :
    (uniformPairPMF tag0 tag1).bind g =
      (PMF.uniformOfFintype Bool).bind fun b => g (if b then tag0 else tag1) := by
  rw [uniformPairPMF, PMF.bind_map]
  rfl

/-- When `tag0 ≠ tag1`, `uniformPairPMF tag0 tag1` assigns probability `1 / 2` to `tag0` and
`tag1`, and `0` elsewhere. -/
theorem uniformPairPMF_apply {α : Type*} [DecidableEq α] {tag0 tag1 : α} (htag : tag0 ≠ tag1)
    (a : α) :
    uniformPairPMF tag0 tag1 a = if a = tag0 ∨ a = tag1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformPairPMF, PMF.map_apply, tsum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Bool.false_eq_true,
    ↓reduceIte]
  by_cases h0 : a = tag0
  · subst h0
    simp [htag]
  · by_cases h1 : a = tag1
    · subst h1
      simp [htag.symm]
    · simp [h0, h1]

/-- Finite-coin sampler drawing uniformly from `{tag0, tag1}`. -/
noncomputable def uniformPairSample {α : Type} (tag0 tag1 : α) : ProbComp α :=
  (fun b => if b then tag0 else tag1) <$> ProbComp.uniform Bool

/-- Evaluating `uniformPairSample` produces `uniformPairPMF`. -/
@[simp] theorem eval_uniformPairSample {α : Type} (tag0 tag1 : α) :
    ProbComp.eval (uniformPairSample tag0 tag1) = uniformPairPMF tag0 tag1 := by
  simp [uniformPairSample, uniformPairPMF]

/-- Distribution of a normal email `(d, adr, t)` given channel `C`, address pair `{tag0, tag1}`,
history `h`, and sent date `t` (`main.tex:262`): `d ~ C h` and `adr ~ uniformPairPMF tag0 tag1`
independently. -/
noncomputable def normalMailPMF {Doc Addr : Type*} (C : Channel Doc)
    (tag0 tag1 : List Addr) (h : List Doc) (t : ℕ) : PMF (Email Doc Addr) :=
  (C h).bind fun doc =>
    (uniformPairPMF tag0 tag1).map fun addrs => ⟨doc, addrs, t⟩

/-- Characterization of `normalMailPMF` via an independent document draw and address-pair draw. -/
theorem normalMailPMF_eq_bind {Doc Addr : Type*} (C : Channel Doc) (tag0 tag1 : List Addr)
    (h : List Doc) (t : ℕ) :
    normalMailPMF C tag0 tag1 h t =
      (C h).bind fun doc => (uniformPairPMF tag0 tag1).map fun addrs => ⟨doc, addrs, t⟩ := by
  rw [normalMailPMF]

/-- Characterization of `normalMailPMF` using a fair coin to choose between `tag0` and `tag1`. -/
theorem normalMailPMF_eq_bind_bool {Doc Addr : Type*} (C : Channel Doc) (tag0 tag1 : List Addr)
    (h : List Doc) (t : ℕ) :
    normalMailPMF C tag0 tag1 h t =
      (C h).bind fun doc =>
        (PMF.uniformOfFintype Bool).map fun b => ⟨doc, if b then tag0 else tag1, t⟩ := by
  rw [normalMailPMF]
  refine congrArg ((C h).bind) (funext fun doc => ?_)
  exact uniformPairPMF_map tag0 tag1 fun addrs => Email.mk doc addrs t

/-- Finite-coin sampler for a normal email `(d, adr, t)` using channel sampler `S`. -/
noncomputable def normalMailSample {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (h : List Doc) (t : ℕ) : ProbComp (Email Doc Addr) := do
  let doc ← S h
  let addrs ← uniformPairSample tag0 tag1
  pure ⟨doc, addrs, t⟩

/-- Evaluating `normalMailSample` yields `normalMailPMF` for `S.dist`. -/
@[simp] theorem eval_normalMailSample {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (h : List Doc) (t : ℕ) :
    ProbComp.eval (normalMailSample S tag0 tag1 h t) = normalMailPMF S.dist tag0 tag1 h t := by
  simp only [normalMailSample, normalMailPMF, ChannelSampler.dist, ProbComp.eval_bind,
    eval_uniformPairSample, ProbComp.eval_pure, PMF.map, Function.comp_def]

/-- Distribution of a sequence of `n` normal emails starting from history `h` and sent date `t`
(`main.tex:279`): for `1 ≤ i ≤ n`, `dᵢ ~ C (h ++ [d₁, ..., dᵢ₋₁])`, `adrᵢ ~ 𝒜`, and `tᵢ = t + i`.
-/
noncomputable def normalMailMultiPMF {Doc Addr : Type*} (C : Channel Doc)
    (tag0 tag1 : List Addr) : ℕ → List Doc → ℕ → PMF (List (Email Doc Addr))
  | 0, _, _ => PMF.pure []
  | n + 1, h, t =>
    (normalMailPMF C tag0 tag1 h t).bind fun s =>
      (normalMailMultiPMF C tag0 tag1 n (h ++ [s.doc]) (t + 1)).map (s :: ·)

/-- Zero normal emails is the pure empty list. -/
@[simp] theorem normalMailMultiPMF_zero {Doc Addr : Type*} (C : Channel Doc)
    (tag0 tag1 : List Addr) (h : List Doc) (t : ℕ) :
    normalMailMultiPMF C tag0 tag1 0 h t = PMF.pure [] := by
  rw [normalMailMultiPMF]

/-- Recursive step of `normalMailMultiPMF`. -/
@[simp] theorem normalMailMultiPMF_succ {Doc Addr : Type*} (C : Channel Doc)
    (tag0 tag1 : List Addr) (n : ℕ) (h : List Doc) (t : ℕ) :
    normalMailMultiPMF C tag0 tag1 (n + 1) h t =
      (normalMailPMF C tag0 tag1 h t).bind fun s =>
        (normalMailMultiPMF C tag0 tag1 n (h ++ [s.doc]) (t + 1)).map (s :: ·) := by
  rw [normalMailMultiPMF]

/-- Finite-coin sampler for a sequence of `n` normal emails (`main.tex:279`). -/
noncomputable def normalMailMultiSample {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) : ℕ → List Doc → ℕ → ProbComp (List (Email Doc Addr))
  | 0, _, _ => pure []
  | n + 1, h, t => do
    let s ← normalMailSample S tag0 tag1 h t
    let rest ← normalMailMultiSample S tag0 tag1 n (h ++ [s.doc]) (t + 1)
    pure (s :: rest)

/-- Zero-length normal-email sampler returns `pure []`. -/
@[simp] theorem normalMailMultiSample_zero {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (h : List Doc) (t : ℕ) :
    normalMailMultiSample S tag0 tag1 0 h t = pure [] := by
  rw [normalMailMultiSample]

/-- Recursive step of `normalMailMultiSample`. -/
@[simp] theorem normalMailMultiSample_succ {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (n : ℕ) (h : List Doc) (t : ℕ) :
    normalMailMultiSample S tag0 tag1 (n + 1) h t = (do
      let s ← normalMailSample S tag0 tag1 h t
      let rest ← normalMailMultiSample S tag0 tag1 n (h ++ [s.doc]) (t + 1)
      pure (s :: rest)) := by
  rw [normalMailMultiSample]

/-- Evaluating `normalMailMultiSample` yields `normalMailMultiPMF` for `S.dist`. -/
@[simp] theorem eval_normalMailMultiSample {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (n : ℕ) (h : List Doc) (t : ℕ) :
    ProbComp.eval (normalMailMultiSample S tag0 tag1 n h t) =
      normalMailMultiPMF S.dist tag0 tag1 n h t := by
  induction n generalizing h t with
  | zero => simp
  | succ n ih =>
    simp only [normalMailMultiSample_succ, normalMailMultiPMF_succ, ProbComp.eval_bind,
      eval_normalMailSample, ih, ProbComp.eval_pure, PMF.map, Function.comp_def]

/-! ### Generic two-tag steganographic algorithms -/

/-- Deterministic-given-document one-bit embedding step parameterized by two address arrays `tag0`
(selected when `f (N, doc) = m`) and `tag1` (selected otherwise). -/
def twoTagEmbedOneBitWith {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    Email Doc Addr :=
  ⟨doc, if f (N, doc) = m then tag0 else tag1, t⟩

/-- Document field of `twoTagEmbedOneBitWith`. -/
@[simp] theorem twoTagEmbedOneBitWith_doc {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    (twoTagEmbedOneBitWith f tag0 tag1 m N t doc).doc = doc := by
  rw [twoTagEmbedOneBitWith]

/-- Address-array field of `twoTagEmbedOneBitWith`. -/
@[simp] theorem twoTagEmbedOneBitWith_addrs {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    (twoTagEmbedOneBitWith f tag0 tag1 m N t doc).addrs =
      if f (N, doc) = m then tag0 else tag1 := by
  rw [twoTagEmbedOneBitWith]

/-- Sent-date field of `twoTagEmbedOneBitWith`. -/
@[simp] theorem twoTagEmbedOneBitWith_sentDate {d : ℕ} {Doc Addr : Type*}
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (t : ℕ)
    (doc : Doc) :
    (twoTagEmbedOneBitWith f tag0 tag1 m N t doc).sentDate = t := by
  rw [twoTagEmbedOneBitWith]

/-- Constructor form of `twoTagEmbedOneBitWith`. -/
theorem twoTagEmbedOneBitWith_eq_mk {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    twoTagEmbedOneBitWith f tag0 tag1 m N t doc =
      ⟨doc, if f (N, doc) = m then tag0 else tag1, t⟩ := by
  rw [twoTagEmbedOneBitWith]

/-- PMF-level one-bit embedding for an arbitrary channel `C` (`main.tex:312, 452`). -/
noncomputable def twoTagEmbedOneBitPMF {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : PMF (Email Doc Addr) :=
  (C h).map (twoTagEmbedOneBitWith f tag0 tag1 m N t)

/-- Mapping over `twoTagEmbedOneBitPMF` composes with `twoTagEmbedOneBitWith`. -/
theorem twoTagEmbedOneBitPMF_map {d : ℕ} {Doc Addr β : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (h : List Doc)
    (t : ℕ) (g : Email Doc Addr → β) :
    (twoTagEmbedOneBitPMF C f tag0 tag1 m N h t).map g =
      (C h).map (g ∘ twoTagEmbedOneBitWith f tag0 tag1 m N t) := by
  rw [twoTagEmbedOneBitPMF, PMF.map_comp]

/-- `twoTagEmbedOneBitPMF` expressed as a `PMF.bind` over the channel `C h`. -/
theorem twoTagEmbedOneBitPMF_eq_bind {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (h : List Doc)
    (t : ℕ) :
    twoTagEmbedOneBitPMF C f tag0 tag1 m N h t =
      (C h).bind fun doc => PMF.pure (twoTagEmbedOneBitWith f tag0 tag1 m N t doc) := by
  rw [twoTagEmbedOneBitPMF, PMF.map]
  rfl

/-- Support characterization of `twoTagEmbedOneBitPMF`. -/
theorem mem_support_twoTagEmbedOneBitPMF_iff {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (h : List Doc)
    (t : ℕ) (s : Email Doc Addr) :
    s ∈ (twoTagEmbedOneBitPMF C f tag0 tag1 m N h t).support ↔
      ∃ doc ∈ (C h).support, twoTagEmbedOneBitWith f tag0 tag1 m N t doc = s := by
  rw [twoTagEmbedOneBitPMF, PMF.mem_support_map_iff]

/-- `ProbComp`-level one-bit embedding for a channel sampler `S` (`main.tex:312, 452`). -/
def twoTagEmbedOneBit {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : ProbComp (Email Doc Addr) :=
  twoTagEmbedOneBitWith f tag0 tag1 m N t <$> S h

/-- `twoTagEmbedOneBit` maps `twoTagEmbedOneBitWith` over `S h`. -/
theorem twoTagEmbedOneBit_eq_map {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) :
    twoTagEmbedOneBit S f tag0 tag1 m N h t =
      twoTagEmbedOneBitWith f tag0 tag1 m N t <$> S h := by
  rw [twoTagEmbedOneBit]

/-- Evaluating `twoTagEmbedOneBit` yields `twoTagEmbedOneBitPMF` for `S.dist`. -/
@[simp] theorem eval_twoTagEmbedOneBit {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) :
    ProbComp.eval (twoTagEmbedOneBit S f tag0 tag1 m N h t) =
      twoTagEmbedOneBitPMF S.dist f tag0 tag1 m N h t := by
  simp [twoTagEmbedOneBit, twoTagEmbedOneBitPMF, ChannelSampler.dist]

/-- Deterministic one-bit extraction parameterized by the complement address array `tag1`
(`main.tex:331, 471`). -/
def twoTagExtractOneBit {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) (N : BitVec d) (s : Email Doc Addr) : Bool :=
  let m := f (N, extractDocument s)
  if extractAddresses s = tag1 then !m else m

/-- Explicit branch formula for `twoTagExtractOneBit`. -/
theorem twoTagExtractOneBit_eq_ite {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) (N : BitVec d) (s : Email Doc Addr) :
    twoTagExtractOneBit f tag1 N s =
      if s.addrs = tag1 then !f (N, s.doc) else f (N, s.doc) := by
  rw [twoTagExtractOneBit]

/-- Deterministic-given-document-stream multi-bit embedding: embeds `ms` using documents `docs`,
incrementing counter `N` and sent date `t` on each bit (`main.tex:405, 497`). -/
def twoTagEmbedWith {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) : List Bool → BitVec d → ℕ → List Doc → List (Email Doc Addr)
  | [], _, _, _ => []
  | _, _, _, [] => []
  | m :: ms, N, t, doc :: docs =>
    twoTagEmbedOneBitWith f tag0 tag1 m N t doc ::
      twoTagEmbedWith f tag0 tag1 ms (N + 1) (t + 1) docs

/-- Empty message embeds to the empty list. -/
@[simp] theorem twoTagEmbedWith_nil {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N : BitVec d) (t : ℕ) (docs : List Doc) :
    twoTagEmbedWith f tag0 tag1 [] N t docs = [] := by
  rw [twoTagEmbedWith]

/-- Empty document stream embeds to the empty list. -/
@[simp] theorem twoTagEmbedWith_nil_docs {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (ms : List Bool) (N : BitVec d) (t : ℕ) :
    twoTagEmbedWith f tag0 tag1 ms N t [] = [] := by
  cases ms <;> rfl

/-- Cons step of `twoTagEmbedWith`. -/
@[simp] theorem twoTagEmbedWith_cons {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (m : Bool) (ms : List Bool) (N : BitVec d) (t : ℕ) (doc : Doc)
    (docs : List Doc) :
    twoTagEmbedWith f tag0 tag1 (m :: ms) N t (doc :: docs) =
      twoTagEmbedOneBitWith f tag0 tag1 m N t doc ::
        twoTagEmbedWith f tag0 tag1 ms (N + 1) (t + 1) docs := by
  rw [twoTagEmbedWith]

/-- PMF-level multi-bit embedding for an arbitrary channel `C` (`main.tex:405, 497`). -/
noncomputable def twoTagEmbedPMF {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) :
    List Bool → BitVec d → List Doc → ℕ → PMF (List (Email Doc Addr))
  | [], _, _, _ => PMF.pure []
  | m :: ms, N, h, t =>
    (twoTagEmbedOneBitPMF C f tag0 tag1 m N h t).bind fun s =>
      (twoTagEmbedPMF C f tag0 tag1 ms (N + 1) (h ++ [extractDocument s]) (t + 1)).map (s :: ·)

/-- Empty message embeds to `PMF.pure []`. -/
@[simp] theorem twoTagEmbedPMF_nil {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (N : BitVec d) (h : List Doc) (t : ℕ) :
    twoTagEmbedPMF C f tag0 tag1 [] N h t = PMF.pure [] := by
  rw [twoTagEmbedPMF]

/-- Cons step of `twoTagEmbedPMF`. -/
@[simp] theorem twoTagEmbedPMF_cons {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (ms : List Bool)
    (N : BitVec d) (h : List Doc) (t : ℕ) :
    twoTagEmbedPMF C f tag0 tag1 (m :: ms) N h t =
      (twoTagEmbedOneBitPMF C f tag0 tag1 m N h t).bind fun s =>
        (twoTagEmbedPMF C f tag0 tag1 ms (N + 1) (h ++ [extractDocument s]) (t + 1)).map
          (s :: ·) := by
  rw [twoTagEmbedPMF]

/-- `ProbComp`-level multi-bit embedding for a channel sampler `S` (`main.tex:405, 497`). -/
def twoTagEmbed {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) :
    List Bool → BitVec d → List Doc → ℕ → ProbComp (List (Email Doc Addr))
  | [], _, _, _ => pure []
  | m :: ms, N, h, t => do
    let s ← twoTagEmbedOneBit S f tag0 tag1 m N h t
    let rest ← twoTagEmbed S f tag0 tag1 ms (N + 1) (h ++ [extractDocument s]) (t + 1)
    pure (s :: rest)

/-- Empty message `ProbComp` embedding returns `pure []`. -/
@[simp] theorem twoTagEmbed_nil {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (N : BitVec d) (h : List Doc) (t : ℕ) :
    twoTagEmbed S f tag0 tag1 [] N h t = pure [] := by
  rw [twoTagEmbed]

/-- Cons step of `twoTagEmbed`. -/
@[simp] theorem twoTagEmbed_cons {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (ms : List Bool)
    (N : BitVec d) (h : List Doc) (t : ℕ) :
    twoTagEmbed S f tag0 tag1 (m :: ms) N h t = (do
      let s ← twoTagEmbedOneBit S f tag0 tag1 m N h t
      let rest ← twoTagEmbed S f tag0 tag1 ms (N + 1) (h ++ [extractDocument s]) (t + 1)
      pure (s :: rest)) := by
  rw [twoTagEmbed]

/-- Evaluating `twoTagEmbed` yields `twoTagEmbedPMF` for `S.dist`. -/
@[simp] theorem eval_twoTagEmbed {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (ms : List Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) :
    ProbComp.eval (twoTagEmbed S f tag0 tag1 ms N h t) =
      twoTagEmbedPMF S.dist f tag0 tag1 ms N h t := by
  induction ms generalizing N h t with
  | nil => simp
  | cons m ms ih =>
    simp only [twoTagEmbed_cons, twoTagEmbedPMF_cons, ProbComp.eval_bind, eval_twoTagEmbedOneBit,
      ih, ProbComp.eval_pure, PMF.map, Function.comp_def]

/-- Deterministic multi-bit extraction loop incrementing `N` for each email in `mails`
(`main.tex:429-433, 520-524`). -/
def twoTagExtractLoop {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) :
    BitVec d → List (Email Doc Addr) → List Bool
  | _, [] => []
  | N, s :: ss => twoTagExtractOneBit f tag1 N s :: twoTagExtractLoop f tag1 (N + 1) ss

/-- Extraction from the empty mail list returns `[]`. -/
@[simp] theorem twoTagExtractLoop_nil {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) (N : BitVec d) :
    twoTagExtractLoop f tag1 N [] = [] := by
  rw [twoTagExtractLoop]

/-- Cons step of `twoTagExtractLoop`. -/
@[simp] theorem twoTagExtractLoop_cons {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) (N : BitVec d) (s : Email Doc Addr)
    (ss : List (Email Doc Addr)) :
    twoTagExtractLoop f tag1 N (s :: ss) =
      twoTagExtractOneBit f tag1 N s :: twoTagExtractLoop f tag1 (N + 1) ss := by
  rw [twoTagExtractLoop]

/-- Emails delivered to mailbox `a` from a sent email sequence `mails`, preserving sending order
(`main.tex:440, 450`). -/
def mailboxMails {Doc Addr : Type*} [DecidableEq Addr] (a : Addr)
    (mails : List (Email Doc Addr)) : List (Email Doc Addr) :=
  mails.filter fun s => decide (a ∈ extractAddresses s)

/-- Filter characterization of `mailboxMails`. -/
theorem mailboxMails_eq_filter {Doc Addr : Type*} [DecidableEq Addr] (a : Addr)
    (mails : List (Email Doc Addr)) :
    mailboxMails a mails = mails.filter fun s => decide (a ∈ s.addrs) := by
  rw [mailboxMails]

/-- Merges two email sequences sorted in ascending order of sent date (`main.tex:428`). -/
def mergeByDate {Doc Addr : Type*} (s₁ s₂ : List (Email Doc Addr)) :
    List (Email Doc Addr) :=
  List.merge s₁ s₂ fun a b => decide (a.sentDate ≤ b.sentDate)

/-- Merging an empty left list returns the right list. -/
@[simp] theorem mergeByDate_nil_left {Doc Addr : Type*} (s₂ : List (Email Doc Addr)) :
    mergeByDate [] s₂ = s₂ := by
  simp [mergeByDate]

/-- Merging an empty right list returns the left list. -/
@[simp] theorem mergeByDate_nil_right {Doc Addr : Type*} (s₁ : List (Email Doc Addr)) :
    mergeByDate s₁ [] = s₁ := by
  simp [mergeByDate]

/-- Cons-cons equation for `mergeByDate`. -/
theorem mergeByDate_cons_cons {Doc Addr : Type*} (x y : Email Doc Addr)
    (xs ys : List (Email Doc Addr)) :
    mergeByDate (x :: xs) (y :: ys) =
      if x.sentDate ≤ y.sentDate then x :: mergeByDate xs (y :: ys)
      else y :: mergeByDate (x :: xs) ys := by
  rw [mergeByDate, List.cons_merge_cons]
  by_cases h : x.sentDate ≤ y.sentDate <;> simp [mergeByDate, h]

/-- Merging preserves total list length. -/
@[simp] theorem mergeByDate_length {Doc Addr : Type*} (s₁ s₂ : List (Email Doc Addr)) :
    (mergeByDate s₁ s₂).length = s₁.length + s₂.length := by
  simp [mergeByDate]

/-- `mergeByDate` equals `List.merge` with ascending sent-date comparison. -/
theorem mergeByDate_eq_listMerge {Doc Addr : Type*} (s₁ s₂ : List (Email Doc Addr)) :
    mergeByDate s₁ s₂ = List.merge s₁ s₂ (fun a b => decide (a.sentDate ≤ b.sentDate)) := by
  rw [mergeByDate]

/-! ### Steganographic Protocol 1 (`𝒮`, §4.1, `main.tex:307-445`) -/

/-- First address array `<address1>` of Protocol 1 (`main.tex:310, 318`). -/
abbrev proto1Addr0 {Addr : Type*} (addr1 : Addr) : List Addr := [addr1]

/-- Second address array `<address2>` of Protocol 1 (`main.tex:310, 320`). -/
abbrev proto1Addr1 {Addr : Type*} (addr2 : Addr) : List Addr := [addr2]

/-- Uniform distribution `𝒜` on `{<address1>, <address2>}` for Protocol 1 (`main.tex:310`). -/
noncomputable abbrev proto1AddrDist {Addr : Type*} (addr1 addr2 : Addr) : PMF (List Addr) :=
  uniformPairPMF (proto1Addr0 addr1) (proto1Addr1 addr2)

/-- Normal email distribution for Protocol 1 (`main.tex:262, 310`). -/
noncomputable abbrev proto1NormalMailPMF {Doc Addr : Type*} (C : Channel Doc) (addr1 addr2 : Addr)
    (h : List Doc) (t : ℕ) : PMF (Email Doc Addr) :=
  normalMailPMF C (proto1Addr0 addr1) (proto1Addr1 addr2) h t

/-- Deterministic-given-document step of `𝒮.EmbedOneBit` (`main.tex:312-329`). -/
abbrev proto1EmbedOneBitWith {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) : Email Doc Addr :=
  twoTagEmbedOneBitWith f (proto1Addr0 addr1) (proto1Addr1 addr2) m N t doc

/-- PMF-level `𝒮.EmbedOneBit` for an arbitrary channel `C` (`main.tex:312-329`). -/
noncomputable abbrev proto1EmbedOneBitPMF {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : PMF (Email Doc Addr) :=
  twoTagEmbedOneBitPMF C f (proto1Addr0 addr1) (proto1Addr1 addr2) m N h t

/-- `ProbComp`-level `𝒮.EmbedOneBit` (`main.tex:312-329`). -/
abbrev proto1EmbedOneBit {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : ProbComp (Email Doc Addr) :=
  twoTagEmbedOneBit S f (proto1Addr0 addr1) (proto1Addr1 addr2) m N h t

/-- `𝒮.ExtractOneBit` (`main.tex:331-346`). -/
abbrev proto1ExtractOneBit {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr2 : Addr) (N : BitVec d) (s : Email Doc Addr) : Bool :=
  twoTagExtractOneBit f (proto1Addr1 addr2) N s

/-- Deterministic-given-document-stream `𝒮.Embed` (`main.tex:405-422`). -/
abbrev proto1EmbedWith {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc) :
    List (Email Doc Addr) :=
  twoTagEmbedWith f (proto1Addr0 addr1) (proto1Addr1 addr2) ms N t docs

/-- PMF-level `𝒮.Embed` for an arbitrary channel `C` (`main.tex:405-422`). -/
noncomputable abbrev proto1EmbedPMF {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (ms : List Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : PMF (List (Email Doc Addr)) :=
  twoTagEmbedPMF C f (proto1Addr0 addr1) (proto1Addr1 addr2) ms N h t

/-- `ProbComp`-level `𝒮.Embed` (`main.tex:405-422`). -/
abbrev proto1Embed {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (ms : List Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : ProbComp (List (Email Doc Addr)) :=
  twoTagEmbed S f (proto1Addr0 addr1) (proto1Addr1 addr2) ms N h t

/-- `𝒮.Extract` (`main.tex:424-438`): merges the two date-sorted mailbox sequences `s₁` (for
`address1`) and `s₂` (for `address2`) in ascending order of sent date, then extracts each bit via
`𝒮.ExtractOneBit`. -/
def proto1Extract {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr2 : Addr) (N : BitVec d)
    (s₁ s₂ : List (Email Doc Addr)) : List Bool :=
  twoTagExtractLoop f (proto1Addr1 addr2) N (mergeByDate s₁ s₂)

/-- `proto1Extract` merges by date and runs `twoTagExtractLoop`. -/
theorem proto1Extract_eq_merge_loop {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr2 : Addr) (N : BitVec d) (s₁ s₂ : List (Email Doc Addr)) :
    proto1Extract f addr2 N s₁ s₂ =
      twoTagExtractLoop f (proto1Addr1 addr2) N (mergeByDate s₁ s₂) := by
  rw [proto1Extract]

/-! ### Steganographic Protocol 2 (`𝒮'`, §4.2, `main.tex:447-533`) -/

/-- First broadcast address array `<address1, address2>` of Protocol 2 (`main.tex:449, 458`). -/
abbrev proto2Addr0 {Addr : Type*} (addr1 addr2 : Addr) : List Addr := [addr1, addr2]

/-- Second broadcast address array `<address2, address1>` of Protocol 2 (`main.tex:449, 460`). -/
abbrev proto2Addr1 {Addr : Type*} (addr1 addr2 : Addr) : List Addr := [addr2, addr1]

/-- Uniform distribution `𝒜` on `{<address1, address2>, <address2, address1>}` for Protocol 2
(`main.tex:449`). -/
noncomputable abbrev proto2AddrDist {Addr : Type*} (addr1 addr2 : Addr) : PMF (List Addr) :=
  uniformPairPMF (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2)

/-- Normal email distribution for Protocol 2 (`main.tex:262, 449`). -/
noncomputable abbrev proto2NormalMailPMF {Doc Addr : Type*} (C : Channel Doc) (addr1 addr2 : Addr)
    (h : List Doc) (t : ℕ) : PMF (Email Doc Addr) :=
  normalMailPMF C (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) h t

/-- Deterministic-given-document step of `𝒮'.EmbedOneBit` (`main.tex:452-469`). -/
abbrev proto2EmbedOneBitWith {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) : Email Doc Addr :=
  twoTagEmbedOneBitWith f (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) m N t doc

/-- PMF-level `𝒮'.EmbedOneBit` for an arbitrary channel `C` (`main.tex:452-469`). -/
noncomputable abbrev proto2EmbedOneBitPMF {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : PMF (Email Doc Addr) :=
  twoTagEmbedOneBitPMF C f (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) m N h t

/-- `ProbComp`-level `𝒮'.EmbedOneBit` (`main.tex:452-469`). -/
abbrev proto2EmbedOneBit {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (m : Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : ProbComp (Email Doc Addr) :=
  twoTagEmbedOneBit S f (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) m N h t

/-- `𝒮'.ExtractOneBit` (`main.tex:471-486`). -/
abbrev proto2ExtractOneBit {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N : BitVec d) (s : Email Doc Addr) : Bool :=
  twoTagExtractOneBit f (proto2Addr1 addr1 addr2) N s

/-- Deterministic-given-document-stream `𝒮'.EmbedMultiBits` (`main.tex:497-514`). -/
abbrev proto2EmbedMultiBitsWith {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc) :
    List (Email Doc Addr) :=
  twoTagEmbedWith f (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) ms N t docs

/-- PMF-level `𝒮'.EmbedMultiBits` for an arbitrary channel `C` (`main.tex:497-514`). -/
noncomputable abbrev proto2EmbedMultiBitsPMF {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (ms : List Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : PMF (List (Email Doc Addr)) :=
  twoTagEmbedPMF C f (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) ms N h t

/-- `ProbComp`-level `𝒮'.EmbedMultiBits` (`main.tex:497-514`). -/
abbrev proto2EmbedMultiBits {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (ms : List Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) : ProbComp (List (Email Doc Addr)) :=
  twoTagEmbed S f (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) ms N h t

/-- `𝒮'.ExtractMultisBits` (`main.tex:516-529`): reads a single mailbox sequence directly without
merging and extracts each bit via `𝒮'.ExtractOneBit`. -/
abbrev proto2ExtractMultiBits {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N : BitVec d)
    (mails : List (Email Doc Addr)) : List Bool :=
  twoTagExtractLoop f (proto2Addr1 addr1 addr2) N mails

/-! ### Security games, insecurity, and PRF reductions (§3.3–3.4, §4.1.1, §4.2.1) -/

/-- Step-count budget for a `ProbOracleComp` adversary: total primitive random draws plus external
oracle calls is at most `t` on every execution path. -/
abbrev IsStepBounded {Query α : Type} {spec : Query → Type}
    (program : ProbOracleComp spec α) (t : ℕ) : Prop :=
  OracleComp.IsQueryBounded program t

/-- PRF insecurity `InSec^{prf}_F(t, q)` (`main.tex:296`): supremum of
`Cslib.Crypto.PRF.advantage F A` over adversaries making at most `t` total steps and at most `q`
oracle queries. -/
noncomputable def prfInSec {Key D R : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (F : Key → D → R) (t q : ℕ) : ℝ≥0 :=
  sSup { r : ℝ≥0 | ∃ A : PRF.Adversary D R,
    IsStepBounded A t ∧ A.IsQueryBounded q ∧ r = PRF.advantage F A }

/-- Any `(t, q)`-bounded PRF adversary's advantage is at most `prfInSec F t q`. -/
theorem advantage_le_prfInSec {Key D R : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (F : Key → D → R) {t q : ℕ} {A : PRF.Adversary D R}
    (ht : IsStepBounded A t) (hq : A.IsQueryBounded q) :
    PRF.advantage F A ≤ prfInSec F t q := by
  have hbdd : BddAbove { r : ℝ≥0 | ∃ B : PRF.Adversary D R,
      IsStepBounded B t ∧ B.IsQueryBounded q ∧ r = PRF.advantage F B } := by
    refine ⟨1, ?_⟩
    rintro r ⟨B, _, _, rfl⟩
    exact Game.advantage_le_one _ _
  exact le_csSup hbdd ⟨A, ht, hq, rfl⟩

/-- Upper bound criterion for `prfInSec`: if every `(t, q)`-bounded adversary has advantage at most
`b`, then `prfInSec F t q ≤ b`. -/
theorem prfInSec_le {Key D R : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (F : Key → D → R) {t q : ℕ} {b : ℝ≥0}
    (hb : ∀ A : PRF.Adversary D R, IsStepBounded A t → A.IsQueryBounded q →
      PRF.advantage F A ≤ b) :
    prfInSec F t q ≤ b := by
  let triv : PRF.Adversary D R := (pure false : ProbOracleComp _ Bool)
  have hne : { r : ℝ≥0 | ∃ A : PRF.Adversary D R,
      IsStepBounded A t ∧ A.IsQueryBounded q ∧ r = PRF.advantage F A }.Nonempty :=
    ⟨PRF.advantage F triv, triv, .pure false t, .pure false q, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨A, ht, hq, rfl⟩
  exact hb A ht hq

/-- One-bit steganography oracle query `(m, h, t)`: secret bit `m`, history `h`, sent date `t`. -/
abbrev StegoOneBitQuery (Doc : Type) := Bool × List Doc × ℕ

/-- Adaptive passive adversary against the one-bit steganography oracle (`main.tex:276`). -/
abbrev StegoOneBitAdversary (Doc Addr : Type) :=
  ProbOracleComp (fun _ : StegoOneBitQuery Doc => Email Doc Addr) Bool

/-- Real one-bit oracle `ST` (`main.tex:278, 312`): answers `(m, h, t)` with `EmbedOneBit` using
`f` and synchronized counter `N`, then increments `N`. -/
def stegoOneBitRealOracle {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) :
    StegoOneBitQuery Doc → StateT (BitVec d) ProbComp (Email Doc Addr)
  | (m, h, t), N => (·, N + 1) <$> twoTagEmbedOneBit S f tag0 tag1 m N h t

/-- Distribution of a single reply from `stegoOneBitRealOracle`. -/
theorem eval_stegoOneBitRealOracle {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (h : List Doc) (t : ℕ)
    (N : BitVec d) :
    ProbComp.eval (stegoOneBitRealOracle S f tag0 tag1 (m, h, t) N) =
      (ProbComp.eval (S h)).map fun doc =>
        (twoTagEmbedOneBitWith f tag0 tag1 m N t doc, N + 1) := by
  simp only [stegoOneBitRealOracle, twoTagEmbedOneBit, ProbComp.eval_map, PMF.map_comp,
    Function.comp_def]

/-- Ideal one-bit oracle `CT` (`main.tex:279`): answers `(m, h, t)` with a normal email from
`normalMailSample`, incrementing `N`. -/
noncomputable def stegoOneBitIdealOracle {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr) :
    StegoOneBitQuery Doc → StateT (BitVec d) ProbComp (Email Doc Addr)
  | (_, h, t), N => (·, N + 1) <$> normalMailSample S tag0 tag1 h t

/-- Distribution of a single reply from `stegoOneBitIdealOracle`. -/
theorem eval_stegoOneBitIdealOracle {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (m : Bool) (h : List Doc) (t : ℕ) (N : BitVec d) :
    ProbComp.eval (stegoOneBitIdealOracle (d := d) S tag0 tag1 (m, h, t) N) =
      (ProbComp.eval (S h)).bind fun doc =>
        (PMF.uniformOfFintype Bool).map fun b =>
          (⟨doc, if b then tag0 else tag1, t⟩, N + 1) := by
  simp only [stegoOneBitIdealOracle, ProbComp.eval_map, eval_normalMailSample, normalMailPMF,
    uniformPairPMF, ChannelSampler.dist, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Real one-bit steganography experiment (`M = ST`, `main.tex:278, 283`): sample uniform key `K`
and run `G` against `ST(K)` from initial counter `N₀`. -/
noncomputable def stegoOneBitRealExperiment {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) :
    ProbComp Bool := do
  let K ← ProbComp.uniform Key
  Prod.fst <$> (G.runState (stegoOneBitRealOracle S (F K) tag0 tag1)).run N₀

/-- Law of `stegoOneBitRealExperiment` in terms of `ProbOracleComp.runWith`. -/
theorem eval_stegoOneBitRealExperiment {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) :
    ProbComp.eval (stegoOneBitRealExperiment S F tag0 tag1 N₀ G) =
      (PMF.uniformOfFintype Key).bind fun K =>
        (ProbOracleComp.runWith
          (fun qry state => ProbComp.eval (stegoOneBitRealOracle S (F K) tag0 tag1 qry state))
          G N₀).map Prod.fst := by
  simp only [stegoOneBitRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_map, ProbOracleComp.eval_runState]

/-- Ideal one-bit steganography experiment (`M = CT`, `main.tex:279, 283`): run `G` against the
normal-email oracle `CT` from initial counter `N₀`. -/
noncomputable def stegoOneBitIdealExperiment {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    (G : StegoOneBitAdversary Doc Addr) : ProbComp Bool :=
  Prod.fst <$> (G.runState (stegoOneBitIdealOracle (d := d) S tag0 tag1)).run N₀

/-- Law of `stegoOneBitIdealExperiment` in terms of `ProbOracleComp.runWith`. -/
theorem eval_stegoOneBitIdealExperiment {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    (G : StegoOneBitAdversary Doc Addr) :
    ProbComp.eval (stegoOneBitIdealExperiment (d := d) S tag0 tag1 N₀ G) =
      (ProbOracleComp.runWith
        (fun qry state => ProbComp.eval (stegoOneBitIdealOracle (d := d) S tag0 tag1 qry state))
        G N₀).map Prod.fst := by
  simp only [stegoOneBitIdealExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]

/-- Passive distinguishing advantage `Adv^{SS}_{𝒮, 𝒞}(G)` (`main.tex:283`) in the one-bit
steganography game. -/
noncomputable def stegoOneBitAdvantage {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (stegoOneBitRealExperiment S F tag0 tag1 N₀ G))
    (ProbComp.eval (stegoOneBitIdealExperiment (d := d) S tag0 tag1 N₀ G))

/-- Characterization of `stegoOneBitAdvantage` as a `Cslib.Crypto.Game.advantage`. -/
theorem stegoOneBitAdvantage_eq_game {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) :
    stegoOneBitAdvantage S F tag0 tag1 N₀ G =
      Game.advantage
        (ProbComp.eval (stegoOneBitRealExperiment S F tag0 tag1 N₀ G))
        (ProbComp.eval (stegoOneBitIdealExperiment (d := d) S tag0 tag1 N₀ G)) := by
  rw [stegoOneBitAdvantage]

/-- One-bit steganography insecurity `InSec^{SS}_{𝒮, 𝒞}(t, q, q)` (`main.tex:285, 379`). -/
noncomputable def stegoOneBitInSec {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (t q : ℕ) : ℝ≥0 :=
  sSup { r : ℝ≥0 | ∃ G : StegoOneBitAdversary Doc Addr,
    IsStepBounded G t ∧ G.IsQueryBounded q ∧ r = stegoOneBitAdvantage S F tag0 tag1 N₀ G }

/-- Any `(t, q)`-bounded adversary's advantage is at most `stegoOneBitInSec`. -/
theorem advantage_le_stegoOneBitInSec {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) {t q : ℕ} {G : StegoOneBitAdversary Doc Addr}
    (ht : IsStepBounded G t) (hq : G.IsQueryBounded q) :
    stegoOneBitAdvantage S F tag0 tag1 N₀ G ≤ stegoOneBitInSec S F tag0 tag1 N₀ t q := by
  have hbdd : BddAbove { r : ℝ≥0 | ∃ H : StegoOneBitAdversary Doc Addr,
      IsStepBounded H t ∧ H.IsQueryBounded q ∧ r = stegoOneBitAdvantage S F tag0 tag1 N₀ H } := by
    refine ⟨1, ?_⟩
    rintro r ⟨H, _, _, rfl⟩
    exact Game.advantage_le_one _ _
  exact le_csSup hbdd ⟨G, ht, hq, rfl⟩

/-- Upper bound criterion for `stegoOneBitInSec`. -/
theorem stegoOneBitInSec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) {t q : ℕ} {b : ℝ≥0}
    (hb : ∀ G : StegoOneBitAdversary Doc Addr, IsStepBounded G t → G.IsQueryBounded q →
      stegoOneBitAdvantage S F tag0 tag1 N₀ G ≤ b) :
    stegoOneBitInSec S F tag0 tag1 N₀ t q ≤ b := by
  let triv : StegoOneBitAdversary Doc Addr := (pure false : ProbOracleComp _ Bool)
  have hne : { r : ℝ≥0 | ∃ G : StegoOneBitAdversary Doc Addr,
      IsStepBounded G t ∧ G.IsQueryBounded q ∧
        r = stegoOneBitAdvantage S F tag0 tag1 N₀ G }.Nonempty :=
    ⟨stegoOneBitAdvantage S F tag0 tag1 N₀ triv, triv, .pure false t, .pure false q, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨G, ht, hq, rfl⟩
  exact hb G ht hq

/-- Protocol 1 (`𝒮`) one-bit advantage. -/
noncomputable abbrev proto1OneBitAdvantage {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) : ℝ≥0 :=
  stegoOneBitAdvantage S F (proto1Addr0 addr1) (proto1Addr1 addr2) N₀ G

/-- Protocol 1 (`𝒮`) one-bit insecurity `InSec^{SS}_{𝒮, 𝒞}(t, q, q)` (`main.tex:379`). -/
noncomputable abbrev proto1OneBitInSec {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (N₀ : BitVec d) (t q : ℕ) : ℝ≥0 :=
  stegoOneBitInSec S F (proto1Addr0 addr1) (proto1Addr1 addr2) N₀ t q

/-- Protocol 2 (`𝒮'`) one-bit advantage (`main.tex:491-492`). -/
noncomputable abbrev proto2OneBitAdvantage {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) : ℝ≥0 :=
  stegoOneBitAdvantage S F (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) N₀ G

/-- Protocol 2 (`𝒮'`) one-bit insecurity `InSec^{SS}_{𝒮', 𝒞}(t, q, q)` (`main.tex:491-492`). -/
noncomputable abbrev proto2OneBitInSec {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (N₀ : BitVec d) (t q : ℕ) : ℝ≥0 :=
  stegoOneBitInSec S F (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) N₀ t q

/-- Stateful PRF reduction handler simulating one call to `EmbedOneBit` via the PRF oracle `𝐅𝐧`
(`main.tex:384`). -/
def oneBitReductionHandler {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) :
    StegoOneBitQuery Doc →
      StateT (BitVec d) (ProbOracleComp (fun _ : BitVec d × Doc => Bool)) (Email Doc Addr)
  | (m, h, t), N => do
    let doc ← ProbOracleComp.sample (S h)
    let y ← ProbOracleComp.query (N, doc)
    pure (⟨doc, if y = m then tag0 else tag1, t⟩, N + 1)

/-- Action of `oneBitReductionHandler` on query `(m, h, t)` and counter `N`. -/
theorem oneBitReductionHandler_run {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (m : Bool) (h : List Doc) (t : ℕ) (N : BitVec d) :
    (oneBitReductionHandler S tag0 tag1 (m, h, t)).run N = (do
      let doc ← ProbOracleComp.sample (S h)
      let y ← ProbOracleComp.query (N, doc)
      pure (⟨doc, if y = m then tag0 else tag1, t⟩, N + 1)) := by
  change oneBitReductionHandler S tag0 tag1 (m, h, t) N = _
  rw [oneBitReductionHandler]

/-- PRF adversary `A` constructed from a one-bit steganography adversary `G` in Theorem 1
(`main.tex:381-386`). -/
def oneBitReduction {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) :
    ProbOracleComp (fun _ : BitVec d × Doc => Bool) Bool :=
  Prod.fst <$>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (oneBitReductionHandler S tag0 tag1)) G).run N₀

/-- Representation of `oneBitReduction` as a stateful interpretation of `G`. -/
theorem oneBitReduction_eq_map_interpret {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoOneBitAdversary Doc Addr) :
    oneBitReduction S tag0 tag1 N₀ G =
      Prod.fst <$>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (oneBitReductionHandler S tag0 tag1)) G).run N₀ := by
  rw [oneBitReduction]

/-! ### Multi-bit security game and PRF reduction (§3.3, §4.1.2, §4.2.2) -/

/-- Multi-bit steganography oracle query `(ms, h, t)`: bitstring `ms`, history `h`, starting
sent date `t`. -/
abbrev StegoMultiBitQuery (Doc : Type) := List Bool × List Doc × ℕ

/-- Adaptive passive adversary against the multi-bit steganography oracle (`main.tex:276-286`). -/
abbrev StegoMultiBitAdversary (Doc Addr : Type) :=
  ProbOracleComp (fun _ : StegoMultiBitQuery Doc => List (Email Doc Addr)) Bool

/-- Total hidden-bit budget (`l` bits across all oracle queries, `main.tex:286`). -/
abbrev IsBitBounded {Doc Addr : Type} (G : StegoMultiBitAdversary Doc Addr) (l : ℕ) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun qry => qry.1.length)) G l

/-- Real multi-bit oracle `ST` (`main.tex:278, 405, 497`): embeds `ms` sequentially and advances
counter `N` by `ms.length`. -/
def stegoMultiBitRealOracle {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) :
    StegoMultiBitQuery Doc → StateT (BitVec d) ProbComp (List (Email Doc Addr))
  | (ms, h, t), N =>
    (·, N + BitVec.ofNat d ms.length) <$> twoTagEmbed S f tag0 tag1 ms N h t

/-- Distribution of a single reply from `stegoMultiBitRealOracle`. -/
theorem eval_stegoMultiBitRealOracle {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (ms : List Bool) (h : List Doc) (t : ℕ)
    (N : BitVec d) :
    ProbComp.eval (stegoMultiBitRealOracle S f tag0 tag1 (ms, h, t) N) =
      (ProbComp.eval (twoTagEmbed S f tag0 tag1 ms N h t)).map
        (·, N + BitVec.ofNat d ms.length) := by
  simp only [stegoMultiBitRealOracle, ProbComp.eval_map]

/-- Ideal multi-bit oracle `CT` (`main.tex:279`): returns `ms.length` normal emails and advances
counter `N` by `ms.length`. -/
noncomputable def stegoMultiBitIdealOracle {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr) :
    StegoMultiBitQuery Doc → StateT (BitVec d) ProbComp (List (Email Doc Addr))
  | (ms, h, t), N =>
    (·, N + BitVec.ofNat d ms.length) <$> normalMailMultiSample S tag0 tag1 ms.length h t

/-- Distribution of a single reply from `stegoMultiBitIdealOracle`. -/
theorem eval_stegoMultiBitIdealOracle {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (ms : List Bool) (h : List Doc) (t : ℕ) (N : BitVec d) :
    ProbComp.eval (stegoMultiBitIdealOracle (d := d) S tag0 tag1 (ms, h, t) N) =
      (ProbComp.eval (normalMailMultiSample S tag0 tag1 ms.length h t)).map
        (·, N + BitVec.ofNat d ms.length) := by
  simp only [stegoMultiBitIdealOracle, ProbComp.eval_map]

/-- Real multi-bit steganography experiment (`M = ST`, `main.tex:278, 283`). -/
noncomputable def stegoMultiBitRealExperiment {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoMultiBitAdversary Doc Addr) :
    ProbComp Bool := do
  let K ← ProbComp.uniform Key
  Prod.fst <$> (G.runState (stegoMultiBitRealOracle S (F K) tag0 tag1)).run N₀

/-- Law of `stegoMultiBitRealExperiment` in terms of `ProbOracleComp.runWith`. -/
theorem eval_stegoMultiBitRealExperiment {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoMultiBitAdversary Doc Addr) :
    ProbComp.eval (stegoMultiBitRealExperiment S F tag0 tag1 N₀ G) =
      (PMF.uniformOfFintype Key).bind fun K =>
        (ProbOracleComp.runWith
          (fun qry state => ProbComp.eval (stegoMultiBitRealOracle S (F K) tag0 tag1 qry state))
          G N₀).map Prod.fst := by
  simp only [stegoMultiBitRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_map, ProbOracleComp.eval_runState]

/-- Ideal multi-bit steganography experiment (`M = CT`, `main.tex:279, 283`). -/
noncomputable def stegoMultiBitIdealExperiment {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    (G : StegoMultiBitAdversary Doc Addr) : ProbComp Bool :=
  Prod.fst <$> (G.runState (stegoMultiBitIdealOracle (d := d) S tag0 tag1)).run N₀

/-- Law of `stegoMultiBitIdealExperiment` in terms of `ProbOracleComp.runWith`. -/
theorem eval_stegoMultiBitIdealExperiment {d : ℕ} {Doc Addr : Type}
    (S : ChannelSampler Doc) (tag0 tag1 : List Addr) (N₀ : BitVec d)
    (G : StegoMultiBitAdversary Doc Addr) :
    ProbComp.eval (stegoMultiBitIdealExperiment (d := d) S tag0 tag1 N₀ G) =
      (ProbOracleComp.runWith
        (fun qry state => ProbComp.eval (stegoMultiBitIdealOracle (d := d) S tag0 tag1 qry state))
        G N₀).map Prod.fst := by
  simp only [stegoMultiBitIdealExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]

/-- Passive distinguishing advantage `Adv^{SS}_{𝒮, 𝒞}(G)` (`main.tex:283`) in the multi-bit
steganography game. -/
noncomputable def stegoMultiBitAdvantage {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoMultiBitAdversary Doc Addr) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (stegoMultiBitRealExperiment S F tag0 tag1 N₀ G))
    (ProbComp.eval (stegoMultiBitIdealExperiment (d := d) S tag0 tag1 N₀ G))

/-- Characterization of `stegoMultiBitAdvantage` as a `Cslib.Crypto.Game.advantage`. -/
theorem stegoMultiBitAdvantage_eq_game {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoMultiBitAdversary Doc Addr) :
    stegoMultiBitAdvantage S F tag0 tag1 N₀ G =
      Game.advantage
        (ProbComp.eval (stegoMultiBitRealExperiment S F tag0 tag1 N₀ G))
        (ProbComp.eval (stegoMultiBitIdealExperiment (d := d) S tag0 tag1 N₀ G)) := by
  rw [stegoMultiBitAdvantage]

/-- Multi-bit steganography insecurity `InSec^{SS}_{𝒮, 𝒞}(t, q, l)` (`main.tex:285-286`). -/
noncomputable def stegoMultiBitInSec {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (t q l : ℕ) : ℝ≥0 :=
  sSup { r : ℝ≥0 | ∃ G : StegoMultiBitAdversary Doc Addr,
    IsStepBounded G t ∧ G.IsQueryBounded q ∧ IsBitBounded G l ∧
      r = stegoMultiBitAdvantage S F tag0 tag1 N₀ G }

/-- Upper bound criterion for `stegoMultiBitInSec`. -/
theorem stegoMultiBitInSec_le {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) {t q l : ℕ} {b : ℝ≥0}
    (hb : ∀ G : StegoMultiBitAdversary Doc Addr, IsStepBounded G t → G.IsQueryBounded q →
      IsBitBounded G l → stegoMultiBitAdvantage S F tag0 tag1 N₀ G ≤ b) :
    stegoMultiBitInSec S F tag0 tag1 N₀ t q l ≤ b := by
  let triv : StegoMultiBitAdversary Doc Addr := (pure false : ProbOracleComp _ Bool)
  have hne : { r : ℝ≥0 | ∃ G : StegoMultiBitAdversary Doc Addr,
      IsStepBounded G t ∧ G.IsQueryBounded q ∧ IsBitBounded G l ∧
        r = stegoMultiBitAdvantage S F tag0 tag1 N₀ G }.Nonempty :=
    ⟨stegoMultiBitAdvantage S F tag0 tag1 N₀ triv,
      triv, .pure false t, .pure false q, .pure false l, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨G, ht, hq, hl, rfl⟩
  exact hb G ht hq hl

/-- Protocol 1 (`𝒮`) multi-bit insecurity `InSec^{SS}_{𝒮, 𝒞}(t, q, l)`. -/
noncomputable abbrev proto1MultiBitInSec {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (N₀ : BitVec d) (t q l : ℕ) : ℝ≥0 :=
  stegoMultiBitInSec S F (proto1Addr0 addr1) (proto1Addr1 addr2) N₀ t q l

/-- Protocol 2 (`𝒮'`) multi-bit insecurity `InSec^{SS}_{𝒮', 𝒞}(t, q, l)`. -/
noncomputable abbrev proto2MultiBitInSec {d : ℕ} {Key Doc Addr : Type}
    [Fintype Key] [Nonempty Key] (S : ChannelSampler Doc) (F : Key → BitVec d × Doc → Bool)
    (addr1 addr2 : Addr) (N₀ : BitVec d) (t q l : ℕ) : ℝ≥0 :=
  stegoMultiBitInSec S F (proto2Addr0 addr1 addr2) (proto2Addr1 addr1 addr2) N₀ t q l

/-- Inner loop of the multi-bit PRF reduction processing a bitstring `ms` one bit at a time via
`oneBitReductionHandler`. -/
def multiBitReductionLoop {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) :
    List Bool → List Doc → ℕ →
      StateT (BitVec d) (ProbOracleComp (fun _ : BitVec d × Doc => Bool))
        (List (Email Doc Addr))
  | [], _, _, N => pure ([], N)
  | m :: ms, h, t, N => do
    let (s, N₁) ← oneBitReductionHandler S tag0 tag1 (m, h, t) N
    let (rest, N₂) ← multiBitReductionLoop S tag0 tag1 ms (h ++ [extractDocument s]) (t + 1) N₁
    pure (s :: rest, N₂)

/-- Empty bitstring step of `multiBitReductionLoop`. -/
@[simp] theorem multiBitReductionLoop_nil {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (h : List Doc) (t : ℕ) (N : BitVec d) :
    (multiBitReductionLoop S tag0 tag1 [] h t).run N = pure ([], N) := by
  change multiBitReductionLoop S tag0 tag1 [] h t N = _
  rw [multiBitReductionLoop]

/-- Cons step of `multiBitReductionLoop`. -/
@[simp] theorem multiBitReductionLoop_cons {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (m : Bool) (ms : List Bool) (h : List Doc) (t : ℕ) (N : BitVec d) :
    (multiBitReductionLoop S tag0 tag1 (m :: ms) h t).run N = (do
      let (s, N₁) ← (oneBitReductionHandler S tag0 tag1 (m, h, t)).run N
      let (rest, N₂) ←
        (multiBitReductionLoop S tag0 tag1 ms (h ++ [extractDocument s]) (t + 1)).run N₁
      pure (s :: rest, N₂)) := by
  change multiBitReductionLoop S tag0 tag1 (m :: ms) h t N = _
  rw [multiBitReductionLoop]
  rfl

/-- Stateful PRF reduction handler for multi-bit steganography queries. -/
def multiBitReductionHandler {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) :
    StegoMultiBitQuery Doc →
      StateT (BitVec d) (ProbOracleComp (fun _ : BitVec d × Doc => Bool))
        (List (Email Doc Addr))
  | (ms, h, t), N => multiBitReductionLoop S tag0 tag1 ms h t N

/-- Action of `multiBitReductionHandler` on query `(ms, h, t)` and counter `N`. -/
theorem multiBitReductionHandler_run {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (ms : List Bool) (h : List Doc) (t : ℕ) (N : BitVec d) :
    (multiBitReductionHandler S tag0 tag1 (ms, h, t)).run N =
      (multiBitReductionLoop S tag0 tag1 ms h t).run N := by
  change multiBitReductionHandler S tag0 tag1 (ms, h, t) N = _
  rw [multiBitReductionHandler]
  rfl

/-- PRF adversary constructed from a multi-bit steganography adversary `G`. -/
def multiBitReduction {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoMultiBitAdversary Doc Addr) :
    ProbOracleComp (fun _ : BitVec d × Doc => Bool) Bool :=
  Prod.fst <$>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (multiBitReductionHandler S tag0 tag1)) G).run N₀

/-- Representation of `multiBitReduction` as a stateful interpretation of `G`. -/
theorem multiBitReduction_eq_map_interpret {d : ℕ} {Doc Addr : Type} (S : ChannelSampler Doc)
    (tag0 tag1 : List Addr) (N₀ : BitVec d) (G : StegoMultiBitAdversary Doc Addr) :
    multiBitReduction S tag0 tag1 N₀ G =
      Prod.fst <$>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (multiBitReductionHandler S tag0 tag1)) G).run N₀ := by
  rw [multiBitReduction]

end Papers.arxiv_1506_04502
