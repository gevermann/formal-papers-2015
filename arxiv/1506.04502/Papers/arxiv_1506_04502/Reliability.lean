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

public import Cslib.Algorithms.Lean.Sort.Merge
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1506_04502.Defs
import Cslib.Algorithms.Lean.MergeSort.MergeSort

/-!
# Reliability, Mailbox Reconstruction, and Runtime Bounds (`arXiv:1506.04502`)

This module formalizes:
1. The formatting convention for address arrays (`email_addrs_eq_iff`, `main.tex:255`).
2. Deterministic and probability-1 reliability (§3.2, `main.tex:271-273`; §4.1.1,
   `main.tex:355-357`; §4.1.2, `main.tex:424-440`; §4.2.1; §4.2.2) of Protocols 1 (`𝒮`) and 2
   (`𝒮'`), for both one-bit and multi-bit secret messages.
3. Exact mailbox reconstruction for Protocol 1 (`mergeByDate` on the two date-sorted mailboxes
   `address1` and `address2` recovers the exact sent sequence) and broadcast single-mailbox delivery
   for Protocol 2 (`mailboxMails addr1 mails = mails`, `main.tex:450`).
4. Transmission rate (1 secret bit per email sent) and channel-sampling complexity (exactly 1
   channel draw per hidden bit).
5. `Cslib.Algorithms.Lean.TimeM` runtime complexity bounds: `O(1)` for one-bit embed/extract
   (`main.tex:353, 489`), `O(n)` for Protocol 1 multi-bit embed and merge-plus-extract
   (`main.tex:442-445`), and `O(n)` for Protocol 2 multi-bit embed and extract (`main.tex:532`).
-/

public section

namespace Papers.arxiv_1506_04502

open Cslib Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM
open scoped ENNReal

/-! ### Formatting convention (§3, `main.tex:255`) -/

/-- Formatting convention (`main.tex:255`): two emails have equal destination address arrays
`<a₁, ..., aₙ>` if and only if the arrays have the same length and equal entries at every index. -/
theorem email_addrs_eq_iff {Doc Addr : Type*} (s₁ s₂ : Email Doc Addr) :
    extractAddresses s₁ = extractAddresses s₂ ↔
      s₁.addrs.length = s₂.addrs.length ∧
        ∀ (i : ℕ) (h₁ : i < s₁.addrs.length) (h₂ : i < s₂.addrs.length),
          s₁.addrs[i] = s₂.addrs[i] :=
  List.ext_getElem_iff

/-! ### Deterministic and probability-1 reliability (§3.2, §4.1, §4.2) -/

/-- Generic two-tag one-bit deterministic reliability: whenever `tag0 ≠ tag1`, extracting from
`twoTagEmbedOneBitWith f tag0 tag1 m N t doc` recovers `m`. -/
theorem twoTagExtractOneBit_embedOneBitWith {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) {tag0 tag1 : List Addr} (htag : tag0 ≠ tag1)
    (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    twoTagExtractOneBit f tag1 N (twoTagEmbedOneBitWith f tag0 tag1 m N t doc) = m := by
  rw [twoTagExtractOneBit_eq_ite, twoTagEmbedOneBitWith_addrs, twoTagEmbedOneBitWith_doc]
  by_cases h : f (N, doc) = m
  · simp [h, htag]
  · simp only [h, ↓reduceIte]
    cases hm : m <;> cases hf : f (N, doc) <;> simp_all

/-- Generic two-tag one-bit probability-1 reliability (`main.tex:273`): for any channel `C`,
`Pr[ExtractOneBit(K, N, EmbedOneBit(K, m, N, h, t)) = m] = 1`. -/
theorem twoTag_oneBit_reliable {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (C : Channel Doc) (f : BitVec d × Doc → Bool) {tag0 tag1 : List Addr} (htag : tag0 ≠ tag1)
    (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((twoTagEmbedOneBitPMF C f tag0 tag1 m N h t).map (twoTagExtractOneBit f tag1 N)) m = 1 := by
  have hconst : (twoTagEmbedOneBitPMF C f tag0 tag1 m N h t).map (twoTagExtractOneBit f tag1 N) =
      PMF.pure m := by
    rw [twoTagEmbedOneBitPMF_map]
    have hfun : twoTagExtractOneBit f tag1 N ∘ twoTagEmbedOneBitWith f tag0 tag1 m N t =
        Function.const Doc m := by
      funext doc
      exact twoTagExtractOneBit_embedOneBitWith f htag m N t doc
    rw [hfun, PMF.map_const]
  rw [hconst, PMF.pure_apply_self]

/-- Protocol 1 (`𝒮`) one-bit deterministic reliability (`main.tex:355-357`). -/
theorem proto1ExtractOneBit_embedOneBitWith {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    proto1ExtractOneBit f addr2 N (proto1EmbedOneBitWith f addr1 addr2 m N t doc) = m :=
  twoTagExtractOneBit_embedOneBitWith f (by simpa using hne) m N t doc

/-- Protocol 1 (`𝒮`) one-bit probability-1 reliability (`main.tex:273, 355-357`). -/
theorem proto1_oneBit_reliable {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (C : Channel Doc) (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((proto1EmbedOneBitPMF C f addr1 addr2 m N h t).map (proto1ExtractOneBit f addr2 N)) m = 1 :=
  twoTag_oneBit_reliable C f (by simpa using hne) m N h t

/-- Protocol 2 (`𝒮'`) one-bit deterministic reliability (`main.tex:452-486`). -/
theorem proto2ExtractOneBit_embedOneBitWith {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    proto2ExtractOneBit f addr1 addr2 N (proto2EmbedOneBitWith f addr1 addr2 m N t doc) = m :=
  twoTagExtractOneBit_embedOneBitWith f (by intro heq; exact hne (List.cons.inj heq).1) m N t doc

/-- Protocol 2 (`𝒮'`) one-bit probability-1 reliability (`main.tex:273, 452-486`). -/
theorem proto2_oneBit_reliable {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (C : Channel Doc) (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((proto2EmbedOneBitPMF C f addr1 addr2 m N h t).map
      (proto2ExtractOneBit f addr1 addr2 N)) m = 1 :=
  twoTag_oneBit_reliable C f (by intro heq; exact hne (List.cons.inj heq).1) m N h t

/-! ### Mailbox splitting, date-sorted merging, and multi-bit reliability -/

/-- Splitting any sequence with strictly increasing `sentDate` by a Boolean predicate `p` and
merging the two subsequences in ascending order of `sentDate` recovers the exact original sequence.
-/
theorem mergeByDate_filter_partition {Doc Addr : Type*}
    (mails : List (Email Doc Addr)) (p : Email Doc Addr → Bool)
    (hstrict : mails.Pairwise fun a b => a.sentDate < b.sentDate) :
    mergeByDate (mails.filter p) (mails.filter fun s => !p s) = mails := by
  induction mails with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hstrict
    rcases hstrict with ⟨hlt, hxs⟩
    have ih' := ih hxs
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : xs.filter (fun s => !p s) with
      | nil =>
        rw [h2, mergeByDate_nil_right] at ih'
        rw [mergeByDate_nil_right, ih']
      | cons y ys =>
        have hy : y ∈ xs := (List.mem_filter.mp (h2 ▸ List.mem_cons_self)).1
        have hle : x.sentDate ≤ y.sentDate := Nat.le_of_lt (hlt y hy)
        rw [mergeByDate_cons_cons, ← h2]
        simp only [hle, ↓reduceIte]
        exact congrArg (x :: ·) ih'
    | false =>
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      cases h1 : xs.filter p with
      | nil =>
        rw [h1, mergeByDate_nil_left] at ih'
        rw [mergeByDate_nil_left, ih']
      | cons y ys =>
        have hy : y ∈ xs := (List.mem_filter.mp (h1 ▸ List.mem_cons_self)).1
        have hnotle : ¬ y.sentDate ≤ x.sentDate := Nat.not_le.mpr (hlt y hy)
        rw [mergeByDate_cons_cons, ← h1]
        simp only [hnotle, ↓reduceIte]
        exact congrArg (x :: ·) ih'

/-- Every email produced by `twoTagEmbedWith` has sent date at least `t`, and the sequence has
strictly increasing sent dates. -/
theorem twoTagEmbedWith_sentDate_spec {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc) :
    (∀ s ∈ twoTagEmbedWith f tag0 tag1 ms N t docs, t ≤ s.sentDate) ∧
      (twoTagEmbedWith f tag0 tag1 ms N t docs).Pairwise (fun a b => a.sentDate < b.sentDate) ∧
      (∀ s ∈ twoTagEmbedWith f tag0 tag1 ms N t docs, s.addrs = tag0 ∨ s.addrs = tag1) := by
  induction ms generalizing N t docs with
  | nil => simp
  | cons m ms ih =>
    cases docs with
    | nil => simp
    | cons doc docs =>
      obtain ⟨hge, hpair, htag⟩ := ih (N + 1) (t + 1) docs
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        rw [twoTagEmbedWith_cons] at hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · simp
        · exact Nat.le_of_succ_le (hge s hmem)
      · rw [twoTagEmbedWith_cons, List.pairwise_cons]
        refine ⟨fun s hs => ?_, hpair⟩
        simpa using Nat.lt_of_succ_le (hge s hs)
      · intro s hs
        rw [twoTagEmbedWith_cons] at hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · rw [twoTagEmbedOneBitWith_addrs]
          split_ifs <;> simp
        · exact htag s hmem

/-- Every email sequence in the support of `twoTagEmbedPMF` has length `ms.length`, sent dates at
least `t`, strictly increasing sent dates, and address arrays in `{tag0, tag1}`. -/
theorem twoTagEmbedPMF_support_spec {d : ℕ} {Doc Addr : Type*} (C : Channel Doc)
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (ms : List Bool) (N : BitVec d)
    (h : List Doc) (t : ℕ) {mails : List (Email Doc Addr)}
    (hmails : mails ∈ (twoTagEmbedPMF C f tag0 tag1 ms N h t).support) :
    mails.length = ms.length ∧
      (∀ s ∈ mails, t ≤ s.sentDate) ∧
      mails.Pairwise (fun a b => a.sentDate < b.sentDate) ∧
      (∀ s ∈ mails, s.addrs = tag0 ∨ s.addrs = tag1) := by
  induction ms generalizing N h t mails with
  | nil =>
    rw [twoTagEmbedPMF_nil, PMF.mem_support_pure_iff] at hmails
    subst hmails
    simp
  | cons m ms ih =>
    rw [twoTagEmbedPMF_cons, PMF.mem_support_bind_iff] at hmails
    obtain ⟨s, hs, hrest⟩ := hmails
    rw [PMF.mem_support_map_iff] at hrest
    obtain ⟨rest, hrest_supp, rfl⟩ := hrest
    rw [mem_support_twoTagEmbedOneBitPMF_iff] at hs
    obtain ⟨doc, -, rfl⟩ := hs
    obtain ⟨hlen, hge, hpair, htag⟩ := ih (N + 1) (h ++ [doc]) (t + 1) (by simpa using hrest_supp)
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · exact Nat.le_of_succ_le (hge x hx')
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => by simpa using Nat.lt_of_succ_le (hge x hx), hpair⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [twoTagEmbedOneBitWith_addrs]
        split_ifs <;> simp
      · exact htag x hx'

/-- Transmission rate of 1 secret bit per email sent (`main.tex:250`): every output of
`twoTagEmbedWith` with `docs.length = ms.length` has length `ms.length`. -/
theorem twoTagEmbedWith_length {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc)
    (hlen : docs.length = ms.length) :
    (twoTagEmbedWith f tag0 tag1 ms N t docs).length = ms.length := by
  induction ms generalizing N t docs with
  | nil => simp
  | cons m ms ih =>
    cases docs with
    | nil => simp at hlen
    | cons doc docs =>
      rw [twoTagEmbedWith_cons, List.length_cons]
      exact congrArg Nat.succ (ih (N + 1) (t + 1) docs (by simpa using hlen))

/-- For Protocol 1 (`addr1 ≠ addr2`), splitting a valid email list into `mailboxMails addr1` and
`mailboxMails addr2` and merging by `sentDate` recovers the exact sent sequence (`main.tex:428,
440`). -/
theorem mergeByDate_proto1_mailboxes {Doc Addr : Type*} [DecidableEq Addr]
    {addr1 addr2 : Addr} (hne : addr1 ≠ addr2) {mails : List (Email Doc Addr)}
    (hstrict : mails.Pairwise fun a b => a.sentDate < b.sentDate)
    (haddrs : ∀ s ∈ mails, s.addrs = [addr1] ∨ s.addrs = [addr2]) :
    mergeByDate (mailboxMails addr1 mails) (mailboxMails addr2 mails) = mails := by
  rw [mailboxMails_eq_filter addr1, mailboxMails_eq_filter addr2]
  have hfilter2 : mails.filter (fun s => decide (addr2 ∈ s.addrs)) =
      mails.filter (fun s => !(decide (addr1 ∈ s.addrs))) := by
    refine List.filter_congr fun s hs => ?_
    rcases haddrs s hs with h1 | h2
    · simp [h1, hne.symm]
    · simp [h2, hne]
  rw [hfilter2]
  exact mergeByDate_filter_partition mails (fun s => decide (addr1 ∈ s.addrs)) hstrict

/-- Generic deterministic multi-bit extraction recovers `ms` from `twoTagEmbedWith`. -/
theorem twoTagExtractLoop_embedWith {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) {tag0 tag1 : List Addr} (htag : tag0 ≠ tag1)
    (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc)
    (hlen : docs.length = ms.length) :
    twoTagExtractLoop f tag1 N (twoTagEmbedWith f tag0 tag1 ms N t docs) = ms := by
  induction ms generalizing N t docs with
  | nil => simp
  | cons m ms ih =>
    cases docs with
    | nil => simp at hlen
    | cons doc docs =>
      rw [twoTagEmbedWith_cons, twoTagExtractLoop_cons,
        twoTagExtractOneBit_embedOneBitWith f htag m N t doc,
        ih (N + 1) (t + 1) docs (by simpa using hlen)]

/-- Generic multi-bit reliability on support: every email sequence in the support of
`twoTagEmbedPMF` extracts back to `ms`. -/
theorem twoTagExtractLoop_of_mem_support_embedPMF {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (C : Channel Doc) (f : BitVec d × Doc → Bool) {tag0 tag1 : List Addr} (htag : tag0 ≠ tag1)
    (ms : List Bool) (N : BitVec d) (h : List Doc) (t : ℕ) {mails : List (Email Doc Addr)}
    (hmails : mails ∈ (twoTagEmbedPMF C f tag0 tag1 ms N h t).support) :
    twoTagExtractLoop f tag1 N mails = ms := by
  induction ms generalizing N h t mails with
  | nil =>
    rw [twoTagEmbedPMF_nil, PMF.mem_support_pure_iff] at hmails
    subst hmails
    simp
  | cons m ms ih =>
    rw [twoTagEmbedPMF_cons, PMF.mem_support_bind_iff] at hmails
    obtain ⟨s, hs, hrest⟩ := hmails
    rw [PMF.mem_support_map_iff] at hrest
    obtain ⟨rest, hrest_supp, rfl⟩ := hrest
    rw [mem_support_twoTagEmbedOneBitPMF_iff] at hs
    obtain ⟨doc, -, rfl⟩ := hs
    rw [twoTagExtractLoop_cons, twoTagExtractOneBit_embedOneBitWith f htag m N t doc]
    exact congrArg (m :: ·) (ih (N + 1) (h ++ [doc]) (t + 1) (by simpa using hrest_supp))

/-- Helper: if `g` is constant equal to `y` on the support of `μ`, then `(μ.map g) y = 1`. -/
private theorem pmf_map_apply_eq_one_of_support {α β : Type*} (μ : PMF α) (g : α → β) (y : β)
    (hconst : ∀ x ∈ μ.support, g x = y) : (μ.map g) y = 1 := by
  classical
  have hmap : μ.map g = PMF.pure y := by
    ext z
    rw [PMF.map_apply, PMF.pure_apply]
    have hterm : ∀ a : α, (if z = g a then μ a else 0) = if z = y then μ a else 0 := by
      intro a
      by_cases ha : a ∈ μ.support
      · rw [hconst a ha]
      · have h0 : μ a = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp ha)
        simp [h0]
    simp_rw [hterm]
    split_ifs with hz
    · exact μ.tsum_coe
    · simp
  rw [hmap, PMF.pure_apply_self]

/-- Protocol 1 (`𝒮`) multi-bit deterministic reliability (`main.tex:405-440`): given the two
mailbox subsequences of `proto1EmbedWith`, `proto1Extract` recovers `ms`. -/
theorem proto1Extract_embedWith {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc) (hlen : docs.length = ms.length) :
    let mails := proto1EmbedWith f addr1 addr2 ms N t docs
    proto1Extract f addr2 N (mailboxMails addr1 mails) (mailboxMails addr2 mails) = ms := by
  intro mails
  obtain ⟨_, hstrict, haddrs⟩ := twoTagEmbedWith_sentDate_spec f [addr1] [addr2] ms N t docs
  rw [proto1Extract_eq_merge_loop, mergeByDate_proto1_mailboxes hne hstrict haddrs]
  exact twoTagExtractLoop_embedWith f (by simpa using hne) ms N t docs hlen

/-- Protocol 1 (`𝒮`) multi-bit probability-1 reliability (`main.tex:273, 405-440`): for any channel
`C`, `Pr[𝒮.Extract(K, N, mailbox1, mailbox2) = ms] = 1`. -/
theorem proto1_multiBit_reliable {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (C : Channel Doc) (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (ms : List Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((proto1EmbedPMF C f addr1 addr2 ms N h t).map fun mails =>
      proto1Extract f addr2 N (mailboxMails addr1 mails) (mailboxMails addr2 mails)) ms = 1 := by
  refine pmf_map_apply_eq_one_of_support _ _ ms fun mails hmails => ?_
  obtain ⟨_, _, hstrict, haddrs⟩ := twoTagEmbedPMF_support_spec C f [addr1] [addr2] ms N h t hmails
  rw [proto1Extract_eq_merge_loop, mergeByDate_proto1_mailboxes hne hstrict haddrs]
  exact twoTagExtractLoop_of_mem_support_embedPMF C f (by simpa using hne) ms N h t hmails

/-- Protocol 2 (`𝒮'`) broadcast delivery property (`main.tex:450`): every email produced by
Protocol 2 contains both `addr1` and `addr2`, so reading a single mailbox (`addr1` or `addr2`)
recovers the entire sequence unchanged without merging. -/
theorem mailboxMails_proto2_eq_self {Doc Addr : Type*} [DecidableEq Addr]
    {addr1 addr2 : Addr} {mails : List (Email Doc Addr)}
    (haddrs : ∀ s ∈ mails, s.addrs = [addr1, addr2] ∨ s.addrs = [addr2, addr1]) :
    mailboxMails addr1 mails = mails ∧ mailboxMails addr2 mails = mails := by
  constructor
  · rw [mailboxMails_eq_filter, List.filter_eq_self]
    intro s hs
    rcases haddrs s hs with h1 | h2
    · simp [h1]
    · simp [h2]
  · rw [mailboxMails_eq_filter, List.filter_eq_self]
    intro s hs
    rcases haddrs s hs with h1 | h2
    · simp [h1]
    · simp [h2]

/-- Protocol 2 (`𝒮'`) multi-bit deterministic reliability (`main.tex:497-529`): reading a single
mailbox (`addr1`) and calling `proto2ExtractMultiBits` recovers `ms` without merging. -/
theorem proto2ExtractMultiBits_embedMultiBitsWith {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc) (hlen : docs.length = ms.length) :
    let mails := proto2EmbedMultiBitsWith f addr1 addr2 ms N t docs
    proto2ExtractMultiBits f addr1 addr2 N (mailboxMails addr1 mails) = ms := by
  intro mails
  obtain ⟨_, _, haddrs⟩ :=
    twoTagEmbedWith_sentDate_spec f [addr1, addr2] [addr2, addr1] ms N t docs
  rw [(mailboxMails_proto2_eq_self haddrs).1]
  exact twoTagExtractLoop_embedWith f (by intro heq; exact hne (List.cons.inj heq).1) ms N t docs
    hlen

/-- Protocol 2 (`𝒮'`) multi-bit probability-1 reliability (`main.tex:273, 497-529`): for any
channel `C`, `Pr[𝒮'.ExtractMultisBits(K, N, mailbox1) = ms] = 1`. -/
theorem proto2_multiBit_reliable {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (C : Channel Doc) (f : BitVec d × Doc → Bool) {addr1 addr2 : Addr} (hne : addr1 ≠ addr2)
    (ms : List Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    ((proto2EmbedMultiBitsPMF C f addr1 addr2 ms N h t).map fun mails =>
      proto2ExtractMultiBits f addr1 addr2 N (mailboxMails addr1 mails)) ms = 1 := by
  refine pmf_map_apply_eq_one_of_support _ _ ms fun mails hmails => ?_
  obtain ⟨_, _, _, haddrs⟩ :=
    twoTagEmbedPMF_support_spec C f [addr1, addr2] [addr2, addr1] ms N h t hmails
  rw [(mailboxMails_proto2_eq_self haddrs).1]
  exact twoTagExtractLoop_of_mem_support_embedPMF C f
    (by intro heq; exact hne (List.cons.inj heq).1) ms N h t hmails

/-! ### Channel-sampling complexity and `TimeM` runtime bounds (§4.1, §4.2) -/

/-- One-bit embedding performs at most `c` sampling operations when the channel sampler `S` is
`c`-step-bounded (in particular, 1 sampling call per hidden bit, `main.tex:250, 353, 489`). -/
theorem twoTagEmbedOneBit_isQueryBounded {d : ℕ} {Doc Addr : Type} {S : ChannelSampler Doc}
    {c : ℕ} (hS : S.IsStepBounded c) (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr)
    (m : Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    OracleComp.IsQueryBounded (twoTagEmbedOneBit S f tag0 tag1 m N h t) c := by
  rw [twoTagEmbedOneBit_eq_map]
  change OracleComp.IsCostBounded (fun _ => 1) (twoTagEmbedOneBitWith f tag0 tag1 m N t <$> S h) c
  rw [OracleComp.isCostBounded_map_iff]
  exact hS.queryBounded h

/-- Multi-bit embedding performs at most `ms.length * c` primitive sampling operations when `S` is
`c`-step-bounded (one channel draw per hidden bit, `main.tex:250, 443, 532`). -/
theorem twoTagEmbed_isQueryBounded {d : ℕ} {Doc Addr : Type} {S : ChannelSampler Doc}
    {c : ℕ} (hS : S.IsStepBounded c) (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr)
    (ms : List Bool) (N : BitVec d) (h : List Doc) (t : ℕ) :
    OracleComp.IsQueryBounded (twoTagEmbed S f tag0 tag1 ms N h t) (ms.length * c) := by
  induction ms generalizing N h t with
  | nil =>
    rw [twoTagEmbed_nil, List.length_nil, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure [] 0
  | cons m ms ih =>
    rw [twoTagEmbed_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ c]
    refine (twoTagEmbedOneBit_isQueryBounded hS f tag0 tag1 m N h t).bind fun s => ?_
    rw [← Nat.add_zero (ms.length * c)]
    refine (ih (N + 1) (h ++ [extractDocument s]) (t + 1)).bind fun rest => ?_
    exact OracleComp.IsCostBounded.pure (s :: rest) 0

/-- Time-instrumented (`TimeM ℕ`) one-bit embedding step charging 1 tick per bit
(1 channel draw + 1 PRF evaluation + 1 branch, `main.tex:353, 489`). -/
def twoTagEmbedOneBitTimed {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (t : ℕ) (doc : Doc) :
    TimeM ℕ (Email Doc Addr) := do
  ✓ return twoTagEmbedOneBitWith f tag0 tag1 m N t doc

/-- Time-instrumented (`TimeM ℕ`) one-bit extraction charging 1 tick per bit
(1 PRF evaluation + 1 address comparison, `main.tex:353, 489`). -/
def twoTagExtractOneBitTimed {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) (N : BitVec d) (s : Email Doc Addr) :
    TimeM ℕ Bool := do
  ✓ return twoTagExtractOneBit f tag1 N s

/-- Time-instrumented (`TimeM ℕ`) multi-bit embedding (`main.tex:443, 532`). -/
def twoTagEmbedTimed {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) :
    List Bool → BitVec d → ℕ → List Doc → TimeM ℕ (List (Email Doc Addr))
  | [], _, _, _ => return []
  | _, _, _, [] => return []
  | m :: ms, N, t, doc :: docs => do
    let s ← twoTagEmbedOneBitTimed f tag0 tag1 m N t doc
    let rest ← twoTagEmbedTimed f tag0 tag1 ms (N + 1) (t + 1) docs
    return s :: rest

/-- Time-instrumented (`TimeM ℕ`) date-sorted merge of two email lists using `List.mergeM` from
`Cslib.Algorithms.Lean.Sort.Merge`, charging 1 tick per date comparison (`main.tex:428, 444`). -/
def mergeByDateTimed {Doc Addr : Type} (s₁ s₂ : List (Email Doc Addr)) :
    TimeM ℕ (List (Email Doc Addr)) :=
  List.mergeM s₁ s₂ fun a b => do ✓ return decide (a.sentDate ≤ b.sentDate)

/-- Time-instrumented (`TimeM ℕ`) multi-bit extraction loop charging 1 tick per email
(`main.tex:444, 532`). -/
def twoTagExtractLoopTimed {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) :
    BitVec d → List (Email Doc Addr) → TimeM ℕ (List Bool)
  | _, [] => return []
  | N, s :: ss => do
    let m ← twoTagExtractOneBitTimed f tag1 N s
    let rest ← twoTagExtractLoopTimed f tag1 (N + 1) ss
    return m :: rest

/-- Time-instrumented (`TimeM ℕ`) Protocol 1 multi-bit extraction (`mergeByDateTimed` followed by
`twoTagExtractLoopTimed`, `main.tex:443-444`). -/
def proto1ExtractTimed {d : ℕ} {Doc Addr : Type} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr2 : Addr) (N : BitVec d)
    (s₁ s₂ : List (Email Doc Addr)) : TimeM ℕ (List Bool) := do
  let merged ← mergeByDateTimed s₁ s₂
  twoTagExtractLoopTimed f (proto1Addr1 addr2) N merged

/-- Time-instrumented (`TimeM ℕ`) Protocol 2 multi-bit extraction (`main.tex:532`). -/
abbrev proto2ExtractMultiBitsTimed {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N : BitVec d)
    (mails : List (Email Doc Addr)) : TimeM ℕ (List Bool) :=
  twoTagExtractLoopTimed f (proto2Addr1 addr1 addr2) N mails

/-- One-bit embedding runs in constant time `1` (`T = O(1)`, `main.tex:353, 489`). -/
@[simp] theorem twoTagEmbedOneBitTimed_ret_and_time {d : ℕ} {Doc Addr : Type*}
    (f : BitVec d × Doc → Bool) (tag0 tag1 : List Addr) (m : Bool) (N : BitVec d) (t : ℕ)
    (doc : Doc) :
    ⟪twoTagEmbedOneBitTimed f tag0 tag1 m N t doc⟫ =
        twoTagEmbedOneBitWith f tag0 tag1 m N t doc ∧
      (twoTagEmbedOneBitTimed f tag0 tag1 m N t doc).time = 1 :=
  ⟨rfl, rfl⟩

/-- One-bit extraction runs in constant time `1` (`T = O(1)`, `main.tex:353, 489`). -/
@[simp] theorem twoTagExtractOneBitTimed_ret_and_time {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) (N : BitVec d) (s : Email Doc Addr) :
    ⟪twoTagExtractOneBitTimed f tag1 N s⟫ = twoTagExtractOneBit f tag1 N s ∧
      (twoTagExtractOneBitTimed f tag1 N s).time = 1 :=
  ⟨rfl, rfl⟩

/-- Multi-bit embedding computes `twoTagEmbedWith` in linear time `ms.length` (`O(n)`,
`main.tex:443, 532`). -/
theorem twoTagEmbedTimed_spec {d : ℕ} {Doc Addr : Type*} (f : BitVec d × Doc → Bool)
    (tag0 tag1 : List Addr) (ms : List Bool) (N : BitVec d) (t : ℕ) (docs : List Doc)
    (hlen : docs.length = ms.length) :
    ⟪twoTagEmbedTimed f tag0 tag1 ms N t docs⟫ = twoTagEmbedWith f tag0 tag1 ms N t docs ∧
      (twoTagEmbedTimed f tag0 tag1 ms N t docs).time = ms.length := by
  induction ms generalizing N t docs with
  | nil => simp [twoTagEmbedTimed]
  | cons m ms ih =>
    cases docs with
    | nil => simp at hlen
    | cons doc docs =>
      obtain ⟨hret, htime⟩ := ih (N + 1) (t + 1) docs (by simpa using hlen)
      refine ⟨?_, ?_⟩
      · simp only [twoTagEmbedTimed, twoTagEmbedWith_cons, ret_bind, ret_pure,
          (twoTagEmbedOneBitTimed_ret_and_time ..).1]
        exact congrArg (_ :: ·) hret
      · simp only [twoTagEmbedTimed, time_bind, time_pure, add_zero,
          (twoTagEmbedOneBitTimed_ret_and_time ..).2, htime, List.length_cons]
        omega

/-- `mergeByDateTimed` returns `mergeByDate` and performs at most `s₁.length + s₂.length`
comparisons (`O(n)`, `main.tex:444`). -/
theorem mergeByDateTimed_spec {Doc Addr : Type} (s₁ s₂ : List (Email Doc Addr)) :
    ⟪mergeByDateTimed s₁ s₂⟫ = mergeByDate s₁ s₂ ∧
      (mergeByDateTimed s₁ s₂).time ≤ s₁.length + s₂.length := by
  refine ⟨?_, ?_⟩
  · rw [mergeByDate_eq_listMerge]
    simp [mergeByDateTimed]
  · induction s₁ generalizing s₂ with
    | nil => simp [mergeByDateTimed]
    | cons x xs ihx =>
      induction s₂ with
      | nil => simp [mergeByDateTimed]
      | cons y ys ihy =>
        simp only [mergeByDateTimed, List.cons_mergeM_cons, time_bind, time_tick, time_pure,
          ret_bind, ret_pure, add_zero]
        by_cases hle : x.sentDate ≤ y.sentDate
        · have hdec : decide (x.sentDate ≤ y.sentDate) = true := decide_eq_true hle
          simp only [hdec, ↓reduceIte, time_bind, time_pure, add_zero, List.length_cons]
          have hbound := ihx (y :: ys)
          simp only [mergeByDateTimed, List.length_cons] at hbound
          omega
        · have hdec : decide (x.sentDate ≤ y.sentDate) = false := decide_eq_false hle
          simp only [hdec, Bool.false_eq_true, ↓reduceIte, time_bind, time_pure, add_zero,
            List.length_cons]
          simp only [mergeByDateTimed, List.length_cons] at ihy
          omega

/-- `twoTagExtractLoopTimed` returns `twoTagExtractLoop` in exact linear time `mails.length`
(`O(n)`, `main.tex:444, 532`). -/
theorem twoTagExtractLoopTimed_spec {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (tag1 : List Addr) (N : BitVec d)
    (mails : List (Email Doc Addr)) :
    ⟪twoTagExtractLoopTimed f tag1 N mails⟫ = twoTagExtractLoop f tag1 N mails ∧
      (twoTagExtractLoopTimed f tag1 N mails).time = mails.length := by
  induction mails generalizing N with
  | nil => simp [twoTagExtractLoopTimed]
  | cons s ss ih =>
    obtain ⟨hret, htime⟩ := ih (N + 1)
    refine ⟨?_, ?_⟩
    · simp only [twoTagExtractLoopTimed, twoTagExtractLoop_cons, ret_bind, ret_pure,
        (twoTagExtractOneBitTimed_ret_and_time ..).1]
      exact congrArg (_ :: ·) hret
    · simp only [twoTagExtractLoopTimed, time_bind, time_pure, add_zero,
        (twoTagExtractOneBitTimed_ret_and_time ..).2, htime, List.length_cons]
      omega

/-- Protocol 1 (`𝒮`) multi-bit extraction runs in `O(n) + O(n) = O(n)` time: specifically at most
`2 * (s₁.length + s₂.length)` operations (`main.tex:443-444`). -/
theorem proto1ExtractTimed_spec {d : ℕ} {Doc Addr : Type} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr2 : Addr) (N : BitVec d)
    (s₁ s₂ : List (Email Doc Addr)) :
    ⟪proto1ExtractTimed f addr2 N s₁ s₂⟫ = proto1Extract f addr2 N s₁ s₂ ∧
      (proto1ExtractTimed f addr2 N s₁ s₂).time ≤ 2 * (s₁.length + s₂.length) := by
  obtain ⟨hm_ret, hm_time⟩ := mergeByDateTimed_spec s₁ s₂
  obtain ⟨hl_ret, hl_time⟩ := twoTagExtractLoopTimed_spec f (proto1Addr1 addr2) N
    (mergeByDate s₁ s₂)
  refine ⟨?_, ?_⟩
  · rw [proto1Extract_eq_merge_loop]
    simp only [proto1ExtractTimed, ret_bind, hm_ret, hl_ret]
  · simp only [proto1ExtractTimed, time_bind, hm_ret, hl_time, mergeByDate_length]
    omega

/-- Protocol 2 (`𝒮'`) multi-bit extraction runs in exact linear time `mails.length` (`O(n)`,
`main.tex:532`) with no merge step. -/
theorem proto2ExtractMultiBitsTimed_spec {d : ℕ} {Doc Addr : Type*} [DecidableEq Addr]
    (f : BitVec d × Doc → Bool) (addr1 addr2 : Addr) (N : BitVec d)
    (mails : List (Email Doc Addr)) :
    ⟪proto2ExtractMultiBitsTimed f addr1 addr2 N mails⟫ =
        proto2ExtractMultiBits f addr1 addr2 N mails ∧
      (proto2ExtractMultiBitsTimed f addr1 addr2 N mails).time = mails.length :=
  twoTagExtractLoopTimed_spec f (proto2Addr1 addr1 addr2) N mails

end Papers.arxiv_1506_04502
