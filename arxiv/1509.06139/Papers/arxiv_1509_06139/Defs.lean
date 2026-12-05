module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Gittenberger, Zbigniew
   Gołębiewski, "On the number of lambda terms with prescribed size of their De Bruijn
   representation", arXiv:1509.06139 (v1), https://arxiv.org/abs/1509.06139. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Analytic.Pringsheim

/-!
# De Bruijn Lambda Terms, Weighted Sizes, and Generating Series

This module defines the combinatorial classes and formal ordinary generating series studied in
Gittenberger and Gołębiewski (`arXiv:1509.06139v1`):

1. **Admissible size weights (`SizeWeights`, `IsAdmissible`)**: nonnegative weights
   `(a, b, c, d)` for zeros `0`, successors `S`, abstractions `λ`, and applications satisfying
   Assumption 1 (`1 ≤ a + d`, `1 ≤ b`, `1 ≤ c`, `gcd(b, c, a + d) = 1`),
   instantiated on natural counting (`natWeights`), less-natural counting (`lessNatWeights`),
   binary lambda calculus (`binWeights`), and a zero-application-weight model (`zeroAppWeights`).
2. **De Bruijn terms and subclasses (`DeBruijnTerm`, `weightedSize`, `IsMOpen`, `SuccBounded`)**:
   local finiteness (`Combinatorics.IsLocallyFiniteSize`) of the classes `\cL_∞`, `\cL_m`,
   `\cK_m`, and `\cL_m^{(h)}`.
3. **Generating series and functional equations**: `lInfSeries`, `lSeries`, `kSeries`,
   `lBoundedSeries`, `varSeries`, `varBoundedSeries`, `varTailSeries`, and functional Equations
   (2), (4), (5), and (8).

## Main declarations

- `Papers.arxiv_1509_06139.SizeWeights`, `Papers.arxiv_1509_06139.IsAdmissible`,
  `Papers.arxiv_1509_06139.natWeights`, `Papers.arxiv_1509_06139.lessNatWeights`,
  `Papers.arxiv_1509_06139.binWeights`, `Papers.arxiv_1509_06139.zeroAppWeights`.
- `Papers.arxiv_1509_06139.DeBruijnTerm`, `Papers.arxiv_1509_06139.weightedSize`,
  `Papers.arxiv_1509_06139.IsMOpen`, `Papers.arxiv_1509_06139.SuccBounded`.
- `Papers.arxiv_1509_06139.lInfSeries`, `Papers.arxiv_1509_06139.lSeries`,
  `Papers.arxiv_1509_06139.kSeries`, `Papers.arxiv_1509_06139.lBoundedSeries`.

## Source correspondence

- Definition 1 (`arxiv_ver.tex:93-105`), size definition (`arxiv_ver.tex:122-124`),
  Assumption 1 (`arxiv_ver.tex:141-149`).
- Equations (1)–(2), (4), (5), and (8) (`arxiv_ver.tex:189-284`).

## Implementation notes

Definition 1 (`arxiv_ver.tex:93-105`) verbally describes binding via a flat `λ`-prefix count,
whereas Equations (4) and (8) and the paper's worked examples use standard AST abstraction depth.
-/

public section

open PowerSeries

namespace Papers.arxiv_1509_06139

/-! ### Admissible Size Weights (Assumption 1) -/

/-- Weights `(a, b, c, d)` assigning sizes to zero `0`, successor `S`, abstraction `λ`, and
application in the De Bruijn representation of lambda terms. -/
@[ext]
structure SizeWeights where
  /-- Weight `a` of the zero symbol `0`. -/
  a : ℕ
  /-- Weight `b` of each successor symbol `S`. -/
  b : ℕ
  /-- Weight `c` of each abstraction symbol `λ`. -/
  c : ℕ
  /-- Weight `d` of each application constructor. -/
  d : ℕ
  deriving DecidableEq

/-- Assumption 1 of Gittenberger–Gołębiewski: `1 ≤ a + d`, `1 ≤ b`, `1 ≤ c`, and
`gcd(b, c, a + d) = 1`. -/
class IsAdmissible (w : SizeWeights) : Prop where
  /-- At least one of zero or application has positive weight. -/
  add_pos : 1 ≤ w.a + w.d
  /-- Successor has positive weight. -/
  succ_pos : 1 ≤ w.b
  /-- Abstraction has positive weight. -/
  abs_pos : 1 ≤ w.c
  /-- Aperiodicity: `gcd(b, c, a + d) = 1`. -/
  gcd_eq_one : Nat.gcd w.b (Nat.gcd w.c (w.a + w.d)) = 1

/-- Natural counting weights: `a = b = c = d = 1`. -/
def natWeights : SizeWeights := ⟨1, 1, 1, 1⟩

/-- Less-natural counting weights: `a = 0, b = c = 1, d = 2`. -/
def lessNatWeights : SizeWeights := ⟨0, 1, 1, 2⟩

/-- Binary lambda calculus weights: `b = 1, a = c = d = 2`. -/
def binWeights : SizeWeights := ⟨2, 1, 2, 2⟩

/-- Admissible test weights with `d = 0`: `a = b = c = 1, d = 0`. -/
def zeroAppWeights : SizeWeights := ⟨1, 1, 1, 0⟩

theorem natWeights_def : natWeights = ⟨1, 1, 1, 1⟩ := by rfl
@[simp] theorem natWeights_a : natWeights.a = 1 := by rfl
@[simp] theorem natWeights_b : natWeights.b = 1 := by rfl
@[simp] theorem natWeights_c : natWeights.c = 1 := by rfl
@[simp] theorem natWeights_d : natWeights.d = 1 := by rfl

theorem lessNatWeights_def : lessNatWeights = ⟨0, 1, 1, 2⟩ := by rfl
@[simp] theorem lessNatWeights_a : lessNatWeights.a = 0 := by rfl
@[simp] theorem lessNatWeights_b : lessNatWeights.b = 1 := by rfl
@[simp] theorem lessNatWeights_c : lessNatWeights.c = 1 := by rfl
@[simp] theorem lessNatWeights_d : lessNatWeights.d = 2 := by rfl

theorem binWeights_def : binWeights = ⟨2, 1, 2, 2⟩ := by rfl
@[simp] theorem binWeights_a : binWeights.a = 2 := by rfl
@[simp] theorem binWeights_b : binWeights.b = 1 := by rfl
@[simp] theorem binWeights_c : binWeights.c = 2 := by rfl
@[simp] theorem binWeights_d : binWeights.d = 2 := by rfl

theorem zeroAppWeights_def : zeroAppWeights = ⟨1, 1, 1, 0⟩ := by rfl
@[simp] theorem zeroAppWeights_a : zeroAppWeights.a = 1 := by rfl
@[simp] theorem zeroAppWeights_b : zeroAppWeights.b = 1 := by rfl
@[simp] theorem zeroAppWeights_c : zeroAppWeights.c = 1 := by rfl
@[simp] theorem zeroAppWeights_d : zeroAppWeights.d = 0 := by rfl

instance instIsAdmissibleNat : IsAdmissible natWeights :=
  ⟨by simp, by simp, by simp, by simp⟩

instance instIsAdmissibleLessNat : IsAdmissible lessNatWeights :=
  ⟨by simp, by simp, by simp, by simp⟩

instance instIsAdmissibleBin : IsAdmissible binWeights :=
  ⟨by simp, by simp, by simp, by simp⟩

instance instIsAdmissibleZeroApp : IsAdmissible zeroAppWeights :=
  ⟨by simp, by simp, by simp, by simp⟩

/-! ### De Bruijn Lambda Terms, Scoping, and Local Finiteness -/

/-- Untyped lambda terms in De Bruijn representation, where `var k` encodes De Bruijn index
`k + 1` (written `S^k 0`). -/
inductive DeBruijnTerm : Type
  | var : ℕ → DeBruijnTerm
  | abs : DeBruijnTerm → DeBruijnTerm
  | app : DeBruijnTerm → DeBruijnTerm → DeBruijnTerm
  deriving DecidableEq

/-- Weighted size `|t|` of a De Bruijn lambda term `t` under weights `w = (a, b, c, d)`. -/
def weightedSize (w : SizeWeights) : DeBruijnTerm → ℕ
  | .var k => w.a + w.b * k
  | .abs M => weightedSize w M + w.c
  | .app M N => weightedSize w M + weightedSize w N + w.d

theorem weightedSize_def (w : SizeWeights) (t : DeBruijnTerm) :
    weightedSize w t = match t with
      | .var k => w.a + w.b * k
      | .abs M => weightedSize w M + w.c
      | .app M N => weightedSize w M + weightedSize w N + w.d := by
  cases t <;> rfl

@[simp] theorem weightedSize_var (w : SizeWeights) (k : ℕ) :
    weightedSize w (.var k) = w.a + w.b * k := by rfl

@[simp] theorem weightedSize_abs (w : SizeWeights) (M : DeBruijnTerm) :
    weightedSize w (.abs M) = weightedSize w M + w.c := by rfl

@[simp] theorem weightedSize_app (w : SizeWeights) (M N : DeBruijnTerm) :
    weightedSize w (.app M N) = weightedSize w M + weightedSize w N + w.d := by rfl

/-- `IsMOpen m t` holds when a prefix of `m` abstractions closes `t` (class `\cL_m`). -/
def IsMOpen : ℕ → DeBruijnTerm → Prop
  | m, .var k => k < m
  | m, .abs M => IsMOpen (m + 1) M
  | m, .app M N => IsMOpen m M ∧ IsMOpen m N

theorem isMOpen_def (m : ℕ) (t : DeBruijnTerm) :
    IsMOpen m t ↔ match t with
      | .var k => k < m
      | .abs M => IsMOpen (m + 1) M
      | .app M N => IsMOpen m M ∧ IsMOpen m N := by
  cases t <;> rfl

@[simp] theorem isMOpen_var (m k : ℕ) : IsMOpen m (.var k) ↔ k < m := by rfl
@[simp] theorem isMOpen_abs (m : ℕ) (M : DeBruijnTerm) :
    IsMOpen m (.abs M) ↔ IsMOpen (m + 1) M := by rfl
@[simp] theorem isMOpen_app (m : ℕ) (M N : DeBruijnTerm) :
    IsMOpen m (.app M N) ↔ IsMOpen m M ∧ IsMOpen m N := by rfl

/-- `IsMOpen` is monotone in the bound `m`. -/
theorem IsMOpen.mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {t : DeBruijnTerm}
    (ht : IsMOpen m₁ t) : IsMOpen m₂ t := by
  induction t generalizing m₁ m₂ with
  | var k => exact lt_of_lt_of_le ht hm
  | abs M ih => exact ih (Nat.succ_le_succ hm) ht
  | app M N ihM ihN => exact ⟨ihM hm ht.1, ihN hm ht.2⟩

/-- `SuccBounded h t` holds when every variable `S^k 0` in `t` has fewer than `h` successors
(class `\cL_m^{(h)}` when combined with `IsMOpen m t`). -/
def SuccBounded (h : ℕ) : DeBruijnTerm → Prop
  | .var k => k < h
  | .abs M => SuccBounded h M
  | .app M N => SuccBounded h M ∧ SuccBounded h N

@[simp] theorem succBounded_var (h k : ℕ) : SuccBounded h (.var k) ↔ k < h := by rfl
@[simp] theorem succBounded_abs (h : ℕ) (M : DeBruijnTerm) :
    SuccBounded h (.abs M) ↔ SuccBounded h M := by rfl
@[simp] theorem succBounded_app (h : ℕ) (M N : DeBruijnTerm) :
    SuccBounded h (.app M N) ↔ SuccBounded h M ∧ SuccBounded h N := by rfl

/-- `SuccBounded` is monotone in `h`. -/
theorem SuccBounded.mono {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) {t : DeBruijnTerm}
    (ht : SuccBounded h₁ t) : SuccBounded h₂ t := by
  induction t with
  | var k => exact lt_of_lt_of_le ht hh
  | abs M ih => exact ih ht
  | app M N ihM ihN => exact ⟨ihM ht.1, ihN ht.2⟩

/-- For `h ≤ m`, `IsMOpen m` adds no further restriction beyond `SuccBounded h`. -/
theorem SuccBounded.isMOpen_of_le {h m : ℕ} (hm : h ≤ m) {t : DeBruijnTerm}
    (ht : SuccBounded h t) : IsMOpen m t := by
  induction t generalizing m with
  | var k => exact lt_of_lt_of_le ht hm
  | abs M ih => exact ih (hm.trans (Nat.le_succ m)) ht
  | app M N ihM ihN => exact ⟨ihM hm ht.1, ihN hm ht.2⟩

instance instDecidablePredIsMOpen (m : ℕ) (t : DeBruijnTerm) : Decidable (IsMOpen m t) :=
  match t with
  | .var k => decidable_of_iff (k < m) (isMOpen_var m k).symm
  | .abs M =>
      @decidable_of_iff _ (IsMOpen (m + 1) M) (isMOpen_abs m M).symm
        (instDecidablePredIsMOpen (m + 1) M)
  | .app M N =>
      @decidable_of_iff _ (IsMOpen m M ∧ IsMOpen m N) (isMOpen_app m M N).symm
        (@instDecidableAnd _ _ (instDecidablePredIsMOpen m M) (instDecidablePredIsMOpen m N))

instance instDecidablePredSuccBounded (h : ℕ) (t : DeBruijnTerm) :
    Decidable (SuccBounded h t) :=
  match t with
  | .var k => decidable_of_iff (k < h) (succBounded_var h k).symm
  | .abs M =>
      @decidable_of_iff _ (SuccBounded h M) (succBounded_abs h M).symm
        (instDecidablePredSuccBounded h M)
  | .app M N =>
      @decidable_of_iff _ (SuccBounded h M ∧ SuccBounded h N) (succBounded_app h M N).symm
        (@instDecidableAnd _ _ (instDecidablePredSuccBounded h M)
          (instDecidablePredSuccBounded h N))

/-- Every De Bruijn term has positive weighted size when `0 < w.a` and `w` is admissible. -/
theorem weightedSize_pos_of_a_pos {w : SizeWeights} (ha : 0 < w.a) [hw : IsAdmissible w]
    (t : DeBruijnTerm) : 0 < weightedSize w t := by
  induction t with
  | var k => simp only [weightedSize_var]; omega
  | abs M ih => simp only [weightedSize_abs]; have := hw.abs_pos; omega
  | app M N ihM ihN => simp only [weightedSize_app]; omega

private def boundedTerms (w : SizeWeights) (n : ℕ) : Finset DeBruijnTerm :=
  match n with
  | 0 => { .var 0 }
  | n + 1 =>
    let prev := boundedTerms w n
    ((Finset.range (n + 2)).image DeBruijnTerm.var) ∪
      (prev.image DeBruijnTerm.abs) ∪
      ((prev ×ˢ prev).image fun p ↦ DeBruijnTerm.app p.1 p.2)

private lemma mem_boundedTerms_of_le (w : SizeWeights) [hw : IsAdmissible w] :
    ∀ n t, weightedSize w t ≤ n → t ∈ boundedTerms w n := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | var k =>
      simp only [weightedSize_var] at ht
      have hk : k = 0 := by have hb := hw.succ_pos; nlinarith
      subst hk; simp [boundedTerms]
    | abs M => simp only [weightedSize_abs] at ht; have hc := hw.abs_pos; omega
    | app M N =>
      simp only [weightedSize_app] at ht
      rcases Nat.eq_zero_or_pos w.a with ha0 | ha_pos
      · have hd := hw.add_pos; omega
      · have hM := weightedSize_pos_of_a_pos ha_pos M; omega
  | succ n ih =>
    intro t ht
    simp only [boundedTerms, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_product]
    cases t with
    | var k =>
      left; left; refine ⟨k, ?_, rfl⟩
      simp only [weightedSize_var] at ht
      have hb := hw.succ_pos
      have hbk : k ≤ w.b * k := Nat.le_mul_of_pos_left k hb
      omega
    | abs M =>
      left; right; refine ⟨M, ih M ?_, rfl⟩
      simp only [weightedSize_abs] at ht; have hc := hw.abs_pos; omega
    | app M N =>
      right; refine ⟨(M, N), ⟨ih M ?_, ih N ?_⟩, rfl⟩ <;>
      · simp only [weightedSize_app] at ht
        rcases Nat.eq_zero_or_pos w.a with ha0 | ha_pos
        · have hd := hw.add_pos; omega
        · have hM := weightedSize_pos_of_a_pos ha_pos M
          have hN := weightedSize_pos_of_a_pos ha_pos N
          omega

instance instIsLocallyFiniteSizeWeightedSize (w : SizeWeights) [IsAdmissible w] :
    Combinatorics.IsLocallyFiniteSize (weightedSize w) :=
  ⟨fun n ↦ (boundedTerms w n).finite_toSet.subset fun t ht ↦
    mem_boundedTerms_of_le w n t (le_of_eq (Combinatorics.mem_sizeFiber_iff.mp ht))⟩

instance instIsLocallyFiniteSizeSubtype (w : SizeWeights) [IsAdmissible w]
    (P : DeBruijnTerm → Prop) :
    Combinatorics.IsLocallyFiniteSize (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) :=
  ⟨fun n ↦ by
    have hfin := Combinatorics.IsLocallyFiniteSize.finite (w := weightedSize w) n
    have hsub : Combinatorics.sizeFiber (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n =
        Subtype.val ⁻¹' Combinatorics.sizeFiber (weightedSize w) n := by
      ext x; simp [Combinatorics.mem_sizeFiber_iff]
    rw [hsub]
    exact hfin.preimage Subtype.val_injective.injOn⟩

/-- Number `L_{∞,n}` of De Bruijn lambda terms of size `n`. -/
noncomputable def lInfCount (w : SizeWeights) (n : ℕ) : ℕ :=
  Combinatorics.countingSeq (weightedSize w) n

/-- Number `L_{m,n}` of `m`-open De Bruijn lambda terms of size `n`. -/
noncomputable def lCount (w : SizeWeights) (m n : ℕ) : ℕ :=
  Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // IsMOpen m t} ↦ weightedSize w t.1) n

/-- Number `K_{m,n}` of non-`m`-open De Bruijn lambda terms of size `n`. -/
noncomputable def kCount (w : SizeWeights) (m n : ℕ) : ℕ :=
  Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // ¬ IsMOpen m t} ↦ weightedSize w t.1) n

/-- Number `L_{m,n}^{(h)}` of `m`-open De Bruijn lambda terms of size `n` with successor chains of
length `< h`. -/
noncomputable def lBoundedCount (w : SizeWeights) (h m n : ℕ) : ℕ :=
  Combinatorics.countingSeq
    (fun t : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t} ↦ weightedSize w t.1) n

/-! ### Formal Ordinary Generating Series -/

/-- The generating series `L_∞(z)` of all De Bruijn lambda terms. -/
noncomputable def lInfSeries (w : SizeWeights) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ (weightedSize w)

/-- The generating series `L_m(z)` of `m`-open De Bruijn lambda terms. -/
noncomputable def lSeries (w : SizeWeights) (m : ℕ) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ (fun t : {t : DeBruijnTerm // IsMOpen m t} ↦ weightedSize w t.1)

/-- The generating series `K_m(z)` of De Bruijn lambda terms in `\cK_m = \cL_∞ \ \cL_m`. -/
noncomputable def kSeries (w : SizeWeights) (m : ℕ) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ (fun t : {t : DeBruijnTerm // ¬ IsMOpen m t} ↦ weightedSize w t.1)

/-- The generating series `L_m^{(h)}(z)` of `m`-open terms with `< h` successors per variable. -/
noncomputable def lBoundedSeries (w : SizeWeights) (h m : ℕ) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ
    (fun t : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t} ↦ weightedSize w t.1)

/-- Generating series of all De Bruijn variables `S^k 0`: `z^a ∑_{j ≥ 0} z^{b j}`. -/
noncomputable def varSeries (w : SizeWeights) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ (fun k : ℕ ↦ w.a + w.b * k)

/-- Generating series of `m`-bounded variables: `z^a ∑_{j=0}^{m-1} z^{b j}`. -/
noncomputable def varBoundedSeries (w : SizeWeights) (m : ℕ) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ (fun k : Fin m ↦ w.a + w.b * k.1)

/-- Tail variable generating series: `z^a ∑_{j ≥ m} z^{b j}`. -/
noncomputable def varTailSeries (w : SizeWeights) (m : ℕ) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ (fun k : {k : ℕ // m ≤ k} ↦ w.a + w.b * k.1)

theorem lInfCount_def (w : SizeWeights) (n : ℕ) :
    lInfCount w n = Combinatorics.countingSeq (weightedSize w) n := by rfl

theorem lCount_def (w : SizeWeights) (m n : ℕ) :
    lCount w m n =
      Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // IsMOpen m t} ↦
        weightedSize w t.1) n := by rfl

theorem kCount_def (w : SizeWeights) (m n : ℕ) :
    kCount w m n =
      Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // ¬ IsMOpen m t} ↦
        weightedSize w t.1) n := by rfl

theorem lBoundedCount_def (w : SizeWeights) (h m n : ℕ) :
    lBoundedCount w h m n = Combinatorics.countingSeq
      (fun t : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t} ↦
        weightedSize w t.1) n := by rfl

theorem lInfSeries_def (w : SizeWeights) :
    lInfSeries w = Combinatorics.ogf ℝ (weightedSize w) := by rfl

theorem lSeries_def (w : SizeWeights) (m : ℕ) :
    lSeries w m = Combinatorics.ogf ℝ (fun t : {t : DeBruijnTerm // IsMOpen m t} ↦
      weightedSize w t.1) := by rfl

theorem kSeries_def (w : SizeWeights) (m : ℕ) :
    kSeries w m = Combinatorics.ogf ℝ (fun t : {t : DeBruijnTerm // ¬ IsMOpen m t} ↦
      weightedSize w t.1) := by rfl

theorem lBoundedSeries_def (w : SizeWeights) (h m : ℕ) :
    lBoundedSeries w h m = Combinatorics.ogf ℝ
      (fun t : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t} ↦
        weightedSize w t.1) := by rfl

theorem varSeries_def (w : SizeWeights) :
    varSeries w = Combinatorics.ogf ℝ (fun k : ℕ ↦ w.a + w.b * k) := by rfl

theorem varBoundedSeries_def (w : SizeWeights) (m : ℕ) :
    varBoundedSeries w m = Combinatorics.ogf ℝ (fun k : Fin m ↦ w.a + w.b * k.1) := by rfl

theorem varTailSeries_def (w : SizeWeights) (m : ℕ) :
    varTailSeries w m = Combinatorics.ogf ℝ (fun k : {k : ℕ // m ≤ k} ↦ w.a + w.b * k.1) := by rfl

@[simp] theorem coeff_lInfSeries (w : SizeWeights) (n : ℕ) :
    coeff n (lInfSeries w) = (lInfCount w n : ℝ) := by
  simp [lInfSeries_def, lInfCount]

@[simp] theorem coeff_lSeries (w : SizeWeights) (m n : ℕ) :
    coeff n (lSeries w m) = (lCount w m n : ℝ) := by
  simp [lSeries_def, lCount]

@[simp] theorem coeff_kSeries (w : SizeWeights) (m n : ℕ) :
    coeff n (kSeries w m) = (kCount w m n : ℝ) := by
  simp [kSeries_def, kCount]

@[simp] theorem coeff_lBoundedSeries (w : SizeWeights) (h m n : ℕ) :
    coeff n (lBoundedSeries w h m) = (lBoundedCount w h m n : ℝ) := by
  simp [lBoundedSeries_def, lBoundedCount]

private lemma hasNonnegCoeffs_ogf {α : Type*} (w₀ : α → ℕ) :
    HasNonnegCoeffs (Combinatorics.ogf ℝ w₀) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [Combinatorics.coeff_ogf]; exact Nat.cast_nonneg _

instance instHasNonnegCoeffsLInf (w : SizeWeights) : HasNonnegCoeffs (lInfSeries w) := by
  rw [lInfSeries_def]; exact hasNonnegCoeffs_ogf _

instance instHasNonnegCoeffsL (w : SizeWeights) (m : ℕ) : HasNonnegCoeffs (lSeries w m) := by
  rw [lSeries_def]; exact hasNonnegCoeffs_ogf _

instance instHasNonnegCoeffsK (w : SizeWeights) (m : ℕ) : HasNonnegCoeffs (kSeries w m) := by
  rw [kSeries_def]; exact hasNonnegCoeffs_ogf _

instance instHasNonnegCoeffsLBounded (w : SizeWeights) (h m : ℕ) :
    HasNonnegCoeffs (lBoundedSeries w h m) := by
  rw [lBoundedSeries_def]; exact hasNonnegCoeffs_ogf _

instance instHasNonnegCoeffsVar (w : SizeWeights) : HasNonnegCoeffs (varSeries w) := by
  rw [varSeries]; exact hasNonnegCoeffs_ogf _

instance instHasNonnegCoeffsVarBounded (w : SizeWeights) (m : ℕ) :
    HasNonnegCoeffs (varBoundedSeries w m) := by
  rw [varBoundedSeries]; exact hasNonnegCoeffs_ogf _

instance instHasNonnegCoeffsVarTail (w : SizeWeights) (m : ℕ) :
    HasNonnegCoeffs (varTailSeries w m) := by
  rw [varTailSeries]; exact hasNonnegCoeffs_ogf _

private lemma isLocallyFiniteSize_var (w : SizeWeights) [hw : IsAdmissible w] :
    Combinatorics.IsLocallyFiniteSize (fun k : ℕ ↦ w.a + w.b * k) :=
  .of_injective fun _ _ h ↦ mul_left_cancel₀ (Nat.ne_of_gt hw.succ_pos) (Nat.add_left_cancel h)

private lemma isLocallyFiniteSize_varTail (w : SizeWeights) [hw : IsAdmissible w] (m : ℕ) :
    Combinatorics.IsLocallyFiniteSize (fun k : {k : ℕ // m ≤ k} ↦ w.a + w.b * k.1) :=
  .of_injective fun _ _ h ↦
    Subtype.ext (mul_left_cancel₀ (Nat.ne_of_gt hw.succ_pos) (Nat.add_left_cancel h))

/-- Explicit coefficient formula for `varSeries w`. -/
theorem coeff_varSeries (w : SizeWeights) [hw : IsAdmissible w] (n : ℕ) :
    coeff n (varSeries w) = if w.a ≤ n ∧ w.b ∣ (n - w.a) then 1 else 0 := by
  classical
  have := isLocallyFiniteSize_var w
  have hb : 0 < w.b := hw.succ_pos
  rw [varSeries, Combinatorics.coeff_ogf]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h.2
    have huniv : Combinatorics.sizeFiber (fun j : ℕ ↦ w.a + w.b * j) n = {k} := by
      ext j; simp only [Combinatorics.mem_sizeFiber_iff, Set.mem_singleton_iff]
      constructor
      · intro hj
        have heq : w.b * j = w.b * k := by omega
        exact mul_left_cancel₀ hb.ne' heq
      · rintro rfl; omega
    rw [Combinatorics.countingSeq_def, huniv, Set.ncard_singleton]; norm_num
  · rw [Combinatorics.countingSeq_eq_zero_of_forall_ne]
    · norm_num
    · intro k hk; apply h; refine ⟨by omega, k, by omega⟩

/-- Explicit finite-sum formula for `varBoundedSeries w m`. -/
theorem varBoundedSeries_eq_sum (w : SizeWeights) (m : ℕ) :
    varBoundedSeries w m = ∑ j ∈ Finset.range m, (X : PowerSeries ℝ) ^ (w.a + w.b * j) := by
  induction m with
  | zero => simp [varBoundedSeries]
  | succ m ih =>
    have : Combinatorics.IsLocallyFiniteSize (fun k : Fin m ↦ w.a + w.b * k.1) := inferInstance
    let e : Fin (m + 1) ≃ Fin m ⊕ Unit :=
      ⟨fun i ↦ if hi : i.1 < m then Sum.inl ⟨i.1, hi⟩ else Sum.inr (),
       Sum.elim (fun i ↦ i.castSucc) (fun _ ↦ ⟨m, Nat.lt_succ_self m⟩),
       fun i ↦ by
         by_cases hi : i.1 < m
         · simp only [hi, ↓reduceDIte]; rfl
         · have him : i.1 = m := by omega
           simp only [hi, ↓reduceDIte]; exact Fin.ext him.symm,
       fun x ↦ by
         rcases x with i | ⟨⟩
         · simp
         · simp⟩
    have he : ∀ x : Fin (m + 1), Sum.elim (fun k : Fin m ↦ w.a + w.b * k.1)
        (fun _ : Unit ↦ w.a + w.b * m) (e x) = w.a + w.b * x.1 := fun x ↦ by
      by_cases hx : x.1 < m
      · simp [e, hx]
      · have hxm : x.1 = m := by omega
        simp [e, hxm]
    rw [varBoundedSeries, Combinatorics.ogf_congr_equiv e he,
      Combinatorics.ogf_sumElim, ← varBoundedSeries, ih, Finset.sum_range_succ]
    congr 1
    ext n
    rw [Combinatorics.coeff_ogf, coeff_X_pow]
    have hunit : ∀ k : ℕ, Combinatorics.countingSeq (fun _ : Unit ↦ k) n = if n = k then 1 else 0 :=
      fun k ↦ by
        split_ifs with hnk
        · subst hnk
          have hset : Combinatorics.sizeFiber (fun _ : Unit ↦ n) n = Set.univ := by ext; simp
          rw [Combinatorics.countingSeq_def, hset, Set.ncard_univ, Nat.card_unique]
        · exact Combinatorics.countingSeq_eq_zero_of_forall_ne fun _ h ↦ hnk h.symm
    rw [hunit]
    split_ifs <;> simp

/-- Explicit coefficient formula for `varTailSeries w m`. -/
theorem coeff_varTailSeries (w : SizeWeights) [hw : IsAdmissible w] (m n : ℕ) :
    coeff n (varTailSeries w m) =
      if w.a + w.b * m ≤ n ∧ w.b ∣ (n - w.a) then 1 else 0 := by
  classical
  have := isLocallyFiniteSize_varTail w m
  have hb : 0 < w.b := hw.succ_pos
  rw [varTailSeries, Combinatorics.coeff_ogf]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h.2
    have hmk : m ≤ k := by
      have : w.b * m ≤ w.b * k := by omega
      exact Nat.le_of_mul_le_mul_left this hb
    have huniv : Combinatorics.sizeFiber (fun j : {j : ℕ // m ≤ j} ↦ w.a + w.b * j.1) n =
        {⟨k, hmk⟩} := by
      ext j; simp only [Combinatorics.mem_sizeFiber_iff, Set.mem_singleton_iff]
      constructor
      · intro hj
        have heq : w.b * j.1 = w.b * k := by omega
        exact Subtype.ext (mul_left_cancel₀ hb.ne' heq)
      · rintro rfl; dsimp only; omega
    rw [Combinatorics.countingSeq_def, huniv, Set.ncard_singleton]; norm_num
  · rw [Combinatorics.countingSeq_eq_zero_of_forall_ne]
    · norm_num
    · intro k hk
      have hmul : w.b * m ≤ w.b * k.1 := Nat.mul_le_mul_left w.b k.2
      have hk_eq : w.a + w.b * k.1 = n := hk
      apply h
      exact ⟨by omega, k.1, by omega⟩

theorem varSeries_eq_varBounded_add_tail (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    varSeries w = varBoundedSeries w m + varTailSeries w m := by
  have := isLocallyFiniteSize_var w
  have := isLocallyFiniteSize_varTail w m
  let e : ℕ ≃ Fin m ⊕ {k : ℕ // m ≤ k} :=
    ⟨fun k ↦ if hk : k < m then Sum.inl ⟨k, hk⟩ else Sum.inr ⟨k, Nat.le_of_not_lt hk⟩,
     Sum.elim (fun k ↦ k.1) (fun k ↦ k.1),
     fun k ↦ by by_cases hk : k < m <;> simp [hk],
     fun x ↦ by rcases x with k | k <;> simp [k.2]⟩
  have he : ∀ k : ℕ, Sum.elim (fun k : Fin m ↦ w.a + w.b * k.1)
      (fun k : {k : ℕ // m ≤ k} ↦ w.a + w.b * k.1) (e k) = w.a + w.b * k := fun k ↦ by
    by_cases hk : k < m <;> simp [e, hk]
  rw [varSeries, Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_sumElim]
  rfl

theorem one_sub_X_pow_mul_varSeries (w : SizeWeights) [hw : IsAdmissible w] :
    (1 - (X : PowerSeries ℝ) ^ w.b) * varSeries w = (X : PowerSeries ℝ) ^ w.a := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow, coeff_varSeries]
  have hb : 0 < w.b := hw.succ_pos
  by_cases hna : w.a ≤ n
  · by_cases hnab : w.a + w.b ≤ n
    · have hbn : w.b ≤ n := by omega
      have hne : n ≠ w.a := by omega
      have ha_sub : w.a ≤ n - w.b := by omega
      have hdvd : w.b ∣ (n - w.b - w.a) ↔ w.b ∣ (n - w.a) := by
        have : n - w.a = (n - w.b - w.a) + w.b := by omega
        rw [this, Nat.dvd_add_self_right]
      simp only [hbn, ↓reduceIte, coeff_varSeries, hna, ha_sub, hdvd, hne, true_and]
      split_ifs <;> norm_num
    · have hterm2 : (if w.b ≤ n then coeff (n - w.b) (varSeries w) else 0) = 0 := by
        split_ifs with hbn
        · rw [coeff_varSeries]
          have hnot : ¬w.a ≤ n - w.b := by omega
          simp [hnot]
        · rfl
      rw [hterm2, sub_zero]
      have hdvd_iff : w.b ∣ (n - w.a) ↔ n = w.a := by
        constructor
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · omega
          · have : w.b * (k + 1) ≥ w.b := Nat.le_mul_of_pos_right w.b (Nat.succ_pos k)
            omega
        · rintro rfl; simp
      by_cases heq : n = w.a
      · subst heq; simp
      · have hnot : ¬(w.a ≤ n ∧ w.b ∣ (n - w.a)) := fun ⟨_, hd⟩ ↦ heq (hdvd_iff.mp hd)
        simp [hnot, heq]
  · have hne : n ≠ w.a := by omega
    have hnot1 : ¬(w.a ≤ n ∧ w.b ∣ (n - w.a)) := fun h ↦ hna h.1
    have hterm2 : (if w.b ≤ n then coeff (n - w.b) (varSeries w) else 0) = 0 := by
      split_ifs with hbn
      · rw [coeff_varSeries]
        have : ¬w.a ≤ n - w.b := by omega
        simp [this]
      · rfl
    simp [hnot1, hterm2, hne]

theorem one_sub_X_pow_mul_varBoundedSeries (w : SizeWeights) (m : ℕ) :
    (1 - (X : PowerSeries ℝ) ^ w.b) * varBoundedSeries w m =
      (X : PowerSeries ℝ) ^ w.a * (1 - (X : PowerSeries ℝ) ^ (w.b * m)) := by
  rw [varBoundedSeries_eq_sum]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]
    ring

theorem one_sub_X_pow_mul_varTailSeries (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    (1 - (X : PowerSeries ℝ) ^ w.b) * varTailSeries w m =
      (X : PowerSeries ℝ) ^ (w.a + w.b * m) := by
  have h := congrArg ((1 - (X : PowerSeries ℝ) ^ w.b) * ·)
    (varSeries_eq_varBounded_add_tail w m)
  rw [one_sub_X_pow_mul_varSeries, mul_add, one_sub_X_pow_mul_varBoundedSeries] at h
  rw [pow_add]
  linear_combination -h

/-! ### Functional Equations for `L_∞`, `L_m`, `K_m`, and `L_m^{(h)}` -/

private lemma ogf_shift_const {α : Type*} (c : ℕ) (w₀ : α → ℕ)
    [Combinatorics.IsLocallyFiniteSize w₀] :
    Combinatorics.ogf ℝ (fun x : α ↦ w₀ x + c) =
      (X : PowerSeries ℝ) ^ c * Combinatorics.ogf ℝ w₀ := by
  let e : α ≃ Unit × α := ⟨fun x ↦ ((), x), fun p ↦ p.2, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have he : ∀ x : α, Combinatorics.prodSize (fun _ : Unit ↦ c) w₀ (e x) = w₀ x + c :=
    fun x ↦ by simp [e, Nat.add_comm]
  have : Combinatorics.IsLocallyFiniteSize (fun _ : Unit ↦ c) := inferInstance
  rw [Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_prodSize]
  congr 1
  ext n
  rw [Combinatorics.coeff_ogf, coeff_X_pow]
  split_ifs with hn
  · subst hn
    have hset : Combinatorics.sizeFiber (fun _ : Unit ↦ n) n = Set.univ := by ext; simp
    rw [Combinatorics.countingSeq_def, hset, Set.ncard_univ, Nat.card_unique]; norm_num
  · rw [Combinatorics.countingSeq_eq_zero_of_forall_ne fun _ h ↦ hn h.symm]; norm_num

private lemma isLocallyFiniteSize_shift {α : Type*} (w₀ : α → ℕ) (c : ℕ)
    [Combinatorics.IsLocallyFiniteSize w₀] :
    Combinatorics.IsLocallyFiniteSize (fun x : α ↦ w₀ x + c) :=
  ⟨fun n ↦ by
    rcases lt_or_ge n c with h | h
    · have hem : Combinatorics.sizeFiber (fun x : α ↦ w₀ x + c) n = ∅ :=
        Combinatorics.sizeFiber_eq_empty_iff.mpr fun _ hx ↦ by
          change w₀ _ + c = n at hx; omega
      rw [hem]; exact Set.finite_empty
    · have hsub : Combinatorics.sizeFiber (fun x : α ↦ w₀ x + c) n =
          Combinatorics.sizeFiber w₀ (n - c) := by
        ext p; simp only [Combinatorics.mem_sizeFiber_iff]; omega
      rw [hsub]; exact Combinatorics.IsLocallyFiniteSize.finite (n - c)⟩

/-- Equation (2) (`arxiv_ver.tex:198`):
`L_∞(z) = varSeries + z^c L_∞(z) + z^d L_∞(z)^2`. -/
theorem lInfSeries_eq (w : SizeWeights) [IsAdmissible w] :
    lInfSeries w =
      varSeries w + (X : PowerSeries ℝ) ^ w.c * lInfSeries w +
        (X : PowerSeries ℝ) ^ w.d * (lInfSeries w) ^ 2 := by
  let e : DeBruijnTerm ≃ ℕ ⊕ (DeBruijnTerm ⊕ (DeBruijnTerm × DeBruijnTerm)) :=
    ⟨fun t ↦ match t with
      | .var k => Sum.inl k
      | .abs M => Sum.inr (Sum.inl M)
      | .app M N => Sum.inr (Sum.inr (M, N)),
     Sum.elim DeBruijnTerm.var (Sum.elim DeBruijnTerm.abs fun p ↦ DeBruijnTerm.app p.1 p.2),
     fun t ↦ by cases t <;> rfl,
     fun x ↦ by rcases x with k | M | ⟨M, N⟩ <;> rfl⟩
  let w₁ : ℕ → ℕ := fun k ↦ w.a + w.b * k
  let w₂ : DeBruijnTerm → ℕ := fun M ↦ weightedSize w M + w.c
  let w₃ : DeBruijnTerm × DeBruijnTerm → ℕ :=
    fun p ↦ Combinatorics.prodSize (weightedSize w) (weightedSize w) p + w.d
  have := isLocallyFiniteSize_var w
  have := isLocallyFiniteSize_shift (weightedSize w) w.c
  have := isLocallyFiniteSize_shift
    (Combinatorics.prodSize (weightedSize w) (weightedSize w)) w.d
  have he : ∀ t : DeBruijnTerm, Sum.elim w₁ (Sum.elim w₂ w₃) (e t) = weightedSize w t := fun t ↦ by
    cases t <;> simp [e, w₁, w₂, w₃]
  have h1 : Combinatorics.ogf ℝ w₁ = varSeries w := by rfl
  have h2 : Combinatorics.ogf ℝ w₂ = (X : PowerSeries ℝ) ^ w.c * lInfSeries w :=
    ogf_shift_const w.c (weightedSize w)
  have h3 : Combinatorics.ogf ℝ w₃ = (X : PowerSeries ℝ) ^ w.d * (lInfSeries w) ^ 2 := by
    rw [show Combinatorics.ogf ℝ w₃ = (X : PowerSeries ℝ) ^ w.d *
        Combinatorics.ogf ℝ (Combinatorics.prodSize (weightedSize w) (weightedSize w)) from
      ogf_shift_const w.d _, Combinatorics.ogf_prodSize, sq]; rfl
  conv_lhs =>
    rw [lInfSeries_def, Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_sumElim,
      Combinatorics.ogf_sumElim, h1, h2, h3]
  rw [add_assoc]

/-- Decomposition `\cL_∞ = \cL_m ⊔ \cK_m` at the level of generating series. -/
theorem lSeries_add_kSeries (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    lSeries w m + kSeries w m = lInfSeries w := by
  let e : DeBruijnTerm ≃ {t : DeBruijnTerm // IsMOpen m t} ⊕ {t : DeBruijnTerm // ¬ IsMOpen m t} :=
    ⟨fun t ↦ if ht : IsMOpen m t then Sum.inl ⟨t, ht⟩ else Sum.inr ⟨t, ht⟩,
     Sum.elim Subtype.val Subtype.val,
     fun t ↦ by by_cases ht : IsMOpen m t <;> simp [ht],
     fun x ↦ by rcases x with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp [ht]⟩
  have he : ∀ t : DeBruijnTerm,
      Sum.elim (fun x : {t // IsMOpen m t} ↦ weightedSize w x.1)
        (fun x : {t // ¬ IsMOpen m t} ↦ weightedSize w x.1) (e t) = weightedSize w t := fun t ↦ by
    by_cases ht : IsMOpen m t <;> simp [e, ht]
  rw [lInfSeries_def, Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_sumElim]
  rfl

/-- `K_m(z) = L_∞(z) - L_m(z)`. -/
theorem kSeries_eq_lInf_sub_lSeries (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    kSeries w m = lInfSeries w - lSeries w m :=
  eq_sub_of_add_eq' (lSeries_add_kSeries w m)

/-- Equation (4) (`arxiv_ver.tex:241`):
`L_m(z) = varBoundedSeries w m + z^c L_{m+1}(z) + z^d L_m(z)^2`. -/
theorem lSeries_eq (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    lSeries w m =
      varBoundedSeries w m + (X : PowerSeries ℝ) ^ w.c * lSeries w (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * (lSeries w m) ^ 2 := by
  let T := {t : DeBruijnTerm // IsMOpen m t}
  let T₁ := {t : DeBruijnTerm // IsMOpen (m + 1) t}
  let e : T ≃ Fin m ⊕ (T₁ ⊕ (T × T)) :=
    ⟨fun ⟨t, ht⟩ ↦ match t, ht with
      | .var k, hk => Sum.inl ⟨k, hk⟩
      | .abs M, hM => Sum.inr (Sum.inl ⟨M, hM⟩)
      | .app M N, hMN => Sum.inr (Sum.inr (⟨M, hMN.1⟩, ⟨N, hMN.2⟩)),
     Sum.elim (fun k ↦ ⟨.var k.1, k.2⟩)
       (Sum.elim (fun M ↦ ⟨.abs M.1, M.2⟩) fun p ↦ ⟨.app p.1.1 p.2.1, p.1.2, p.2.2⟩),
     fun ⟨t, ht⟩ ↦ by cases t <;> rfl,
     fun x ↦ by rcases x with k | M | ⟨M, N⟩ <;> rfl⟩
  let w₁ : Fin m → ℕ := fun k ↦ w.a + w.b * k.1
  let w₂ : T₁ → ℕ := fun M ↦ weightedSize w M.1 + w.c
  let w₃ : T × T → ℕ :=
    fun p ↦ Combinatorics.prodSize (fun M : T ↦ weightedSize w M.1)
      (fun N : T ↦ weightedSize w N.1) p + w.d
  have := isLocallyFiniteSize_shift (fun M : T₁ ↦ weightedSize w M.1) w.c
  have := isLocallyFiniteSize_shift
    (Combinatorics.prodSize (fun M : T ↦ weightedSize w M.1) (fun N : T ↦ weightedSize w N.1)) w.d
  have he : ∀ x : T, Sum.elim w₁ (Sum.elim w₂ w₃) (e x) = weightedSize w x.1 := by
    rintro ⟨t, ht⟩; cases t <;> simp [e, w₁, w₂, w₃]
  have h1 : Combinatorics.ogf ℝ w₁ = varBoundedSeries w m := by rfl
  have h2 : Combinatorics.ogf ℝ w₂ = (X : PowerSeries ℝ) ^ w.c * lSeries w (m + 1) :=
    ogf_shift_const w.c _
  have h3 : Combinatorics.ogf ℝ w₃ = (X : PowerSeries ℝ) ^ w.d * (lSeries w m) ^ 2 := by
    rw [show Combinatorics.ogf ℝ w₃ = (X : PowerSeries ℝ) ^ w.d *
        Combinatorics.ogf ℝ (Combinatorics.prodSize (fun M : T ↦ weightedSize w M.1)
          (fun N : T ↦ weightedSize w N.1)) from ogf_shift_const w.d _,
      Combinatorics.ogf_prodSize, sq]; rfl
  conv_lhs =>
    rw [lSeries_def, Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_sumElim,
      Combinatorics.ogf_sumElim, h1, h2, h3]
  rw [add_assoc]

/-- Equation (5) (`arxiv_ver.tex:248`):
`K_m(z) = varTailSeries w m + z^c K_{m+1}(z) + z^d K_m(z) L_∞(z) + z^d K_m(z) L_m(z)`. -/
theorem kSeries_eq (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    kSeries w m =
      varTailSeries w m + (X : PowerSeries ℝ) ^ w.c * kSeries w (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * kSeries w m * lInfSeries w +
        (X : PowerSeries ℝ) ^ w.d * kSeries w m * lSeries w m := by
  have hdiff := kSeries_eq_lInf_sub_lSeries w m
  have h1 := lInfSeries_eq w
  have h2 := lSeries_eq w m
  have h3 := varSeries_eq_varBounded_add_tail w m
  have h4 := lSeries_add_kSeries w m
  have h5 := lSeries_add_kSeries w (m + 1)
  linear_combination hdiff + h1 - h2 + h3 - (X : PowerSeries ℝ) ^ w.c * h5 -
    (X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m) * h4

/-- Equation (8) (`arxiv_ver.tex:278-283`) in unified `min` form:
`L_m^{(h)}(z) = varBounded (min m h) + z^c L_{min (m+1) h}^{(h)}(z) + z^d (L_m^{(h)}(z))^2`. -/
theorem lBoundedSeries_eq (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    lBoundedSeries w h m =
      varBoundedSeries w (min m h) +
        (X : PowerSeries ℝ) ^ w.c * lBoundedSeries w h (min (m + 1) h) +
        (X : PowerSeries ℝ) ^ w.d * (lBoundedSeries w h m) ^ 2 := by
  let B (r : ℕ) := {t : DeBruijnTerm // IsMOpen r t ∧ SuccBounded h t}
  let e : B m ≃ Fin (min m h) ⊕ (B (min (m + 1) h) ⊕ (B m × B m)) :=
    ⟨fun ⟨t, ht1, ht2⟩ ↦ match t, ht1, ht2 with
      | .var k, hk1, hk2 => Sum.inl ⟨k, lt_min hk1 hk2⟩
      | .abs M, hM1, hM2 => Sum.inr (Sum.inl ⟨M, by
          by_cases hm : m + 1 ≤ h
          · rw [min_eq_left hm]; exact hM1
          · rw [min_eq_right (le_of_not_ge hm)]
            rw [succBounded_abs] at hM2
            exact hM2.isMOpen_of_le (le_refl h), hM2⟩)
      | .app M N, hMN1, hMN2 =>
          Sum.inr (Sum.inr (⟨M, hMN1.1, hMN2.1⟩, ⟨N, hMN1.2, hMN2.2⟩)),
     Sum.elim (fun k ↦ ⟨.var k.1, lt_of_lt_of_le k.2 (min_le_left _ _),
          lt_of_lt_of_le k.2 (min_le_right _ _)⟩)
       (Sum.elim (fun M ↦ ⟨.abs M.1, by
          simp only [isMOpen_abs]
          exact M.2.1.mono (by omega), M.2.2⟩)
          fun p ↦ ⟨.app p.1.1 p.2.1, ⟨p.1.2.1, p.2.2.1⟩, ⟨p.1.2.2, p.2.2.2⟩⟩),
     fun ⟨t, ht1, ht2⟩ ↦ by cases t <;> rfl,
     fun x ↦ by
       rcases x with k | ⟨M, hM1, hM2⟩ | ⟨⟨M, hM1, hM2⟩, ⟨N, hN1, hN2⟩⟩
       · rfl
       · apply congrArg Sum.inr; simp
       · rfl⟩
  let w₁ : Fin (min m h) → ℕ := fun k ↦ w.a + w.b * k.1
  let w₂ : B (min (m + 1) h) → ℕ := fun M ↦ weightedSize w M.1 + w.c
  let w₃ : B m × B m → ℕ :=
    fun p ↦ Combinatorics.prodSize (fun M : B m ↦ weightedSize w M.1)
      (fun N : B m ↦ weightedSize w N.1) p + w.d
  have := isLocallyFiniteSize_shift (fun M : B (min (m + 1) h) ↦ weightedSize w M.1) w.c
  have := isLocallyFiniteSize_shift
    (Combinatorics.prodSize (fun M : B m ↦ weightedSize w M.1)
      (fun N : B m ↦ weightedSize w N.1)) w.d
  have he : ∀ x : B m, Sum.elim w₁ (Sum.elim w₂ w₃) (e x) = weightedSize w x.1 := by
    rintro ⟨t, ht1, ht2⟩; cases t <;> simp [e, w₁, w₂, w₃]
  have h1 : Combinatorics.ogf ℝ w₁ = varBoundedSeries w (min m h) := by rfl
  have h2 : Combinatorics.ogf ℝ w₂ =
      (X : PowerSeries ℝ) ^ w.c * lBoundedSeries w h (min (m + 1) h) :=
    ogf_shift_const w.c _
  have h3 : Combinatorics.ogf ℝ w₃ =
      (X : PowerSeries ℝ) ^ w.d * (lBoundedSeries w h m) ^ 2 := by
    rw [show Combinatorics.ogf ℝ w₃ = (X : PowerSeries ℝ) ^ w.d *
        Combinatorics.ogf ℝ (Combinatorics.prodSize (fun M : B m ↦ weightedSize w M.1)
          (fun N : B m ↦ weightedSize w N.1)) from ogf_shift_const w.d _,
      Combinatorics.ogf_prodSize, sq]; rfl
  conv_lhs =>
    rw [lBoundedSeries_def, Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_sumElim,
      Combinatorics.ogf_sumElim, h1, h2, h3]
  rw [add_assoc]

/-- For `m ≥ h`, `L_m^{(h)}(z) = L_h^{(h)}(z)`. -/
theorem lBoundedSeries_eq_of_le (w : SizeWeights) {h m : ℕ} (hm : h ≤ m) :
    lBoundedSeries w h m = lBoundedSeries w h h := by
  let e : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t} ≃
      {t : DeBruijnTerm // IsMOpen h t ∧ SuccBounded h t} :=
    ⟨fun ⟨t, _, ht2⟩ ↦ ⟨t, ht2.isMOpen_of_le (le_refl h), ht2⟩,
     fun ⟨t, ht1, ht2⟩ ↦ ⟨t, ht1.mono hm, ht2⟩,
     fun ⟨t, _, _⟩ ↦ rfl,
     fun ⟨t, _, _⟩ ↦ rfl⟩
  exact Combinatorics.ogf_congr_equiv e fun _ ↦ rfl

end Papers.arxiv_1509_06139
