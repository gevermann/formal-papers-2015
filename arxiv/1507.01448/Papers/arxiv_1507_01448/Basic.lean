module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Bae Jun, J. Kavikumar, Muhmmad Akram,
   "Characterizations of Fuzzy Fated Filters of $R_0$-algebras Based on Fuzzy Points",
   arXiv:1507.01448 (v1), https://arxiv.org/abs/1507.01448. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.R0Algebra
public import PaperLib.Logic.ManyValued.CompositionalInference

/-!
# Filters, Fated Filters, Fuzzy Points, and $(\in, \in \vee q_k)$-Fuzzy Fated Filters

This module formalizes the foundational definitions and preliminary results of Sections 2 and 3 of
Jun, Kavikumar, and Akram (`arXiv:1507.01448v1`):

1. Filters (`IsFilter`) and fated filters (`IsFatedFilter`, `FatedFilter`) on an $R_0$-algebra $L$,
   including their complete lattice structure `FatedFilter.instCompleteLattice` and the
   characterizations in Lemma 3.1 (`isFatedFilter_iff_himp_trans`) and Lemma 3.2
   (`isFatedFilter_iff_peirce`).
2. Fuzzy filters (`IsFuzzyFilter`), Theorem 2.2 (`isFuzzyFilter_iff_top_himp`), level subsets
   `levelSet`, and the level-set characterization `isFuzzyFilter_iff_levelSet`.
3. Fuzzy points (`FuzzyPoint`), membership `BelongTo` ($x_t \in \mu$), quasi-coincidence
   `QuasiCoincident` ($x_t \, q \, \mu$), generalized quasi-coincidence `QuasiCoincidentK`
   ($x_t \, q_k \, \mu$), `BelongOrQuasiK` ($x_t \, (\in \vee q_k) \, \mu$), and Definition 3.3
   defining $(\in, \in \vee q_k)$-fuzzy fated filters (`IsInOrQuasiKFuzzyFatedFilter`) and
   strong $(\in, \in \vee q_k)$-fuzzy fated filters (`IsStrongInOrQuasiKFuzzyFatedFilter`).

## Main declarations

- `Papers.arxiv_1507_01448.IsFilter`, `Papers.arxiv_1507_01448.isFilter_iff_odot_and_upper`:
  filters on an $R_0$-algebra and their equivalence with $\odot$-closed upper sets.
- `Papers.arxiv_1507_01448.IsFatedFilter`, `Papers.arxiv_1507_01448.FatedFilter`,
  `Papers.arxiv_1507_01448.isFatedFilter_iff_himp_trans`,
  `Papers.arxiv_1507_01448.isFatedFilter_iff_peirce`: fated filters, complete lattice $FF(L)$,
  Lemma 3.1, and Lemma 3.2.
- `Papers.arxiv_1507_01448.IsFuzzyFilter`,
  `Papers.arxiv_1507_01448.isFuzzyFilter_iff_top_himp`, `Papers.arxiv_1507_01448.levelSet`,
  `Papers.arxiv_1507_01448.isFuzzyFilter_iff_levelSet`: Definition 2.1, Theorem 2.2, and level
  subsets $U(\mu; t)$.
- `Papers.arxiv_1507_01448.FuzzyPoint`, `Papers.arxiv_1507_01448.FuzzyPoint.BelongTo`,
  `Papers.arxiv_1507_01448.FuzzyPoint.QuasiCoincidentK`,
  `Papers.arxiv_1507_01448.FuzzyPoint.BelongOrQuasiK`,
  `Papers.arxiv_1507_01448.IsFuzzyFatedFilter`,
  `Papers.arxiv_1507_01448.IsInOrQuasiKFuzzyFatedFilter`,
  `Papers.arxiv_1507_01448.IsStrongInOrQuasiKFuzzyFatedFilter`: fuzzy points and Definition 3.3.

## Source correspondence

Compiled source `mysample.tex` (`arXiv:1507.01448v1`):
- Lines 190–204: `IsFilter`, `isFilter_iff_odot_and_upper`.
- Definition 2.1: `IsFuzzyFilter`.
- Theorem 2.2: `isFuzzyFilter_iff_top_himp`, `levelSet`, `isFuzzyFilter_iff_levelSet`.
- Lines 231–250 & 291–295: `FuzzyPoint`, `FuzzyPoint.toLFuzzySet`, `FuzzyPoint.BelongTo`,
  `FuzzyPoint.QuasiCoincident`, `FuzzyPoint.BelongOrQuasi`, `FuzzyPoint.QuasiCoincidentK`,
  `FuzzyPoint.BelongOrQuasiK`.
- Lines 261–266 & 287–289: `IsFatedFilter`, `FatedFilter`, `FatedFilter.instBot`,
  `FatedFilter.instCompleteLattice`.
- Lemma 3.1: `isFatedFilter_iff_himp_trans`.
- Lemma 3.2: `isFatedFilter_iff_peirce`.
- Definition 3.3: `IsFuzzyFatedFilter`, `IsInOrQuasiKFuzzyFatedFilter`,
  `IsStrongInOrQuasiKFuzzyFatedFilter`, `IsInOrQuasiFuzzyFatedFilter`,
  `IsStrongInOrQuasiFuzzyFatedFilter`.
-/

public section

namespace Papers.arxiv_1507_01448

open FuzzySet

section FiltersAndFatedFilters

variable {L : Type*} [R0Algebra L]

/-- A subset $A \subseteq L$ is a **filter** of an $R_0$-algebra $L$ if `(b1)` $\top \in A$ and
`(b2)` $x \in A$ and $x \to y \in A$ imply $y \in A$. -/
def IsFilter (A : Set L) : Prop :=
  (⊤ : L) ∈ A ∧ ∀ ⦃x y : L⦄, x ∈ A → x ⇨ y ∈ A → y ∈ A

/-- Definitional unfolding of `IsFilter`. -/
@[simp, grind =]
lemma isFilter_iff {A : Set L} :
    IsFilter A ↔ (⊤ : L) ∈ A ∧ ∀ ⦃x y : L⦄, x ∈ A → x ⇨ y ∈ A → y ∈ A :=
  Iff.rfl

/-- Top membership `(b1)` in a filter. -/
lemma IsFilter.top_mem {A : Set L} (hA : IsFilter A) : (⊤ : L) ∈ A :=
  hA.1

/-- Modus ponens closure `(b2)` of a filter. -/
lemma IsFilter.mp {A : Set L} (hA : IsFilter A) {x y : L} (hx : x ∈ A) (hxy : x ⇨ y ∈ A) :
    y ∈ A :=
  hA.2 hx hxy

/-- Upward closure `(b4)` of a filter: $x \in A$ and $x \le y$ imply $y \in A$. -/
lemma IsFilter.mem_of_le {A : Set L} (hA : IsFilter A) {x y : L} (hx : x ∈ A) (hxy : x ≤ y) :
    y ∈ A := by
  have h1 : x ⇨ y ∈ A := by
    rw [R0Algebra.le_iff_himp_eq_top.mp hxy]
    exact hA.top_mem
  exact hA.mp hx h1

/-- Product closure `(b3)` of a filter: $x, y \in A$ implies $x \odot y \in A$. -/
lemma IsFilter.odot_mem {A : Set L} (hA : IsFilter A) {x y : L} (hx : x ∈ A) (hy : y ∈ A) :
    R0Algebra.odot x y ∈ A := by
  have h1 : x ≤ y ⇨ R0Algebra.odot x y := R0Algebra.le_himp_odot x y
  exact hA.mp hy (hA.mem_of_le hx h1)

/-- Equivalence between `IsFilter` (`(b1)`–`(b2)`) and `(b1)`, `(b3)`, `(b4)`. -/
theorem isFilter_iff_odot_and_upper {A : Set L} :
    IsFilter A ↔
      (⊤ : L) ∈ A ∧
      (∀ ⦃x y : L⦄, x ∈ A → y ∈ A → R0Algebra.odot x y ∈ A) ∧
      (∀ ⦃x y : L⦄, x ∈ A → x ≤ y → y ∈ A) := by
  refine ⟨fun hA ↦ ⟨hA.top_mem, fun _ _ hx hy ↦ hA.odot_mem hx hy,
    fun _ _ hx hle ↦ hA.mem_of_le hx hle⟩, ?_⟩
  rintro ⟨htop, hodot, hup⟩
  refine ⟨htop, fun x y hx hxy ↦ ?_⟩
  exact hup (hodot hx hxy) (R0Algebra.odot_himp_le x y)

/-- A subset $A \subseteq L$ is a **fated filter** of $L$ if $\top \in A$ and
$a \to ((x \to y) \to x) \in A$ with $a \in A$ implies $x \in A$. -/
def IsFatedFilter (A : Set L) : Prop :=
  (⊤ : L) ∈ A ∧ ∀ ⦃x y a : L⦄, a ∈ A → a ⇨ ((x ⇨ y) ⇨ x) ∈ A → x ∈ A

/-- Definitional unfolding of `IsFatedFilter`. -/
@[simp, grind =]
lemma isFatedFilter_iff {A : Set L} :
    IsFatedFilter A ↔
      (⊤ : L) ∈ A ∧ ∀ ⦃x y a : L⦄, a ∈ A → a ⇨ ((x ⇨ y) ⇨ x) ∈ A → x ∈ A :=
  Iff.rfl

/-- Top membership in a fated filter. -/
lemma IsFatedFilter.top_mem {A : Set L} (hA : IsFatedFilter A) : (⊤ : L) ∈ A :=
  hA.1

/-- Characteristic fated-filter implication rule. -/
lemma IsFatedFilter.fated_mp {A : Set L} (hA : IsFatedFilter A) {x y a : L}
    (ha : a ∈ A) (h : a ⇨ ((x ⇨ y) ⇨ x) ∈ A) : x ∈ A :=
  hA.2 ha h

/-- Every fated filter is a filter. -/
theorem IsFatedFilter.isFilter {A : Set L} (hA : IsFatedFilter A) : IsFilter A := by
  refine ⟨hA.top_mem, fun x y hx hxy ↦ ?_⟩
  have h1 : x ⇨ ((y ⇨ (⊤ : L)) ⇨ y) ∈ A := by
    rwa [R0Algebra.himp_top, R0Algebra.top_himp]
  exact hA.fated_mp hx h1

/-- **Lemma 3.2**: A filter $F$ of $L$ is fated if and only if
$(x \to y) \to x \in F$ implies $x \in F$ for all $x, y \in L$. -/
theorem isFatedFilter_iff_peirce {F : Set L} (hF : IsFilter F) :
    IsFatedFilter F ↔ ∀ x y : L, (x ⇨ y) ⇨ x ∈ F → x ∈ F := by
  refine ⟨fun hFF x y h ↦ ?_, fun hP ↦ ⟨hF.top_mem, fun x y a ha h ↦ hP x y (hF.mp ha h)⟩⟩
  have h1 : (⊤ : L) ⇨ ((x ⇨ y) ⇨ x) ∈ F := by
    rw [R0Algebra.top_himp]
    exact h
  exact hFF.fated_mp hF.top_mem h1

/-- **Lemma 3.1**: A filter $F$ of $L$ is fated if and only if
$x \to (y \to z) \in F$ and $x \to y \in F$ imply $x \to z \in F$ for all $x, y, z \in L$. -/
theorem isFatedFilter_iff_himp_trans {F : Set L} (hF : IsFilter F) :
    IsFatedFilter F ↔ ∀ x y z : L, x ⇨ (y ⇨ z) ∈ F → x ⇨ y ∈ F → x ⇨ z ∈ F := by
  rw [isFatedFilter_iff_peirce hF]
  refine ⟨fun hP x y z hxyz hxy ↦ ?_, fun hT x y hxyx ↦ ?_⟩
  · have h1 : y ⇨ z ≤ (x ⇨ y) ⇨ (x ⇨ z) := R0Algebra.himp_le_himp_himp x y z
    have h2 : x ⇨ (y ⇨ z) ≤ (x ⇨ y) ⇨ (x ⇨ (x ⇨ z)) := by
      calc
        x ⇨ (y ⇨ z) ≤ x ⇨ ((x ⇨ y) ⇨ (x ⇨ z)) := R0Algebra.himp_mono_right x h1
        _ = (x ⇨ y) ⇨ (x ⇨ (x ⇨ z)) := R0Algebra.himp_himp_comm x (x ⇨ y) (x ⇨ z)
    have h3 : x ⇨ (x ⇨ z) ∈ F := hF.mp hxy (hF.mem_of_le hxyz h2)
    have h4 : ((x ⇨ z) ⇨ z) ⇨ (x ⇨ z) ∈ F := by
      rw [R0Algebra.himp_himp_comm, R0Algebra.himp_himp_himp_eq]
      exact h3
    exact hP (x ⇨ z) z h4
  · have h1 : InvolutionLattice.inv x ⇨ (InvolutionLattice.inv (x ⇨ y) ⇨ ⊥) ∈ F := by
      rw [← R0Algebra.inv_eq_himp_bot, InvolutionLattice.inv_inv]
      have hle : InvolutionLattice.inv x ≤ x ⇨ y := by
        rw [R0Algebra.inv_eq_himp_bot]
        exact R0Algebra.himp_mono_right x bot_le
      rw [R0Algebra.le_iff_himp_eq_top.mp hle]
      exact hF.top_mem
    have h2 : InvolutionLattice.inv x ⇨ InvolutionLattice.inv (x ⇨ y) ∈ F := by
      rwa [← R0Algebra.himp_inv_inv]
    have h3 : InvolutionLattice.inv x ⇨ ⊥ ∈ F := hT _ _ _ h1 h2
    rwa [← R0Algebra.inv_eq_himp_bot, InvolutionLattice.inv_inv] at h3

/-- The whole algebra `Set.univ` is a fated filter. -/
theorem isFatedFilter_univ : IsFatedFilter (Set.univ : Set L) :=
  ⟨trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- Any intersection of fated filters is a fated filter. -/
theorem isFatedFilter_sInter {S : Set (Set L)} (hS : ∀ F ∈ S, IsFatedFilter F) :
    IsFatedFilter (⋂₀ S) := by
  refine ⟨fun F hF ↦ (hS F hF).top_mem, fun x y a ha h F hF ↦ ?_⟩
  exact (hS F hF).fated_mp (ha F hF) (h F hF)

/-- Any indexed intersection of fated filters is a fated filter. -/
theorem isFatedFilter_iInter {ι : Sort*} {f : ι → Set L} (hf : ∀ i, IsFatedFilter (f i)) :
    IsFatedFilter (⋂ i, f i) := by
  refine ⟨Set.mem_iInter.mpr fun i ↦ (hf i).top_mem, fun x y a ha h ↦ ?_⟩
  exact Set.mem_iInter.mpr fun i ↦ (hf i).fated_mp (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp h i)

/-- Any nonempty directed union of fated filters is a fated filter. -/
theorem isFatedFilter_iUnion_of_directed {ι : Sort*} [Nonempty ι] {f : ι → Set L}
    (hf : ∀ i, IsFatedFilter (f i)) (hdir : Directed (· ⊆ ·) f) :
    IsFatedFilter (⋃ i, f i) := by
  refine ⟨?_, fun x y a ha h ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Set.mem_iUnion.mpr ⟨i₀, (hf i₀).top_mem⟩
  · obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact Set.mem_iUnion.mpr ⟨k, (hf k).fated_mp (hik hai) (hjk hj)⟩

end FiltersAndFatedFilters

/-- Bundled fated filter on an $R_0$-algebra $L$, forming the complete lattice $FF(L)$. -/
structure FatedFilter (L : Type*) [R0Algebra L] where
  /-- Underlying carrier set of the fated filter. -/
  carrier : Set L
  /-- Proof that `carrier` is a fated filter. -/
  isFatedFilter' : IsFatedFilter carrier

namespace FatedFilter

section

variable {L : Type*} [R0Algebra L]

instance instSetLike : SetLike (FatedFilter L) L where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr

@[ext]
theorem ext {F G : FatedFilter L} (h : ∀ x : L, x ∈ F ↔ x ∈ G) : F = G :=
  SetLike.ext h

theorem isFatedFilter (F : FatedFilter L) : IsFatedFilter (F : Set L) :=
  F.isFatedFilter'

instance instPartialOrder : PartialOrder (FatedFilter L) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

instance instTop : Top (FatedFilter L) where
  top := ⟨Set.univ, isFatedFilter_univ⟩

instance instInf : Min (FatedFilter L) where
  min F G := ⟨(F : Set L) ∩ (G : Set L), by
    simpa [Set.sInter_pair] using
      isFatedFilter_sInter (S := {(F : Set L), (G : Set L)}) (by
        rintro H (rfl | rfl)
        · exact F.isFatedFilter
        · exact G.isFatedFilter)⟩

instance instInfSet : InfSet (FatedFilter L) where
  sInf S := ⟨⋂₀ (SetLike.coe '' S),
    isFatedFilter_sInter (by rintro _ ⟨F, _, rfl⟩; exact F.isFatedFilter)⟩

/-- Least element $\bot = \bigcap FF(L)$ of the complete lattice of fated filters. -/
instance instBot : Bot (FatedFilter L) where
  bot := sInf Set.univ

instance instInhabited : Inhabited (FatedFilter L) :=
  ⟨⊤⟩

@[simp]
lemma mem_sInf {S : Set (FatedFilter L)} {x : L} : x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := by
  change x ∈ ⋂₀ (SetLike.coe '' S) ↔ ∀ F ∈ S, x ∈ F
  simp

noncomputable instance instCompleteLattice : CompleteLattice (FatedFilter L) :=
  completeLatticeOfInf (FatedFilter L) fun S ↦ by
    refine ⟨fun F hF x hx ↦ mem_sInf.mp hx F hF, fun G hG x hx ↦ ?_⟩
    exact mem_sInf.mpr fun F hF ↦ hG hF hx

end

end FatedFilter

section LevelSubsets

variable {L : Type*}

/-- Level subset $U(\mu; t) = \{x \in L \mid \mu(x) \ge t\}$ for a fuzzy subset $\mu$ and real
threshold $t$. -/
@[expose]
def levelSet (μ : LFuzzySet unitInterval L) (t : ℝ) : Set L :=
  {x : L | t ≤ (μ x : ℝ)}

/-- Membership characterization for `levelSet`. -/
@[simp, grind =]
lemma mem_levelSet_iff {μ : LFuzzySet unitInterval L} {t : ℝ} {x : L} :
    x ∈ levelSet μ t ↔ t ≤ (μ x : ℝ) :=
  Iff.rfl

/-- Connection between `levelSet` at `t : unitInterval` and `LFuzzySet.weakCut`. -/
lemma levelSet_coe_eq_weakCut (μ : LFuzzySet unitInterval L) (t : unitInterval) :
    levelSet μ (t : ℝ) = μ.weakCut t := by
  ext x
  rfl

end LevelSubsets

section FuzzyFilters

variable {L : Type*} [R0Algebra L]

/-- **Definition 2.1**: A fuzzy subset $\mu$ of $L$ is a **fuzzy filter** of
$L$ if `(c1)` $\mu(x \odot y) \ge \min\{\mu(x), \mu(y)\}$ for all $x, y \in L$ and `(c2)` $\mu$
is order-preserving ($x \le y \implies \mu(x) \le \mu(y)$). -/
def IsFuzzyFilter (μ : LFuzzySet unitInterval L) : Prop :=
  (∀ x y : L, min (μ x) (μ y) ≤ μ (R0Algebra.odot x y)) ∧
  (∀ ⦃x y : L⦄, x ≤ y → μ x ≤ μ y)

/-- Definitional unfolding of `IsFuzzyFilter`. -/
@[simp, grind =]
lemma isFuzzyFilter_iff {μ : LFuzzySet unitInterval L} :
    IsFuzzyFilter μ ↔
      (∀ x y : L, min (μ x) (μ y) ≤ μ (R0Algebra.odot x y)) ∧
      (∀ ⦃x y : L⦄, x ≤ y → μ x ≤ μ y) :=
  Iff.rfl

/-- **Theorem 2.2**: A fuzzy subset $\mu$ of $L$ is a fuzzy filter if and
only if `(c3)` $\mu(\top) \ge \mu(x)$ for all $x \in L$ and
`(c4)` $\mu(y) \ge \min\{\mu(x \to y), \mu(x)\}$ for all $x, y \in L$. -/
theorem isFuzzyFilter_iff_top_himp {μ : LFuzzySet unitInterval L} :
    IsFuzzyFilter μ ↔
      (∀ x : L, μ x ≤ μ ⊤) ∧ (∀ x y : L, min (μ (x ⇨ y)) (μ x) ≤ μ y) := by
  refine ⟨fun ⟨hodot, hmono⟩ ↦ ⟨fun x ↦ hmono le_top, fun x y ↦ ?_⟩, ?_⟩
  · calc
      min (μ (x ⇨ y)) (μ x) = min (μ x) (μ (x ⇨ y)) := min_comm _ _
      _ ≤ μ (R0Algebra.odot x (x ⇨ y)) := hodot x (x ⇨ y)
      _ ≤ μ y := hmono (R0Algebra.odot_himp_le x y)
  · rintro ⟨htop, hmp⟩
    refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_⟩
    · have h1 : μ x ≤ μ (y ⇨ R0Algebra.odot x y) := by
        have hle : x ≤ y ⇨ R0Algebra.odot x y := R0Algebra.le_himp_odot x y
        have htop_eq : μ (x ⇨ (y ⇨ R0Algebra.odot x y)) = μ ⊤ := by
          rw [R0Algebra.le_iff_himp_eq_top.mp hle]
        calc
          μ x = min (μ ⊤) (μ x) := (min_eq_right (htop x)).symm
          _ = min (μ (x ⇨ (y ⇨ R0Algebra.odot x y))) (μ x) := by rw [htop_eq]
          _ ≤ μ (y ⇨ R0Algebra.odot x y) := hmp x (y ⇨ R0Algebra.odot x y)
      calc
        min (μ x) (μ y) ≤ min (μ (y ⇨ R0Algebra.odot x y)) (μ y) :=
          min_le_min_right (μ y) h1
        _ ≤ μ (R0Algebra.odot x y) := hmp y (R0Algebra.odot x y)
    · have htop_eq : μ (x ⇨ y) = μ ⊤ := by
        rw [R0Algebra.le_iff_himp_eq_top.mp hxy]
      calc
        μ x = min (μ ⊤) (μ x) := (min_eq_right (htop x)).symm
        _ = min (μ (x ⇨ y)) (μ x) := by rw [htop_eq]
        _ ≤ μ y := hmp x y

/-- Level-subset characterization of fuzzy filters (lines 227–229): $\mu$ is a fuzzy filter of $L$
if and only if every nonempty level subset $U(\mu; t)$ ($t \in (0, 1]$) is a filter of $L$. -/
theorem isFuzzyFilter_iff_levelSet {μ : LFuzzySet unitInterval L} :
    IsFuzzyFilter μ ↔
      ∀ t : ℝ, 0 < t → t ≤ 1 → (levelSet μ t).Nonempty → IsFilter (levelSet μ t) := by
  rw [isFuzzyFilter_iff_top_himp]
  refine ⟨fun ⟨htop, hmp⟩ t _ _ ⟨x₀, hx₀⟩ ↦ ?_, fun hlev ↦ ⟨fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · refine ⟨mem_levelSet_iff.mpr (hx₀.trans (Subtype.coe_le_coe.mpr (htop x₀))),
      fun x y hx hxy ↦ ?_⟩
    exact mem_levelSet_iff.mpr ((le_min hxy hx).trans (Subtype.coe_le_coe.mpr (hmp x y)))
  · by_cases hx0 : (μ x : ℝ) = 0
    · exact Subtype.coe_le_coe.mp (hx0 ▸ (μ ⊤).2.1)
    · have hxpos : 0 < (μ x : ℝ) := lt_of_le_of_ne (μ x).2.1 (Ne.symm hx0)
      have hne : (levelSet μ (μ x : ℝ)).Nonempty := ⟨x, mem_levelSet_iff.mpr le_rfl⟩
      exact (hlev (μ x : ℝ) hxpos (μ x).2.2 hne).top_mem
  · set t : ℝ := min (μ (x ⇨ y) : ℝ) (μ x : ℝ)
    by_cases ht0 : t = 0
    · change t ≤ (μ y : ℝ)
      rw [ht0]
      exact (μ y).2.1
    · have htpos : 0 < t := lt_of_le_of_ne (le_min (μ (x ⇨ y)).2.1 (μ x).2.1) (Ne.symm ht0)
      have htle : t ≤ 1 := (min_le_left _ _).trans (μ (x ⇨ y)).2.2
      have hne : (levelSet μ t).Nonempty := ⟨x, mem_levelSet_iff.mpr (min_le_right _ _)⟩
      exact (hlev t htpos htle hne).mp (mem_levelSet_iff.mpr (min_le_right _ _))
        (mem_levelSet_iff.mpr (min_le_left _ _))

end FuzzyFilters

section FuzzyPointsAndFatedFilters

/-- A **fuzzy point** $x_t$ on $L$ with support $x \in L$ and membership grade $t \in (0, 1]$. -/
@[ext]
structure FuzzyPoint (L : Type*) where
  /-- Support element $x \in L$ of the fuzzy point $x_t$. -/
  support : L
  /-- Membership grade $t \in (0, 1]$ of the fuzzy point $x_t$. -/
  val : ℝ
  /-- Strict positivity $0 < t$. -/
  val_pos : 0 < val
  /-- Unit upper bound $t \le 1$. -/
  val_le_one : val ≤ 1

namespace FuzzyPoint

variable {L : Type*}

/-- The fuzzy subset induced by a fuzzy point $x_t$, taking value $t$ at $x$ and $0$ elsewhere. -/
noncomputable def toLFuzzySet [DecidableEq L] (p : FuzzyPoint L) : LFuzzySet unitInterval L where
  memGrade y := if y = p.support then ⟨p.val, p.val_pos.le, p.val_le_one⟩ else 0

@[simp]
lemma toLFuzzySet_apply_self [DecidableEq L] (p : FuzzyPoint L) :
    (p.toLFuzzySet p.support : ℝ) = p.val := by
  simp [toLFuzzySet]

@[simp]
lemma toLFuzzySet_apply_of_ne [DecidableEq L] (p : FuzzyPoint L) {y : L} (hy : y ≠ p.support) :
    (p.toLFuzzySet y : ℝ) = 0 := by
  simp [toLFuzzySet, hy]

/-- $x_t \in \mu$: fuzzy point $p = x_t$ belongs to $\mu$, meaning $\mu(x) \ge t$. -/
@[expose]
def BelongTo (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) : Prop :=
  p.val ≤ (μ p.support : ℝ)

@[simp, grind =]
lemma belongTo_iff (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) :
    p.BelongTo μ ↔ p.val ≤ (μ p.support : ℝ) :=
  Iff.rfl

/-- $x_t \, q \, \mu$: fuzzy point $p = x_t$ is quasi-coincident with $\mu$, meaning
$\mu(x) + t > 1$. -/
@[expose]
def QuasiCoincident (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) : Prop :=
  1 < (μ p.support : ℝ) + p.val

@[simp, grind =]
lemma quasiCoincident_iff (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) :
    p.QuasiCoincident μ ↔ 1 < (μ p.support : ℝ) + p.val :=
  Iff.rfl

/-- $x_t \, (\in \vee q) \, \mu$: $x_t \in \mu$ or $x_t \, q \, \mu$. -/
@[expose]
def BelongOrQuasi (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) : Prop :=
  p.BelongTo μ ∨ p.QuasiCoincident μ

@[simp, grind =]
lemma belongOrQuasi_iff (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) :
    p.BelongOrQuasi μ ↔ p.BelongTo μ ∨ p.QuasiCoincident μ :=
  Iff.rfl

/-- $x_t \, q_k \, \mu$: generalized quasi-coincidence with parameter $k \in [0, 1)$, meaning
$\mu(x) + t + k > 1$. -/
@[expose]
def QuasiCoincidentK (p : FuzzyPoint L) (k : ℝ) (μ : LFuzzySet unitInterval L) : Prop :=
  1 < (μ p.support : ℝ) + p.val + k

@[simp, grind =]
lemma quasiCoincidentK_iff (p : FuzzyPoint L) (k : ℝ) (μ : LFuzzySet unitInterval L) :
    p.QuasiCoincidentK k μ ↔ 1 < (μ p.support : ℝ) + p.val + k :=
  Iff.rfl

/-- $x_t \, (\in \vee q_k) \, \mu$: $x_t \in \mu$ or $x_t \, q_k \, \mu$. -/
@[expose]
def BelongOrQuasiK (p : FuzzyPoint L) (k : ℝ) (μ : LFuzzySet unitInterval L) : Prop :=
  p.BelongTo μ ∨ p.QuasiCoincidentK k μ

@[simp, grind =]
lemma belongOrQuasiK_iff (p : FuzzyPoint L) (k : ℝ) (μ : LFuzzySet unitInterval L) :
    p.BelongOrQuasiK k μ ↔ p.BelongTo μ ∨ p.QuasiCoincidentK k μ :=
  Iff.rfl

lemma quasiCoincidentK_zero (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) :
    p.QuasiCoincidentK 0 μ ↔ p.QuasiCoincident μ := by
  simp [QuasiCoincidentK, QuasiCoincident]

lemma belongOrQuasiK_zero (p : FuzzyPoint L) (μ : LFuzzySet unitInterval L) :
    p.BelongOrQuasiK 0 μ ↔ p.BelongOrQuasi μ := by
  simp [BelongOrQuasiK, BelongOrQuasi]

end FuzzyPoint

variable {L : Type*} [R0Algebra L]

/-- An **$(\\in, \\in)$-fuzzy fated filter** of $L$ (Definition 3.3 / Han et al. 2011):
$x_t \in \mu \implies 1_t \in \mu$ and
$(a \to ((x \to y) \to x))_t \in \mu, a_s \in \mu \implies x_{\min\{t,s\}} \in \mu$. -/
def IsFuzzyFatedFilter (μ : LFuzzySet unitInterval L) : Prop :=
  (∀ (x : L) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
    (FuzzyPoint.mk x t ht0 ht1).BelongTo μ →
      (FuzzyPoint.mk (⊤ : L) t ht0 ht1).BelongTo μ) ∧
  (∀ (x a y : L) (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1),
    (FuzzyPoint.mk (a ⇨ ((x ⇨ y) ⇨ x)) t ht0 ht1).BelongTo μ →
      (FuzzyPoint.mk a s hs0 hs1).BelongTo μ →
      (FuzzyPoint.mk x (min t s) (lt_min ht0 hs0) ((min_le_left t s).trans ht1)).BelongTo μ)

/-- Definitional unfolding of `IsFuzzyFatedFilter`. -/
@[simp, grind =]
lemma isFuzzyFatedFilter_iff {μ : LFuzzySet unitInterval L} :
    IsFuzzyFatedFilter μ ↔
      (∀ (x : L) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
        (FuzzyPoint.mk x t ht0 ht1).BelongTo μ →
          (FuzzyPoint.mk (⊤ : L) t ht0 ht1).BelongTo μ) ∧
      (∀ (x a y : L) (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1),
        (FuzzyPoint.mk (a ⇨ ((x ⇨ y) ⇨ x)) t ht0 ht1).BelongTo μ →
          (FuzzyPoint.mk a s hs0 hs1).BelongTo μ →
          (FuzzyPoint.mk x (min t s) (lt_min ht0 hs0) ((min_le_left t s).trans ht1)).BelongTo μ) :=
  Iff.rfl

/-- **Definition 3.3**: A fuzzy subset $\mu$ of $L$ is an
**$(\\in, \\in \\vee q_k)$-fuzzy fated filter** of $L$ ($k \in [0, 1)$) if for all $x, a, y \in L$
and $t, s \in (0, 1]$:
1. $x_t \in \mu \implies 1_t \, (\in \vee q_k) \, \mu$,
2. $(a \to ((x \to y) \to x))_t \in \mu$ and $a_s \in \mu \implies
   x_{\min\{t, s\}} \, (\in \vee q_k) \, \mu$. -/
def IsInOrQuasiKFuzzyFatedFilter (k : ℝ) (μ : LFuzzySet unitInterval L) : Prop :=
  (∀ (x : L) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
    (FuzzyPoint.mk x t ht0 ht1).BelongTo μ →
      (FuzzyPoint.mk (⊤ : L) t ht0 ht1).BelongOrQuasiK k μ) ∧
  (∀ (x a y : L) (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1),
    (FuzzyPoint.mk (a ⇨ ((x ⇨ y) ⇨ x)) t ht0 ht1).BelongTo μ →
      (FuzzyPoint.mk a s hs0 hs1).BelongTo μ →
      (FuzzyPoint.mk x (min t s) (lt_min ht0 hs0)
        ((min_le_left t s).trans ht1)).BelongOrQuasiK k μ)

/-- Definitional unfolding of `IsInOrQuasiKFuzzyFatedFilter`. -/
@[simp, grind =]
lemma isInOrQuasiKFuzzyFatedFilter_iff {k : ℝ} {μ : LFuzzySet unitInterval L} :
    IsInOrQuasiKFuzzyFatedFilter k μ ↔
      (∀ (x : L) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
        (FuzzyPoint.mk x t ht0 ht1).BelongTo μ →
          (FuzzyPoint.mk (⊤ : L) t ht0 ht1).BelongOrQuasiK k μ) ∧
      (∀ (x a y : L) (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1),
        (FuzzyPoint.mk (a ⇨ ((x ⇨ y) ⇨ x)) t ht0 ht1).BelongTo μ →
          (FuzzyPoint.mk a s hs0 hs1).BelongTo μ →
          (FuzzyPoint.mk x (min t s) (lt_min ht0 hs0)
            ((min_le_left t s).trans ht1)).BelongOrQuasiK k μ) :=
  Iff.rfl

/-- **Definition 3.3** (strong variant, lines 309–311): $\mu$ is a
**strong $(\\in, \\in \\vee q_k)$-fuzzy fated filter** of $L$ if $\mu(\top) \ge \mu(x)$ for all
$x \in L$ and condition `(2)` of `IsInOrQuasiKFuzzyFatedFilter` holds. -/
def IsStrongInOrQuasiKFuzzyFatedFilter (k : ℝ) (μ : LFuzzySet unitInterval L) : Prop :=
  (∀ x : L, μ x ≤ μ ⊤) ∧
  (∀ (x a y : L) (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1),
    (FuzzyPoint.mk (a ⇨ ((x ⇨ y) ⇨ x)) t ht0 ht1).BelongTo μ →
      (FuzzyPoint.mk a s hs0 hs1).BelongTo μ →
      (FuzzyPoint.mk x (min t s) (lt_min ht0 hs0)
        ((min_le_left t s).trans ht1)).BelongOrQuasiK k μ)

/-- Definitional unfolding of `IsStrongInOrQuasiKFuzzyFatedFilter`. -/
@[simp, grind =]
lemma isStrongInOrQuasiKFuzzyFatedFilter_iff {k : ℝ} {μ : LFuzzySet unitInterval L} :
    IsStrongInOrQuasiKFuzzyFatedFilter k μ ↔
      (∀ x : L, μ x ≤ μ ⊤) ∧
      (∀ (x a y : L) (t s : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1),
        (FuzzyPoint.mk (a ⇨ ((x ⇨ y) ⇨ x)) t ht0 ht1).BelongTo μ →
          (FuzzyPoint.mk a s hs0 hs1).BelongTo μ →
          (FuzzyPoint.mk x (min t s) (lt_min ht0 hs0)
            ((min_le_left t s).trans ht1)).BelongOrQuasiK k μ) :=
  Iff.rfl

/-- Specialization $k = 0$: $(\in, \in \vee q)$-fuzzy fated filter (lines 312–314). -/
def IsInOrQuasiFuzzyFatedFilter (μ : LFuzzySet unitInterval L) : Prop :=
  IsInOrQuasiKFuzzyFatedFilter 0 μ

/-- Definitional unfolding of `IsInOrQuasiFuzzyFatedFilter`. -/
@[simp, grind =]
lemma isInOrQuasiFuzzyFatedFilter_iff {μ : LFuzzySet unitInterval L} :
    IsInOrQuasiFuzzyFatedFilter μ ↔ IsInOrQuasiKFuzzyFatedFilter 0 μ :=
  Iff.rfl

/-- Specialization $k = 0$: strong $(\in, \in \vee q)$-fuzzy fated filter (lines 312–314). -/
def IsStrongInOrQuasiFuzzyFatedFilter (μ : LFuzzySet unitInterval L) : Prop :=
  IsStrongInOrQuasiKFuzzyFatedFilter 0 μ

/-- Definitional unfolding of `IsStrongInOrQuasiFuzzyFatedFilter`. -/
@[simp, grind =]
lemma isStrongInOrQuasiFuzzyFatedFilter_iff {μ : LFuzzySet unitInterval L} :
    IsStrongInOrQuasiFuzzyFatedFilter μ ↔ IsStrongInOrQuasiKFuzzyFatedFilter 0 μ :=
  Iff.rfl

end FuzzyPointsAndFatedFilters

end Papers.arxiv_1507_01448
