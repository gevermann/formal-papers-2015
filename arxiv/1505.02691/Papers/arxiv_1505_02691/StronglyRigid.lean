module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Lucien Haddad, Maurice
   Pouzet, Karsten Schölzel, "Hereditarily rigid relations", arXiv:1505.02691 (v1),
   https://arxiv.org/abs/1505.02691v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_02691.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Hereditarily Strongly Rigid Families of Relations (`arXiv:1505.02691`)

Formalizes Section 5 of Miguel Couceiro, Lucien Haddad, Maurice Pouzet, and Karsten Schölzel,
*Hereditarily rigid relations* (`arXiv:1505.02691`, `arXiv:1505.02691v1`):
1. **Witness operations $\phi_n$ (`phiOp`)**: on `Fin k` ($k \ge 2$, $n \ge 3$), $\phi_n$ is
   neither a partial projection nor a partial constant, agrees with a projection when any domain row
   is omitted, and preserves all $h$-ary relations ($h < n$), ruling out finite hereditarily
   strongly rigid families.
2. **Boolean threshold relations $\Delta_t^h$ and $\mathcal{F}^{(h)}$**: defines $\mathbf{v}_t^h$
   (`thresholdTuple`), $\Delta_t^h$ (`deltaRel`), and $\mathrm{pPol}(\mathcal{F}^{(h)})$
   (`pPolFamilyF`), proving diagonal containment, weight-permutation invariance, small-arity
   examples, and maximality of $\mathrm{pPol}(\Delta_1^2) = \mathrm{pPol}(\le)$.
3. **Descending chains and infinite hereditarily strongly rigid families**: proves coordinate
   duplication for $\Delta_t^h$, strict descent $\mathrm{pPol}(\mathcal{F}^{(h+1)}) \subsetneq
   \mathrm{pPol}(\mathcal{F}^{(h)})$, separation of non-projection non-constant operations, limit
   equality with the constant-generated clone, and the same for $(\Delta_n^{2n})$.

## Main declarations

- `phiRow`, `phiOp`, `phiOp_not_isPartialProj`, `phiOp_not_isConst`,
  `phiOp_isSubfunction_proj_of_notMem_dom`, `phiOp_preservesPFun_of_lt`,
  `exists_not_proj_not_const_preserves_all_lt`, `exists_not_proj_not_const_mem_iInterPPol_finite`,
  `not_isHereditarilyStronglyRigidFamily_of_finite`, `not_isHereditarilyStronglyRigid`.
- `thresholdTuple`, `deltaRel`, `familyF`, `pPolFamilyF`, `diag_mem_deltaRel`,
  `generated_allConstOps_subset_pPolFamilyF`, `pPol_compl_singleton_eq_pPol_deltaRel`,
  `deltaRel_one_two_eq_le`, `not_mem_deltaRel_one_two`, `pPol_deltaRel_one_two_eq`,
  `familyF_two_eq`, `printed_set_not_mem_familyF_two`, `familyF_three_eq`,
  `pPolFamilyF_two_eq`, `pPolFamilyF_three_eq`, `thresholdTuple_two_four`,
  `mem_compl_zero_one_zero_one_iff`, `pPol_deltaRel_two_four_eq`,
  `pPol_deltaRel_one_two_maximal_partialClone`, `pPol_deltaRel_one_two_maximal_strongPartialClone`.
- `deltaRel_eq_duplicate_last`, `pPol_deltaRel_succ_subset`, `iInter_pPol_deltaRel_succ_subset`,
  `pPolFamilyF_succ_subset`, `pPolFamilyF_strictAnti`, `exists_not_mem_pPolFamilyF`,
  `iInter_pPolFamilyF_eq_generated_const`, `iInter_pPolFamilyF_eq_partialClone_generated_const`,
  `isHereditarilyStronglyRigidFamily_allDelta`, `pPol_deltaRel_two_mul_succ_subset`,
  `pPol_deltaRel_two_mul_strictAnti`, `iInter_pPol_deltaRel_two_mul_eq_generated_const`,
  `isHereditarilyStronglyRigidFamily_deltaTwoMul`,
  `iInter_pPol_deltaRel_two_mul_pos_eq_generated_const`,
  `isHereditarilyStronglyRigidFamily_deltaTwoMul_pos`.

## Source correspondence

`main.tex` (`arXiv:1505.02691v1`, Section 5): Lemma 24, Corollary 25, and Theorem 26 (L536–600);
$\Delta_t^h$, $\mathcal{F}^{(h)}$, Examples 28–29, and maximality (L615–644); Lemma 30, Remark 31,
Corollaries 32–33, Lemma 34, Theorem 35, and Remark 36 (L650–709).

## Formalization notes

In Example 28 (`main.tex` L627), $\mathcal{F}^{(2)}$ is printed as $\{\{(0,0),(1,1),(1,0)\}\}$;
since $\mathbf{v}_1^2 = (1, 0)$, $\Delta_1^2 = \{0,1\}^2 \setminus \{(1,0)\} =
\{(0,0),(0,1),(1,1)\}$ (`familyF_two_eq`, `printed_set_not_mem_familyF_two`), while
$\{(0,0),(1,1),(1,0)\} = \{0,1\}^2 \setminus \{(0,1)\}$. Both `![1, 0] ∉ deltaRel 1 2` and
`Set.pPol (deltaRel 1 2) = Set.pPol {x | x ≠ ![0, 1]}` are proved below; see `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1505_02691

open Finset UniversalAlgebra

/-- The `i`-th domain tuple of $\phi_n$: `(0, 1, ..., 1)` for `i.val = 0` and `e_i` otherwise. -/
def phiRow {k n : ℕ} (hk : 2 ≤ k) (i : Fin n) : Fin n → Fin k :=
  if i.val = 0 then fun j => if j.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  else fun j => if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma phiRow_zero_apply {k n : ℕ} (hk : 2 ≤ k) {i : Fin n} (hi : i.val = 0) (j : Fin n) :
    phiRow hk i j = if j.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by simp [phiRow, hi]

private lemma phiRow_pos_apply {k n : ℕ} (hk : 2 ≤ k) {i : Fin n} (hi : i.val ≠ 0) (j : Fin n) :
    phiRow hk i j = if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by simp [phiRow, hi]

private lemma fin_zero_ne_one {k : ℕ} (hk : 2 ≤ k) : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp at hv

private lemma phiRow_zero_ne_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) {i₀ i : Fin n}
    (h0 : i₀.val = 0) (hi : i.val ≠ 0) : phiRow hk i₀ ≠ phiRow hk i := by
  intro heq; let j : Fin n := if i.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have hj0 : j.val ≠ 0 := by dsimp [j]; split_ifs <;> simp
  have hji : j ≠ i := fun hji => by
    have hv := congrArg Fin.val hji; dsimp [j] at hv; split_ifs at hv <;> (dsimp at hv; omega)
  have hval := congrFun heq j; rw [phiRow_zero_apply hk h0 j, phiRow_pos_apply hk hi j] at hval
  simp only [hj0, hji, ↓reduceIte] at hval; exact (fin_zero_ne_one hk).symm hval

/-- For `k ≥ 2` and `n ≥ 3`, the `n` rows `phiRow hk i` are pairwise distinct. -/
theorem phiRow_injective {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) :
    Function.Injective (phiRow hk (n := n)) := by
  intro i₁ i₂ heq; by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
  · exact Fin.ext (h1.trans h2.symm)
  · exact (phiRow_zero_ne_pos hk hn h1 h2 heq).elim
  · exact (phiRow_zero_ne_pos hk hn h2 h1 heq.symm).elim
  · have hval := congrFun heq i₁; rw [phiRow_pos_apply hk h1 i₁, phiRow_pos_apply hk h2 i₁] at hval
    by_cases hi12 : i₁ = i₂
    · exact hi12
    · simp only [hi12, ↓reduceIte] at hval; exact ((fin_zero_ne_one hk).symm hval).elim

/-- The `n`-ary witness partial operation $\phi_n$ on `Fin k` (`k ≥ 2`) with domain
`{phiRow hk i | i : Fin n}`, mapping `phiRow hk 0 ↦ 1` and `phiRow hk i ↦ 0` for `i.val ≠ 0`. -/
noncomputable def phiOp {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : (Fin n → Fin k) →. Fin k :=
  fun x => ⟨∃ i : Fin n, phiRow hk i = x,
    fun hx => if (Classical.choose hx).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩⟩

private lemma mem_phiOp_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) (x : Fin n → Fin k) (y : Fin k) :
    y ∈ phiOp hk n x ↔
      ∃ i : Fin n, phiRow hk i = x ∧ y = if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  refine ⟨fun ⟨hx, hval⟩ => ⟨Classical.choose hx, Classical.choose_spec hx, hval.symm⟩, ?_⟩
  rintro ⟨i, hi, hy⟩; have hx : ∃ i' : Fin n, phiRow hk i' = x := ⟨i, hi⟩
  have hchoose := phiRow_injective hk hn ((Classical.choose_spec hx).trans hi.symm)
  exact ⟨hx, by simp only [phiOp, hchoose, hy]⟩

private lemma phiRow_mem_phiOp {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) (i : Fin n) :
    (if i.val = 0 then (⟨1, by omega⟩ : Fin k) else ⟨0, by omega⟩) ∈ phiOp hk n (phiRow hk i) :=
  (mem_phiOp_iff hk hn _ _).mpr ⟨i, rfl, rfl⟩

/-- For `k ≥ 2` and `n ≥ 3`, `phiOp hk n` is not a partial projection. -/
theorem phiOp_not_isPartialProj {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) :
    ¬ PFun.IsPartialProj (phiOp hk n) := by
  rw [PFun.isPartialProj_def]; rintro ⟨j, hj⟩; by_cases hj0 : j.val = 0
  · have hmem : (⟨1, by omega⟩ : Fin k) ∈ phiOp hk n (phiRow hk ⟨0, by omega⟩) := by
      simpa using phiRow_mem_phiOp hk hn ⟨0, by omega⟩
    have hproj := (PFun.mem_proj (Fin k) n j _ _).mp (((PFun.isSubfunction_def _ _).mp hj) _ _ hmem)
    rw [phiRow_zero_apply hk rfl j] at hproj; simp only [hj0, ↓reduceIte] at hproj
    exact fin_zero_ne_one hk hproj
  · have hmem : (⟨0, by omega⟩ : Fin k) ∈ phiOp hk n (phiRow hk j) := by
      simpa [hj0] using phiRow_mem_phiOp hk hn j
    have hproj := (PFun.mem_proj (Fin k) n j _ _).mp (((PFun.isSubfunction_def _ _).mp hj) _ _ hmem)
    rw [phiRow_pos_apply hk hj0 j] at hproj; simp only [↓reduceIte] at hproj
    exact (fin_zero_ne_one hk).symm hproj

/-- For `k ≥ 2` and `n ≥ 3`, `phiOp hk n` is not a partial constant. -/
theorem phiOp_not_isConst {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) : ¬ PFun.IsConst (phiOp hk n) := by
  intro hconst
  exact (fin_zero_ne_one hk).symm ((PFun.isConst_iff _).mp hconst _ _ _ _
    (by simpa using phiRow_mem_phiOp hk hn ⟨0, by omega⟩)
    (by simpa using phiRow_mem_phiOp hk hn ⟨1, by omega⟩))

/-- Any subfunction `g` of `phiOp hk n` omitting row `phiRow hk i` is a subfunction of the `i`-th
projection. -/
theorem phiOp_isSubfunction_proj_of_notMem_dom {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n)
    {g : (Fin n → Fin k) →. Fin k} (hg : PFun.IsSubfunction g (phiOp hk n))
    {i : Fin n} (hi : phiRow hk i ∉ g.Dom) :
    PFun.IsSubfunction g (PFun.proj (Fin k) n i) := by
  rw [PFun.isSubfunction_def]; intro x y hy
  obtain ⟨r, rfl, hyr⟩ := (mem_phiOp_iff hk hn x y).mp (((PFun.isSubfunction_def _ _).mp hg) x y hy)
  have hri : r ≠ i := by rintro rfl; exact hi ((PFun.mem_dom g (phiRow hk r)).mpr ⟨y, hy⟩)
  rw [PFun.mem_proj]; by_cases hr0 : r.val = 0
  · have hi0 : i.val ≠ 0 := fun hi0 => hri (Fin.ext (hr0.trans hi0.symm))
    rw [phiRow_zero_apply hk hr0 i, hyr]; simp [hi0, hr0]
  · rw [phiRow_pos_apply hk hr0 i, hyr]; simp [hri.symm, hr0]

/-- For `k ≥ 2`, `n ≥ 3`, and `h < n`, `phiOp hk n` preserves every `h`-ary relation on `Fin k`. -/
theorem phiOp_preservesPFun_of_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) {h : ℕ} (hhn : h < n)
    (ρ : Set (Fin h → Fin k)) : Set.PreservesPFun (phiOp hk n) ρ := by
  classical
  rw [Set.preservesPFun_iff]; intro M y hcol hy
  have hrow : ∀ r : Fin h, ∃ i : Fin n, phiRow hk i = M r := fun r => by
    rcases (mem_phiOp_iff hk hn (M r) (y r)).mp (hy r) with ⟨i, hi, _⟩; exact ⟨i, hi⟩
  choose idx hidx using hrow
  obtain ⟨i₀, hi₀⟩ := not_forall.mp (fun hsurj : Function.Surjective idx => by
    have hle := Fintype.card_le_of_surjective idx hsurj; simp only [Fintype.card_fin] at hle; omega)
  have hdom : Set.range M ⊆ (phiOp hk n).Dom := by
    rintro _ ⟨r, rfl⟩; exact (PFun.mem_dom (phiOp hk n) (M r)).mpr ⟨y r, hy r⟩
  let g : (Fin n → Fin k) →. Fin k := (phiOp hk n).restrict hdom
  have hnot_mem : phiRow hk i₀ ∉ g.Dom := fun hmem => by
    obtain ⟨_, ⟨r, hr⟩, _⟩ := (PFun.mem_dom g (phiRow hk i₀)).mp hmem
    exact hi₀ ⟨r, phiRow_injective hk hn ((hidx r).trans hr)⟩
  exact (Set.preservesPFun_iff g ρ).mp ((Set.preservesPFun_proj i₀ ρ).of_isSubfunction
    (phiOp_isSubfunction_proj_of_notMem_dom hk hn (PFun.restrict_isSubfunction _ hdom) hnot_mem))
    M y hcol fun r => (PFun.mem_restrict hdom (M r) (y r)).mpr ⟨⟨r, rfl⟩, hy r⟩

/-- For `k ≥ 2`, `n ≥ 3`, and `h < n`, there exists an `n`-ary partial operation on `Fin k` that
is neither a partial projection nor a partial constant and preserves every `h`-ary relation on
`Fin k`. -/
theorem exists_not_proj_not_const_preserves_all_lt {k n h : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n)
    (hhn : h < n) :
    ∃ f : (Fin n → Fin k) →. Fin k,
      ¬ PFun.IsPartialProj f ∧ ¬ PFun.IsConst f ∧
        ∀ ρ : Set (Fin h → Fin k), Set.PreservesPFun f ρ := by
  exact ⟨phiOp hk n, phiOp_not_isPartialProj hk hn, phiOp_not_isConst hk hn,
    phiOp_preservesPFun_of_lt hk hn hhn⟩

/-- For `k ≥ 2` and any finite family of relations `(ρ_i)_{i ∈ ι}` on `Fin k`, there exists a
positive-arity partial operation in `⋂ i, pPol (ρ i)` that is neither a partial projection nor a
partial constant. -/
theorem exists_not_proj_not_const_mem_iInterPPol_finite {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} [Finite ι] (h : ι → ℕ) (ρ : ∀ i : ι, Set (Fin (h i) → Fin k)) :
    ∃ p : PartialOp (Fin k),
      ¬ PFun.IsPartialProj p.op ∧ ¬ PFun.IsConst p.op ∧ p ∈ Set.iInterPPol h ρ := by
  cases nonempty_fintype ι; let n : ℕ := (Finset.univ.sup h) + 3
  have hn : 3 ≤ n := Nat.le_add_left 3 _
  refine ⟨⟨n, by omega, phiOp hk n⟩, phiOp_not_isPartialProj hk hn, phiOp_not_isConst hk hn, ?_⟩
  rw [Set.mem_iInterPPol_iff]; exact fun i => phiOp_preservesPFun_of_lt hk hn
    (Nat.lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) (by omega)) (ρ i)

/-- For `k ≥ 2`, no finite family of relations on `Fin k` is hereditarily strongly rigid. -/
theorem not_isHereditarilyStronglyRigidFamily_of_finite {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} [Finite ι] (h : ι → ℕ) (ρ : ∀ i : ι, Set (Fin (h i) → Fin k)) :
    ¬ IsHereditarilyStronglyRigidFamily h ρ := by
  intro hrig; obtain ⟨p, hp, hc, hm⟩ := exists_not_proj_not_const_mem_iInterPPol_finite hk h ρ
  exact (((isHereditarilyStronglyRigidFamily_iff_proj_or_const h ρ).mp hrig p).mp
    ((Set.mem_iInterPPol_iff _ _ _).mp hm)).elim hp hc

/-- For `k ≥ 2`, no single `h`-ary relation on `Fin k` is hereditarily strongly rigid. -/
theorem not_isHereditarilyStronglyRigid {k h : ℕ} (hk : 2 ≤ k) (ρ : Set (Fin h → Fin k)) :
    ¬ IsHereditarilyStronglyRigid ρ := by
  intro hrig; obtain ⟨p, hp, hc, hm⟩ :=
    exists_not_proj_not_const_mem_iInterPPol_finite hk (fun _ : Unit => h) (fun _ => ρ)
  exact (((isHereditarilyStronglyRigid_iff_proj_or_const ρ).mp hrig p).mp
    (((Set.mem_iInterPPol_iff _ _ _).mp hm) ())).elim hp hc

/-- The Boolean `h`-tuple $\mathbf{v}_t^h = (1, \dots, 1, 0, \dots, 0)$ with `1` in the first `t`
coordinates and `0` in the remaining coordinates. -/
def thresholdTuple (t h : ℕ) : Fin h → Fin 2 := fun i => if i.val < t then 1 else 0

@[simp] theorem thresholdTuple_apply (t h : ℕ) (i : Fin h) :
    thresholdTuple t h i = if i.val < t then 1 else 0 := by rfl

/-- The `h`-ary Boolean complement relation
$\Delta_t^h = \{0, 1\}^h \setminus \{\mathbf{v}_t^h\}$. -/
def deltaRel (t h : ℕ) : Set (Fin h → Fin 2) := {x | x ≠ thresholdTuple t h}

@[simp] theorem mem_deltaRel_iff (t h : ℕ) (x : Fin h → Fin 2) :
    x ∈ deltaRel t h ↔ x ≠ thresholdTuple t h := by rfl

/-- The finite set $\mathcal{F}^{(h)} = \{\Delta_t^h \mid 1 \le t < h\}$ of `h`-ary Boolean
threshold relations. -/
def familyF (h : ℕ) : Set (Set (Fin h → Fin 2)) :=
  {ρ | ∃ t : ℕ, 1 ≤ t ∧ t < h ∧ ρ = deltaRel t h}

@[simp] theorem mem_familyF_iff (h : ℕ) (ρ : Set (Fin h → Fin 2)) :
    ρ ∈ familyF h ↔ ∃ t : ℕ, 1 ≤ t ∧ t < h ∧ ρ = deltaRel t h := by rfl

/-- The strong partial clone $\mathrm{pPol}(\mathcal{F}^{(h)}) = \bigcap_{1 \le t < h}
\mathrm{pPol}(\Delta_t^h)$ on `Fin 2`. -/
def pPolFamilyF (h : ℕ) : StrongPartialClone (Fin 2) :=
  Set.iInterPPol (fun _ : {t : ℕ // 1 ≤ t ∧ t < h} => h) (fun t => deltaRel t.1 h)

@[simp] theorem mem_pPolFamilyF_iff (h : ℕ) (p : PartialOp (Fin 2)) :
    p ∈ pPolFamilyF h ↔ ∀ t : ℕ, 1 ≤ t → t < h → Set.PreservesPFun p.op (deltaRel t h) := by
  rw [pPolFamilyF, Set.mem_iInterPPol_iff, Subtype.forall]; simp only [and_imp]

/-- Membership in `pPolFamilyF h` is equivalent to preserving every relation in `familyF h`. -/
theorem mem_pPolFamilyF_iff_forall_mem_familyF (h : ℕ) (p : PartialOp (Fin 2)) :
    p ∈ pPolFamilyF h ↔ ∀ ρ ∈ familyF h, Set.PreservesPFun p.op ρ := by
  rw [mem_pPolFamilyF_iff]
  refine ⟨?_, fun hpres t ht hth => hpres (deltaRel t h) ⟨t, ht, hth, rfl⟩⟩
  rintro hpres _ ⟨t, ht, hth, rfl⟩
  exact hpres t ht hth

/-- For `1 ≤ t < h`, every constant `h`-tuple `(c, ..., c)` belongs to `deltaRel t h`. -/
theorem diag_mem_deltaRel {t h : ℕ} (ht : 1 ≤ t) (hth : t < h) (c : Fin 2) :
    (fun _ : Fin h => c) ∈ deltaRel t h := by
  rw [mem_deltaRel_iff]; intro heq
  have h0 := congrFun heq ⟨0, by omega⟩; have ht0 := congrFun heq ⟨t, hth⟩
  simp only [thresholdTuple_apply, Nat.zero_lt_of_lt ht, ↓reduceIte, lt_self_iff_false] at h0 ht0
  rw [h0] at ht0; exact absurd ht0 (by decide)

/-- The strong partial clone generated by all constant partial operations on `Fin 2` is contained
in `pPolFamilyF h` for every `h : ℕ`. -/
theorem generated_allConstOps_subset_pPolFamilyF (h : ℕ) :
    (StrongPartialClone.generated (StrongPartialClone.allConstOps (Fin 2)) :
      Set (PartialOp (Fin 2))) ⊆ (pPolFamilyF h : Set (PartialOp (Fin 2))) := by
  refine StrongPartialClone.generated_le fun p hp => ?_
  rw [StrongPartialClone.mem_allConstOps_iff] at hp; rw [SetLike.mem_coe, mem_pPolFamilyF_iff]
  exact fun t ht hth => Set.preservesPFun_const_of_diag p.arity_pos hp (diag_mem_deltaRel ht hth)

private lemma fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma card_filter_not_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun a => ¬ P a) = Fintype.card α - #(Finset.univ.filter P) := by
  classical
  have hsum : #(Finset.univ.filter P) + #(Finset.univ.filter fun a => ¬ P a) = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hunion : Finset.univ.filter P ∪ Finset.univ.filter (fun a => ¬ P a) = Finset.univ := by
      ext a; simp [em]
    rw [hunion, Finset.card_univ]
  omega

private lemma card_fin_lt_eq {h t : ℕ} (hth : t ≤ h) :
    #(Finset.univ.filter (fun i : Fin h => i.val < t)) = t := by
  have heq : Finset.univ.filter (fun i : Fin h => i.val < t) =
      Finset.univ.image (fun j : Fin t => (⟨j.val, by omega⟩ : Fin h)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  rw [heq, Finset.card_image_of_injective, Finset.card_fin]
  intro j₁ j₂ hj; exact Fin.ext (congrArg Fin.val hj : (⟨j₁.val, by omega⟩ : Fin h).val = _)

private lemma exists_equiv_split_of_card {α : Type*} [Fintype α] {h t : ℕ}
    (hcard : Fintype.card α = h) (P : α → Prop) [DecidablePred P]
    (ht : #(Finset.univ.filter P) = t) :
    ∃ e : Fin h ≃ α, ∀ i : Fin h, P (e i) ↔ i.val < t := by
  classical
  let S₀ := Finset.univ.filter fun a => ¬ P a
  let T₁ := Finset.univ.filter fun i : Fin h => i.val < t
  let T₀ := Finset.univ.filter fun i : Fin h => ¬ i.val < t
  have hT₁ : #T₁ = t := card_fin_lt_eq (by rw [← ht, ← hcard]; exact Finset.card_le_univ _)
  have hS₀ : #S₀ = h - t := by rw [card_filter_not_eq, hcard, ht]
  have hT₀ : #T₀ = h - t := by rw [card_filter_not_eq, Fintype.card_fin, hT₁]
  let e₁ := Finset.equivOfCardEq (hT₁.trans ht.symm)
  let e₀ := Finset.equivOfCardEq (hT₀.trans hS₀.symm)
  let g : Fin h → α := fun i =>
    if hi : i.val < t then (e₁ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
    else (e₀ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hgP : ∀ i : Fin h, P (g i) ↔ i.val < t := fun i => by
    dsimp [g]; split_ifs with hi
    · exact ⟨fun _ => hi, fun _ => (Finset.mem_filter.mp (e₁ _).2).2⟩
    · exact ⟨fun hp => ((Finset.mem_filter.mp (e₀ _).2).2 hp).elim, fun hlt => (hi hlt).elim⟩
  have hinj : Function.Injective g := fun i j hij => by
    by_cases hi : i.val < t <;> by_cases hj : j.val < t
    · exact congrArg Subtype.val
        (e₁.injective (Subtype.ext (by simp only [g, hi, hj, ↓reduceDIte] at hij; exact hij)))
    · exact (hj ((hgP j).mp (hij ▸ (hgP i).mpr hi))).elim
    · exact (hi ((hgP i).mp (hij.symm ▸ (hgP j).mpr hj))).elim
    · exact congrArg Subtype.val
        (e₀.injective (Subtype.ext (by simp only [g, hi, hj, ↓reduceDIte] at hij; exact hij)))
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj, by rw [Fintype.card_fin, hcard]⟩), hgP⟩

/-- For any Boolean `h`-tuple `w` with exactly `t` entries equal to `1`, the partial polymorphism
clone of `{x | x ≠ w}` coincides with `Set.pPol (deltaRel t h)`. -/
theorem pPol_compl_singleton_eq_pPol_deltaRel {h t : ℕ} {w : Fin h → Fin 2}
    (hw : #{i : Fin h | w i = 1} = t) :
    Set.pPol {x : Fin h → Fin 2 | x ≠ w} = Set.pPol (deltaRel t h) := by
  obtain ⟨π, hπ⟩ := exists_equiv_split_of_card (Fintype.card_fin h) (fun i : Fin h => w i = 1) hw
  have hwπ : ∀ i : Fin h, w (π i) = thresholdTuple t h i := fun i => by
    by_cases hi : i.val < t
    · simp [(hπ i).mpr hi, hi]
    · simp [(fin2_eq_zero_or_one (w (π i))).resolve_right (fun h1 => hi ((hπ i).mp h1)), hi]
  have hrel : {x : Fin h → Fin 2 | (fun i : Fin h => x (π i)) ∈ deltaRel t h} =
      {x : Fin h → Fin 2 | x ≠ w} := by
    ext x; simp only [Set.mem_ofPred_eq, ne_eq, mem_deltaRel_iff]
    refine ⟨fun hne heq => hne (funext fun i => ?_), fun hne heq => hne (funext fun j => ?_)⟩
    · rw [heq, hwπ i]
    · have h1 := congrFun heq (π.symm j)
      rw [← hwπ (π.symm j), Equiv.apply_symm_apply] at h1; exact h1
  rw [← hrel]; exact Set.pPol_permute_eq (deltaRel t h) π

/-- $\Delta_1^2 = \{0,1\}^2 \setminus \{(1,0)\}$ coincides with the binary order `x 0 ≤ x 1`. -/
theorem deltaRel_one_two_eq_le : deltaRel 1 2 = {x : Fin 2 → Fin 2 | x 0 ≤ x 1} := by
  ext x; simp only [mem_deltaRel_iff, ne_eq, Set.mem_ofPred_eq]
  rcases fin2_eq_zero_or_one (x 0) with h0 | h0 <;> rcases fin2_eq_zero_or_one (x 1) with h1 | h1
  · exact ⟨fun _ => by simp [h0, h1], fun _ heq => by have := congrFun heq 0; simp [h0] at this⟩
  · exact ⟨fun _ => by simp [h0, h1], fun _ heq => by have := congrFun heq 0; simp [h0] at this⟩
  · refine ⟨fun hne => (hne (funext fun i => ?_)).elim, fun hle => by simp [h0, h1] at hle⟩
    fin_cases i <;> simp [h0, h1]
  · exact ⟨fun _ => by simp [h0, h1], fun _ heq => by have := congrFun heq 1; simp [h1] at this⟩

/-- `(1, 0)` does not belong to $\Delta_1^2$. -/
theorem not_mem_deltaRel_one_two : ![(1 : Fin 2), 0] ∉ deltaRel 1 2 := by
  rw [mem_deltaRel_iff, not_not]; ext i; fin_cases i <;> rfl

/-- $\mathrm{pPol}(\Delta_1^2) = \mathrm{pPol}(\{0,1\}^2 \setminus \{(0,1)\})$. -/
theorem pPol_deltaRel_one_two_eq :
    Set.pPol (deltaRel 1 2) = Set.pPol {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} := by
  symm; apply pPol_compl_singleton_eq_pPol_deltaRel; decide

/-- $\mathrm{pPol}(\mathcal{F}^{(2)}) = \mathrm{pPol}(\Delta_1^2)$. -/
theorem pPolFamilyF_two_eq : pPolFamilyF 2 = Set.pPol (deltaRel 1 2) := by
  ext p; rw [mem_pPolFamilyF_iff, Set.mem_pPol_iff]
  exact ⟨fun h => h 1 le_rfl (by omega), fun h t ht hth => (by omega : t = 1) ▸ h⟩

private lemma deltaRel_one_two_eq_three_tuples :
    deltaRel 1 2 = {x : Fin 2 → Fin 2 | x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 1]} := by
  ext x; rw [mem_deltaRel_iff, Set.mem_ofPred_eq]
  have h01 : ∀ a b : Fin 2, x = ![a, b] ↔ x 0 = a ∧ x 1 = b := fun a b =>
    ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => funext fun i => by
      fin_cases i <;> simp [h0, h1]⟩
  have h10 : x = thresholdTuple 1 2 ↔ x 0 = 1 ∧ x 1 = 0 :=
    ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => funext fun i => by
      fin_cases i <;> simp [h0, h1]⟩
  rw [ne_eq, h10, h01, h01, h01]
  rcases fin2_eq_zero_or_one (x 0) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (x 1) with h1 | h1 <;> simp [h0, h1]

/-- $\mathcal{F}^{(2)} = \{\{(0, 0), (0, 1), (1, 1)\}\}$. -/
theorem familyF_two_eq :
    familyF 2 = {{x : Fin 2 → Fin 2 | x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 1]}} := by
  ext ρ; rw [mem_familyF_iff, Set.mem_singleton_iff, ← deltaRel_one_two_eq_three_tuples]
  exact ⟨fun ⟨t, ht, hth, hρ⟩ => (by omega : t = 1) ▸ hρ,
    fun hρ => ⟨1, le_rfl, by omega, hρ⟩⟩

/-- The relation `{(0, 0), (1, 1), (1, 0)}` does not belong to `familyF 2`. -/
theorem printed_set_not_mem_familyF_two :
    ({x : Fin 2 → Fin 2 | x = ![0, 0] ∨ x = ![1, 1] ∨ x = ![1, 0]} : Set (Fin 2 → Fin 2)) ∉
      familyF 2 := by
  rw [mem_familyF_iff]; rintro ⟨t, ht, hth, hρ⟩
  obtain rfl : t = 1 := by omega
  have hmem : ![(1 : Fin 2), 0] ∈ deltaRel 1 2 := by rw [← hρ]; exact Or.inr (Or.inr rfl)
  exact not_mem_deltaRel_one_two hmem

/-- $\mathcal{F}^{(3)} = \{\{0, 1\}^3 \setminus \{(1, 0, 0)\},\,
\{0, 1\}^3 \setminus \{(1, 1, 0)\}\}$. -/
theorem familyF_three_eq :
    familyF 3 =
      {{x : Fin 3 → Fin 2 | x ≠ ![1, 0, 0]}, {x : Fin 3 → Fin 2 | x ≠ ![1, 1, 0]}} := by
  have hv1 : thresholdTuple 1 3 = ![1, 0, 0] := by ext i; fin_cases i <;> rfl
  have hv2 : thresholdTuple 2 3 = ![1, 1, 0] := by ext i; fin_cases i <;> rfl
  ext ρ; simp only [mem_familyF_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, ht, hth, hρ⟩ => ?_, fun hρ => ?_⟩
  · rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · exact Or.inl (by simp [hρ, deltaRel, hv1])
    · exact Or.inr (by simp [hρ, deltaRel, hv2])
  · rcases hρ with rfl | rfl
    · exact ⟨1, le_rfl, by omega, by simp [deltaRel, hv1]⟩
    · exact ⟨2, by omega, by omega, by simp [deltaRel, hv2]⟩

/-- $\mathrm{pPol}(\mathcal{F}^{(3)}) =
\mathrm{pPol}(\Delta_1^3) \cap \mathrm{pPol}(\Delta_2^3)$. -/
theorem pPolFamilyF_three_eq :
    (pPolFamilyF 3 : Set (PartialOp (Fin 2))) =
      (Set.pPol (deltaRel 1 3) : Set (PartialOp (Fin 2))) ∩
        (Set.pPol (deltaRel 2 3) : Set (PartialOp (Fin 2))) := by
  ext p; simp only [SetLike.mem_coe, mem_pPolFamilyF_iff, Set.mem_inter_iff, Set.mem_pPol_iff]
  refine ⟨fun h => ⟨h 1 le_rfl (by omega), h 2 (by omega) (by omega)⟩, fun ⟨h1, h2⟩ t ht hth => ?_⟩
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> assumption

/-- $\mathbf{v}_2^4 = (1, 1, 0, 0)$. -/
theorem thresholdTuple_two_four : thresholdTuple 2 4 = ![1, 1, 0, 0] := by
  ext i; fin_cases i <;> rfl

/-- Coordinate permutation equivalence between $\lambda = \{0,1\}^4 \setminus \{(0,1,0,1)\}$ and
$\Delta_2^4$: $(x_1, x_2, x_3, x_4) \in \lambda \iff (x_2, x_4, x_1, x_3) \in \Delta_2^4$. -/
theorem mem_compl_zero_one_zero_one_iff (x : Fin 4 → Fin 2) :
    x ∈ ({y : Fin 4 → Fin 2 | y ≠ ![0, 1, 0, 1]} : Set (Fin 4 → Fin 2)) ↔
      ![x 1, x 3, x 0, x 2] ∈ deltaRel 2 4 := by
  simp only [Set.mem_ofPred_eq, ne_eq, mem_deltaRel_iff, thresholdTuple_two_four]
  refine ⟨fun hne heq => hne (funext fun i => ?_), fun hne heq => hne (funext fun i => ?_)⟩
  · fin_cases i <;> [exact congrFun heq 2; exact congrFun heq 0; exact congrFun heq 3;
      exact congrFun heq 1]
  · fin_cases i <;> [exact congrFun heq 1; exact congrFun heq 3; exact congrFun heq 0;
      exact congrFun heq 2]

/-- $\mathrm{pPol}(\Delta_2^4) = \mathrm{pPol}(\{0,1\}^4 \setminus \{(0,1,0,1)\})$. -/
theorem pPol_deltaRel_two_four_eq :
    Set.pPol (deltaRel 2 4) = Set.pPol {y : Fin 4 → Fin 2 | y ≠ ![0, 1, 0, 1]} := by
  symm; apply pPol_compl_singleton_eq_pPol_deltaRel; decide

private def boolNegFun : (Fin 1 → Fin 2) →. Fin 2 := PFun.lift fun x : Fin 1 → Fin 2 => 1 - x 0
private def boolNegOp : PartialOp (Fin 2) := ⟨1, le_rfl, boolNegFun⟩

private lemma boolNegOp_not_mem_pPol_deltaRel_one_two : boolNegOp ∉ Set.pPol (deltaRel 1 2) := by
  rw [Set.mem_pPol_iff, Set.preservesPFun_iff]; intro hpres
  let M : Fin 2 → Fin 1 → Fin 2 := fun i _ => if i = 0 then 0 else 1
  have hcol : ∀ j : Fin 1, (fun i : Fin 2 => M i j) ∈ deltaRel 1 2 := fun _ => by
    rw [deltaRel_one_two_eq_le]; decide
  exact not_mem_deltaRel_one_two (hpres M ![1, 0] hcol fun i => by
    fin_cases i <;> simp [boolNegOp, boolNegFun, M, PFun.coe_val])

private lemma le_and_one_sub_le_eq {a b : Fin 2} (h1 : a ≤ b) (h2 : 1 - a ≤ 1 - b) : a = b := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp_all

private lemma boolNegOp_mem_of_not_pPol_deltaRel_one_two {C : PartialClone (Fin 2)}
    (hsub_le : (Set.pPol (deltaRel 1 2) : Set (PartialOp (Fin 2))) ⊆ (C : Set (PartialOp (Fin 2))))
    {f : PartialOp (Fin 2)} (hfC : f ∈ C) (hf_not : f ∉ Set.pPol (deltaRel 1 2)) :
    boolNegOp ∈ C := by
  rw [Set.mem_pPol_iff, Set.preservesPFun_iff] at hf_not; push Not at hf_not
  obtain ⟨M, y, hcol, hy, hy_not⟩ := hf_not
  have hMle : ∀ j : Fin f.arity, M 0 j ≤ M 1 j := fun j => by
    have hj := hcol j; rwa [deltaRel_one_two_eq_le] at hj
  have hy01 : y 0 = 1 ∧ y 1 = 0 := by
    rw [deltaRel_one_two_eq_le] at hy_not
    rcases fin2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
      rcases fin2_eq_zero_or_one (y 1) with hy1 | hy1 <;> simp_all
  let g : Fin f.arity → (Fin 1 → Fin 2) →. Fin 2 := fun j =>
    if M 0 j = 1 then PFun.pure 1 else if M 1 j = 0 then PFun.pure 0 else PFun.proj (Fin 2) 1 0
  have hgC : ∀ j : Fin f.arity, (⟨1, le_rfl, g j⟩ : PartialOp (Fin 2)) ∈ C := fun j => by
    apply hsub_le; rw [SetLike.mem_coe, Set.mem_pPol_iff]; dsimp [g]; split_ifs
    · exact Set.preservesPFun_const_of_diag le_rfl (PFun.isConst_pure 1)
        (diag_mem_deltaRel le_rfl (by omega))
    · exact Set.preservesPFun_const_of_diag le_rfl (PFun.isConst_pure 0)
        (diag_mem_deltaRel le_rfl (by omega))
    · exact Set.preservesPFun_proj 0 (deltaRel 1 2)
  have hneg_eq : PFun.superpose f.op g = boolNegFun := PFun.ext fun x z => by
    rw [PFun.mem_superpose_iff]
    let b : Fin 2 := x 0; let ub : Fin f.arity → Fin 2 := if b = 0 then M 0 else M 1
    let yb : Fin 2 := if b = 0 then 1 else 0
    have hgu : ∀ j : Fin f.arity, ub j ∈ g j x := fun j => by
      have hle := hMle j; dsimp [ub, g, b]
      rcases fin2_eq_zero_or_one (x 0) with hb | hb <;>
        rcases fin2_eq_zero_or_one (M 0 j) with h0 | h0 <;>
        rcases fin2_eq_zero_or_one (M 1 j) with h1 | h1 <;>
        simp_all [PFun.mem_proj, PFun.pure, Part.mem_some_iff]
    have hyb : yb ∈ f.op ub := by
      rcases fin2_eq_zero_or_one b with hb | hb <;> simp [ub, yb, hb, hy01.1 ▸ hy 0, hy01.2 ▸ hy 1]
    have hnegb : 1 - x 0 = yb := by rcases fin2_eq_zero_or_one b with hb | hb <;> simp [b, yb, hb]
    refine ⟨fun ⟨u, hu, hfu⟩ => ?_, fun hz => ?_⟩
    · rw [funext fun j => Part.mem_unique (hu j) (hgu j)] at hfu
      simp [boolNegFun, PFun.coe_val, Part.mem_unique hfu hyb, hnegb]
    · simp only [boolNegFun, PFun.coe_val, Part.mem_some_iff, hnegb] at hz
      exact ⟨ub, hgu, hz ▸ hyb⟩
  have hsup := C.superpose_mem hfC hgC
  have heq : (⟨1, le_rfl, PFun.superpose f.op g⟩ : PartialOp (Fin 2)) = boolNegOp := by
    simp only [boolNegOp, hneg_eq]
  rwa [← heq]

/-- $\mathrm{pPol}(\Delta_1^2) = \mathrm{pPol}(\le)$ is a maximal partial clone on `Fin 2`: it is
proper, and any partial clone `C` strictly containing it contains every positive-arity partial
operation on `Fin 2`. -/
theorem pPol_deltaRel_one_two_maximal_partialClone :
    (Set.pPol (deltaRel 1 2) : Set (PartialOp (Fin 2))) ≠ Set.univ ∧
      ∀ C : PartialClone (Fin 2),
        (Set.pPol (deltaRel 1 2) : Set (PartialOp (Fin 2))) ⊂ (C : Set (PartialOp (Fin 2))) →
          (C : Set (PartialOp (Fin 2))) = Set.univ := by
  refine ⟨fun huniv => ?_, fun C ⟨hsub_le, hnot_le⟩ => ?_⟩
  · have hmem : boolNegOp ∈ (Set.pPol (deltaRel 1 2) : Set (PartialOp (Fin 2))) :=
      huniv.symm ▸ Set.mem_univ boolNegOp
    exact boolNegOp_not_mem_pPol_deltaRel_one_two hmem
  obtain ⟨f, hfC, hf_not⟩ := Set.not_subset.mp hnot_le
  have hnegC := boolNegOp_mem_of_not_pPol_deltaRel_one_two hsub_le hfC hf_not
  ext q; simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
  let m : ℕ := q.arity; have hm : 1 ≤ m := q.arity_pos
  let leftT : (Fin (2 * m) → Fin 2) → Fin m → Fin 2 := fun z j => z ⟨j.val, by omega⟩
  let rightT : (Fin (2 * m) → Fin 2) → Fin m → Fin 2 := fun z j => z ⟨m + j.val, by omega⟩
  let h' : (Fin (2 * m) → Fin 2) →. Fin 2 := fun z =>
    ⟨leftT z ∈ q.op.Dom ∧ rightT z = fun j => 1 - leftT z j, fun hz => q.op.fn (leftT z) hz.1⟩
  have hh'_pres : Set.PreservesPFun h' (deltaRel 1 2) := by
    rw [Set.preservesPFun_iff]; intro A w hAcol hw
    have hAeq : A 0 = A 1 := by
      ext c; have hc_lt : c.val < 2 * m := c.isLt
      let j : Fin m := if hc : c.val < m then ⟨c.val, hc⟩ else ⟨c.val - m, by omega⟩
      have hcol1 := hAcol ⟨j.val, by omega⟩; have hcol2 := hAcol ⟨m + j.val, by omega⟩
      rw [deltaRel_one_two_eq_le] at hcol1 hcol2
      change A 0 ⟨j.val, by omega⟩ ≤ A 1 ⟨j.val, by omega⟩ at hcol1
      change A 0 ⟨m + j.val, by omega⟩ ≤ A 1 ⟨m + j.val, by omega⟩ at hcol2
      have hr0 : A 0 ⟨m + j.val, by omega⟩ = 1 - A 0 ⟨j.val, by omega⟩ := congrFun (hw 0).1.2 j
      have hr1 : A 1 ⟨m + j.val, by omega⟩ = 1 - A 1 ⟨j.val, by omega⟩ := congrFun (hw 1).1.2 j
      rw [hr0, hr1] at hcol2; have hj_eq := le_and_one_sub_le_eq hcol1 hcol2
      by_cases hc : c.val < m
      · have hcj : c = ⟨j.val, by omega⟩ := Fin.ext (by dsimp [j]; simp [hc]); rw [hcj, hj_eq]
      · have hcj : c = ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp [j]; simp [hc]; omega)
        rw [hcj, hr0, hr1, hj_eq]
    have hw01 : w 0 = w 1 := by rw [← (hw 0).2, ← (hw 1).2]; simp only [h', congrArg leftT hAeq]
    have hw_diag : w = fun _ : Fin 2 => w 0 := funext fun i => by fin_cases i <;> simp [hw01]
    rw [hw_diag]; exact diag_mem_deltaRel le_rfl (by omega) (w 0)
  have hh'C : (⟨2 * m, by omega, h'⟩ : PartialOp (Fin 2)) ∈ C :=
    hsub_le ((Set.mem_pPol_iff (deltaRel 1 2) ⟨2 * m, by omega, h'⟩).mpr hh'_pres)
  let g' : Fin (2 * m) → (Fin m → Fin 2) →. Fin 2 := fun c =>
    if hc : c.val < m then PFun.proj (Fin 2) m ⟨c.val, hc⟩
    else PFun.superpose boolNegFun fun _ : Fin 1 => PFun.proj (Fin 2) m ⟨c.val - m, by omega⟩
  have hg'C : ∀ c : Fin (2 * m), (⟨m, hm, g' c⟩ : PartialOp (Fin 2)) ∈ C := fun c => by
    dsimp [g']
    split_ifs <;> [exact C.proj_mem hm _; exact C.superpose_mem hnegC fun _ => C.proj_mem hm _]
  have hq_eq : PFun.superpose h' g' = q.op := PFun.ext fun x z => by
    rw [PFun.mem_superpose_iff]
    let u₀ : Fin (2 * m) → Fin 2 := fun c =>
      if hc : c.val < m then x ⟨c.val, hc⟩ else 1 - x ⟨c.val - m, by omega⟩
    have hgu₀ : ∀ c : Fin (2 * m), u₀ c ∈ g' c x := fun c => by
      dsimp [u₀, g']; split_ifs with hc
      · exact (PFun.mem_proj (Fin 2) m _ x _).mpr rfl
      · rw [PFun.mem_superpose_iff]
        exact ⟨fun _ => x ⟨c.val - m, by omega⟩, fun _ => (PFun.mem_proj _ _ _ _ _).mpr rfl,
          by simp [boolNegFun, PFun.coe_val]⟩
    have hleft_u₀ : leftT u₀ = x := by ext j; simp [leftT, u₀, j.isLt]
    have hright_u₀ : rightT u₀ = fun j => 1 - x j := funext fun j => by
      have hj_lt : j.val < m := j.isLt; dsimp [rightT, u₀]
      split_ifs <;> [omega; exact congrArg (fun k => 1 - x k) (Fin.ext (by dsimp; omega))]
    refine ⟨fun ⟨u, hu, hhu⟩ => ?_, fun hz => ?_⟩
    · rw [funext fun c => Part.mem_unique (hu c) (hgu₀ c)] at hhu
      obtain ⟨⟨hxdom, _⟩, hval⟩ := hhu; exact hval ▸ (hleft_u₀ ▸ Part.get_mem hxdom)
    · have hxdom : x ∈ q.op.Dom := (PFun.mem_dom q.op x).mpr ⟨z, hz⟩
      have hu_dom : leftT u₀ ∈ q.op.Dom ∧ rightT u₀ = fun j => 1 - leftT u₀ j := by
        rw [hleft_u₀, hright_u₀]; exact ⟨hxdom, rfl⟩
      exact ⟨u₀, hgu₀, ⟨hu_dom, Part.mem_unique (hleft_u₀ ▸ Part.get_mem hu_dom.1) hz⟩⟩
  have hsup := C.superpose_mem hh'C hg'C
  have hq_rec : (⟨m, hm, PFun.superpose h' g'⟩ : PartialOp (Fin 2)) = q := by
    cases q; simp only [m, hq_eq]
  rwa [← hq_rec]

/-- $\mathrm{pPol}(\Delta_1^2) = \mathrm{pPol}(\le)$ is also a maximal strong partial clone on
`Fin 2`. -/
theorem pPol_deltaRel_one_two_maximal_strongPartialClone :
    (Set.pPol (deltaRel 1 2) : Set (PartialOp (Fin 2))) ≠ Set.univ ∧
      ∀ C : StrongPartialClone (Fin 2),
        (Set.pPol (deltaRel 1 2) : Set (PartialOp (Fin 2))) ⊂ (C : Set (PartialOp (Fin 2))) →
          (C : Set (PartialOp (Fin 2))) = Set.univ := by
  exact ⟨pPol_deltaRel_one_two_maximal_partialClone.1,
    fun C hsub => pPol_deltaRel_one_two_maximal_partialClone.2 C.toPartialClone hsub⟩

private lemma pPol_deltaRel_relabel_subset {t h t' h' : ℕ} (σ : Fin h → Fin h')
    (hcomp : ∀ i : Fin h, thresholdTuple t' h' (σ i) = thresholdTuple t h i)
    (hsurj : Function.Surjective σ) :
    (Set.pPol (deltaRel t h) : Set (PartialOp (Fin 2))) ⊆
      (Set.pPol (deltaRel t' h') : Set (PartialOp (Fin 2))) := by
  have hrel :
      {x : Fin h' → Fin 2 | (fun i : Fin h => x (σ i)) ∈ deltaRel t h} = deltaRel t' h' := by
    ext x; simp only [Set.mem_ofPred_eq, mem_deltaRel_iff, ne_eq]
    refine ⟨fun hne heq => hne (funext fun i => ?_), fun hne heq => hne (funext fun j => ?_)⟩
    · rw [heq, hcomp i]
    · obtain ⟨i, rfl⟩ := hsurj j; exact (congrFun heq i).trans (hcomp i).symm
  rw [← hrel]; exact Set.pPol_relabel_subset (deltaRel t h) σ

/-- Coordinate-duplication identity for $\Delta_t^h$: for `t < h`, a tuple `x : Fin h → Fin 2`
belongs to $\Delta_t^h$ if and only if duplicating its last coordinate yields a tuple in
$\Delta_t^{h+1}$. -/
theorem deltaRel_eq_duplicate_last {t h : ℕ} (hth : t < h) :
    deltaRel t h = {x : Fin h → Fin 2 |
      (fun i : Fin (h + 1) =>
        x (if hi : i.val < h then ⟨i.val, hi⟩ else ⟨h - 1, by omega⟩)) ∈
          deltaRel t (h + 1)} := by
  ext x; simp only [Set.mem_ofPred_eq, mem_deltaRel_iff, ne_eq]
  refine ⟨fun hne heq => hne (funext fun j => ?_), fun hne heq => hne (funext fun i => ?_)⟩
  · simpa [j.isLt] using congrFun heq ⟨j.val, by omega⟩
  · split_ifs with hi
    · exact congrFun heq ⟨i.val, hi⟩
    · have hnot1 : ¬ (h - 1 < t) := by omega
      have hnot2 : ¬ (i.val < t) := by omega
      simpa [hnot1, hnot2] using congrFun heq ⟨h - 1, by omega⟩

/-- For `t < h`, $\mathrm{pPol}(\Delta_t^{h+1}) \subseteq \mathrm{pPol}(\Delta_t^h)$. -/
theorem pPol_deltaRel_succ_subset {t h : ℕ} (hth : t < h) :
    (Set.pPol (deltaRel t (h + 1)) : Set (PartialOp (Fin 2))) ⊆
      (Set.pPol (deltaRel t h) : Set (PartialOp (Fin 2))) := by
  rw [deltaRel_eq_duplicate_last hth]; exact Set.pPol_relabel_subset (deltaRel t (h + 1)) _

/-- For `1 ≤ t < h`, $\bigcap_{j=1}^h \mathrm{pPol}(\Delta_j^{h+1}) \subseteq
\mathrm{pPol}(\Delta_t^h)$. -/
theorem iInter_pPol_deltaRel_succ_subset {t h : ℕ} (ht : 1 ≤ t) (hth : t < h) :
    (⋂ j : {j : ℕ // 1 ≤ j ∧ j ≤ h},
      (Set.pPol (deltaRel j.1 (h + 1)) : Set (PartialOp (Fin 2)))) ⊆
      (Set.pPol (deltaRel t h) : Set (PartialOp (Fin 2))) := by
  exact (Set.iInter_subset _ ⟨t, ht, by omega⟩).trans (pPol_deltaRel_succ_subset hth)

/-- For every `h : ℕ`,
$\mathrm{pPol}(\mathcal{F}^{(h+1)}) \subseteq \mathrm{pPol}(\mathcal{F}^{(h)})$. -/
theorem pPolFamilyF_succ_subset (h : ℕ) :
    (pPolFamilyF (h + 1) : Set (PartialOp (Fin 2))) ⊆
      (pPolFamilyF h : Set (PartialOp (Fin 2))) := by
  intro p hp; rw [SetLike.mem_coe, mem_pPolFamilyF_iff] at hp ⊢
  exact fun t ht hth => (Set.mem_pPol_iff _ p).mp
    (pPol_deltaRel_succ_subset hth ((Set.mem_pPol_iff _ p).mpr (hp t ht (by omega))))

private lemma phiOp_not_mem_pPol_deltaRel_one {h : ℕ} (hh : 2 ≤ h) :
    (⟨h + 1, by omega, phiOp (by decide : 2 ≤ 2) (h + 1)⟩ : PartialOp (Fin 2)) ∉
      Set.pPol (deltaRel 1 (h + 1)) := by
  have hk : 2 ≤ 2 := le_rfl; have hn : 3 ≤ h + 1 := by omega
  rw [Set.mem_pPol_iff, Set.preservesPFun_iff]; intro hpres
  let M : Fin (h + 1) → Fin (h + 1) → Fin 2 := phiRow hk
  have hcol : ∀ j : Fin (h + 1), (fun i : Fin (h + 1) => M i j) ∈ deltaRel 1 (h + 1) := by
    intro j; rw [mem_deltaRel_iff]; intro heq; by_cases hj0 : j.val = 0
    · have h0 := congrFun heq (0 : Fin (h + 1))
      dsimp [M] at h0; rw [phiRow_zero_apply hk (Fin.val_zero _) j] at h0; simp [hj0] at h0
    · have hj := congrFun heq j; simp [M, phiRow_pos_apply hk hj0 j, hj0] at hj
  have hy : ∀ i : Fin (h + 1), thresholdTuple 1 (h + 1) i ∈ phiOp hk (h + 1) (M i) := fun i => by
    by_cases hi0 : i.val = 0 <;> simpa [M, hi0] using phiRow_mem_phiOp hk hn i
  exact hpres M (thresholdTuple 1 (h + 1)) hcol hy rfl

/-- For every `h ≥ 2`, the inclusion $\mathrm{pPol}(\mathcal{F}^{(h+1)}) \subsetneq
\mathrm{pPol}(\mathcal{F}^{(h)})$ is strict. -/
theorem pPolFamilyF_strictAnti {h : ℕ} (hh : 2 ≤ h) :
    (pPolFamilyF (h + 1) : Set (PartialOp (Fin 2))) ⊂
      (pPolFamilyF h : Set (PartialOp (Fin 2))) := by
  refine ⟨pPolFamilyF_succ_subset h, Set.not_subset.mpr
    ⟨⟨h + 1, by omega, phiOp (by decide : 2 ≤ 2) (h + 1)⟩, ?_, fun hmem => ?_⟩⟩
  · rw [SetLike.mem_coe, mem_pPolFamilyF_iff]
    exact fun t _ _ => phiOp_preservesPFun_of_lt (by decide : 2 ≤ 2) (by omega : 3 ≤ h + 1)
      (by omega : h < h + 1) (deltaRel t h)
  · rw [SetLike.mem_coe, mem_pPolFamilyF_iff] at hmem
    exact phiOp_not_mem_pPol_deltaRel_one hh ((Set.mem_pPol_iff _ _).mpr (hmem 1 le_rfl (by omega)))

/-- Every positive-arity partial operation on `Fin 2` that is neither a partial projection nor a
partial constant fails to belong to `pPolFamilyF h` for some `h ≥ 2`. -/
theorem exists_not_mem_pPolFamilyF (p : PartialOp (Fin 2))
    (hproj : ¬ PFun.IsPartialProj p.op) (hconst : ¬ PFun.IsConst p.op) :
    ∃ h : ℕ, 2 ≤ h ∧ p ∉ pPolFamilyF h := by
  classical
  let D : Finset (Fin p.arity → Fin 2) := Finset.univ.filter fun x => x ∈ p.op.Dom; let h : ℕ := #D
  obtain ⟨x₀, y₀, x₁, y₁, hy₀, hy₁, hyne⟩ :
      ∃ x₀ y₀ x₁ y₁, y₀ ∈ p.op x₀ ∧ y₁ ∈ p.op x₁ ∧ y₀ ≠ y₁ := by
    by_contra hall; push Not at hall; exact hconst ((PFun.isConst_iff p.op).mpr hall)
  have hx₀D : x₀ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PFun.mem_dom _ _).mpr ⟨y₀, hy₀⟩⟩
  have hx₁D : x₁ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PFun.mem_dom _ _).mpr ⟨y₁, hy₁⟩⟩
  have hh2 : 2 ≤ h := Finset.one_lt_card.mpr
    ⟨x₀, hx₀D, x₁, hx₁D, fun heq => hyne (Part.mem_unique hy₀ (heq ▸ hy₁))⟩
  let val : D → Fin 2 := fun d => p.op.fn d.1 (Finset.mem_filter.mp d.2).2
  let t : ℕ := #(Finset.univ.filter fun d : D => val d = 1)
  have hv₀ : val ⟨x₀, hx₀D⟩ = y₀ := Part.mem_unique (Part.get_mem _) hy₀
  have hv₁ : val ⟨x₁, hx₁D⟩ = y₁ := Part.mem_unique (Part.get_mem _) hy₁
  have hex1 : ∃ d : D, val d = 1 := by
    rcases fin2_eq_zero_or_one y₀ with rfl | rfl
    · exact ⟨⟨x₁, hx₁D⟩, hv₁.trans ((fin2_eq_zero_or_one y₁).resolve_left hyne.symm)⟩
    · exact ⟨⟨x₀, hx₀D⟩, hv₀⟩
  have hex0 : ∃ d : D, ¬ val d = 1 := by
    rcases fin2_eq_zero_or_one y₀ with rfl | rfl
    · exact ⟨⟨x₀, hx₀D⟩, by simp [hv₀]⟩
    · exact ⟨⟨x₁, hx₁D⟩, fun h1 => hyne (hv₁.symm.trans h1).symm⟩
  have ht1 : 1 ≤ t := Finset.card_pos.mpr
    ⟨hex1.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex1.choose_spec⟩⟩
  have hth : t < h := by
    have hnot_pos : 0 < #(Finset.univ.filter fun d : D => ¬ val d = 1) := Finset.card_pos.mpr
      ⟨hex0.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex0.choose_spec⟩⟩
    rw [card_filter_not_eq, Fintype.card_coe] at hnot_pos; change 0 < h - t at hnot_pos; omega
  obtain ⟨e, he⟩ := exists_equiv_split_of_card (Fintype.card_coe D) (fun d : D => val d = 1) rfl
  have hval_e : ∀ i : Fin h, val (e i) = thresholdTuple t h i := fun i => by
    by_cases hi : i.val < t
    · simp [(he i).mpr hi, hi]
    · simp [(fin2_eq_zero_or_one (val (e i))).resolve_right (fun h1 => hi ((he i).mp h1)), hi]
  refine ⟨h, hh2, fun hp => ?_⟩; rw [mem_pPolFamilyF_iff] at hp
  let N : Fin h → Fin p.arity → Fin 2 := fun i => (e i).1
  have hnot_all_col : ¬ ∀ j : Fin p.arity, (fun i : Fin h => N i j) ∈ deltaRel t h := fun hall =>
    (Set.preservesPFun_iff p.op (deltaRel t h)).mp (hp t ht1 hth) N (thresholdTuple t h) hall
      (fun i => by rw [← hval_e i]; exact Part.get_mem (Finset.mem_filter.mp (e i).2).2) rfl
  obtain ⟨j, hj⟩ := not_forall.mp hnot_all_col; rw [mem_deltaRel_iff, not_not] at hj
  apply hproj; rw [PFun.isPartialProj_def]
  refine ⟨j, (PFun.isSubfunction_def _ _).mpr fun x y hy => ?_⟩
  have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PFun.mem_dom _ _).mpr ⟨y, hy⟩⟩
  let i : Fin h := e.symm ⟨x, hxD⟩; have hei : e i = ⟨x, hxD⟩ := e.apply_symm_apply ⟨x, hxD⟩
  have hcol_i : x j = thresholdTuple t h i := by simpa [N, hei] using congrFun hj i
  have hmem : val (e i) ∈ p.op x := by
    dsimp [val]; rw [hei]; exact Part.get_mem (Finset.mem_filter.mp hxD).2
  rw [PFun.mem_proj, hcol_i, Part.mem_unique hy hmem, hval_e i]

/-- $\bigcap_{h \ge 2} \mathrm{pPol}(\mathcal{F}^{(h)})$ equals the strong partial clone generated
by all constant partial operations on `Fin 2`. -/
theorem iInter_pPolFamilyF_eq_generated_const :
    (⋂ h : {h : ℕ // 2 ≤ h}, (pPolFamilyF h.1 : Set (PartialOp (Fin 2)))) =
      (StrongPartialClone.generated (StrongPartialClone.allConstOps (Fin 2)) :
        Set (PartialOp (Fin 2))) := by
  refine Set.Subset.antisymm (fun p hp => ?_)
    (Set.subset_iInter fun h => generated_allConstOps_subset_pPolFamilyF h.1)
  rw [SetLike.mem_coe, StrongPartialClone.mem_generated_const_iff]
  by_contra hnot; push Not at hnot
  obtain ⟨h, hh, hnot_mem⟩ := exists_not_mem_pPolFamilyF p hnot.1 hnot.2
  exact hnot_mem (Set.mem_iInter.mp hp ⟨h, hh⟩)

/-- $\bigcap_{h \ge 2} \mathrm{pPol}(\mathcal{F}^{(h)})$ also equals the plain partial clone
generated by all constant partial operations on `Fin 2`. -/
theorem iInter_pPolFamilyF_eq_partialClone_generated_const :
    (⋂ h : {h : ℕ // 2 ≤ h}, (pPolFamilyF h.1 : Set (PartialOp (Fin 2)))) =
      (PartialClone.generated (StrongPartialClone.allConstOps (Fin 2)) :
        Set (PartialOp (Fin 2))) := by
  rw [iInter_pPolFamilyF_eq_generated_const, PartialClone.coe_generated_allConstOps]

/-- The infinite family $\{\Delta_t^h \mid h \ge 2,\, 1 \le t < h\}$ on `Fin 2` is hereditarily
strongly rigid. -/
theorem isHereditarilyStronglyRigidFamily_allDelta :
    IsHereditarilyStronglyRigidFamily
      (fun idx : Σ h : {h : ℕ // 2 ≤ h}, {t : ℕ // 1 ≤ t ∧ t < h.1} => idx.1.1)
      (fun idx => deltaRel idx.2.1 idx.1.1) := by
  rw [isHereditarilyStronglyRigidFamily_def, ← iInter_pPolFamilyF_eq_generated_const]
  ext p; simp only [SetLike.mem_coe, Set.mem_iInterPPol_iff, Set.mem_iInter, mem_pPolFamilyF_iff]
  exact ⟨fun h ⟨h0, hh0⟩ t ht hth => h ⟨⟨h0, hh0⟩, ⟨t, ht, hth⟩⟩,
    fun h ⟨⟨h0, hh0⟩, ⟨t, ht, hth⟩⟩ => h ⟨h0, hh0⟩ t ht hth⟩

/-- For every `n ≥ 1`,
$\mathrm{pPol}(\Delta_{n+1}^{2(n+1)}) \subseteq \mathrm{pPol}(\Delta_n^{2n})$. -/
theorem pPol_deltaRel_two_mul_succ_subset {n : ℕ} (hn : 1 ≤ n) :
    (Set.pPol (deltaRel (n + 1) (2 * (n + 1))) : Set (PartialOp (Fin 2))) ⊆
      (Set.pPol (deltaRel n (2 * n)) : Set (PartialOp (Fin 2))) := by
  let σ : Fin (2 * (n + 1)) → Fin (2 * n) := fun i =>
    if i.val = 0 then ⟨0, by omega⟩
    else if hi1 : i.val < 2 * n + 1 then ⟨i.val - 1, by omega⟩ else ⟨2 * n - 1, by omega⟩
  refine pPol_deltaRel_relabel_subset σ (fun i => ?_) (fun j => ⟨⟨j.val + 1, by omega⟩, ?_⟩)
  · dsimp [σ]; split_ifs <;> (simp only [thresholdTuple_apply]; split_ifs <;> omega)
  · have hj_lt : j.val < 2 * n := j.isLt; dsimp [σ]; split_ifs <;> simp_all

/-- For every `n ≥ 1`, the inclusion $\mathrm{pPol}(\Delta_{n+1}^{2(n+1)}) \subsetneq
\mathrm{pPol}(\Delta_n^{2n})$ is strict. -/
theorem pPol_deltaRel_two_mul_strictAnti {n : ℕ} (hn : 1 ≤ n) :
    (Set.pPol (deltaRel (n + 1) (2 * (n + 1))) : Set (PartialOp (Fin 2))) ⊂
      (Set.pPol (deltaRel n (2 * n)) : Set (PartialOp (Fin 2))) := by
  classical
  refine ⟨pPol_deltaRel_two_mul_succ_subset hn, Set.not_subset.mpr ?_⟩
  let m : ℕ := 2 * (n + 1); let t : ℕ := n + 1; let Cols := {w : Fin m → Fin 2 // w ∈ deltaRel t m}
  let K : ℕ := Fintype.card Cols; let eCol : Fin K ≃ Cols := (Fintype.equivFin Cols).symm
  have hK : 1 ≤ K := Fintype.card_pos_iff.mpr ⟨⟨_, diag_mem_deltaRel (by omega) (by omega) 0⟩⟩
  let M : Fin m → Fin K → Fin 2 := fun r c => (eCol c).1 r
  have hM_inj : Function.Injective M := fun r₁ r₂ heq => by
    by_contra hne; let w : Fin m → Fin 2 := fun r => if r = r₁ then 1 else 0
    have hw : w ∈ deltaRel t m := by
      rw [mem_deltaRel_iff]; intro hw_eq
      have h1 := congrFun hw_eq ⟨0, by omega⟩; have h2 := congrFun hw_eq ⟨1, by omega⟩
      simp only [w, thresholdTuple_apply, Nat.zero_lt_of_lt (by omega : 0 < t), ↓reduceIte,
        (by omega : 1 < t)] at h1 h2
      split_ifs at h1 h2 with hr0 hr1
      · have hv := congrArg Fin.val (hr0.trans hr1.symm); simp at hv
      · exact absurd h2 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    have hr := congrFun heq (eCol.symm ⟨w, hw⟩); simp only [M, Equiv.apply_symm_apply] at hr
    dsimp [w] at hr; split_ifs at hr <;> simp_all
  let ψ : (Fin K → Fin 2) →. Fin 2 := fun x =>
    ⟨∃ r : Fin m, M r = x, fun hx => thresholdTuple t m (Classical.choose hx)⟩
  have hψ_row : ∀ r : Fin m, thresholdTuple t m r ∈ ψ (M r) := fun r =>
    ⟨⟨r, rfl⟩, by simp only [ψ, hM_inj (Classical.choose_spec (⟨r, rfl⟩ : ∃ r', M r' = M r))]⟩
  refine ⟨⟨K, hK, ψ⟩, ?_, fun hmem => ?_⟩
  · rw [SetLike.mem_coe, Set.mem_pPol_iff, Set.preservesPFun_iff]; intro A y hAcol hy
    choose idx hidx_eq using fun q : Fin (2 * n) => (hy q).1
    obtain ⟨r₁, hr₁⟩ := not_forall.mp (fun hsurj : Function.Surjective idx => by
      have hle := Fintype.card_le_of_surjective idx hsurj; simp only [Fintype.card_fin, m] at hle
      omega)
    let w : Fin m → Fin 2 :=
      fun r => if r = r₁ then 1 - thresholdTuple t m r₁ else thresholdTuple t m r
    have hw : w ∈ deltaRel t m := by
      rw [mem_deltaRel_iff]; intro hw_eq; have h1 := congrFun hw_eq r₁
      simp only [w, ↓reduceIte, thresholdTuple_apply] at h1; split_ifs at h1 <;> (revert h1; decide)
    let c : Fin K := eCol.symm ⟨w, hw⟩
    have hy_eq : y = fun q : Fin (2 * n) => A q c := funext fun q => by
      have hne_r1 : idx q ≠ r₁ := fun heq => hr₁ ⟨q, heq⟩
      rw [Part.mem_unique (hy q) (hidx_eq q ▸ hψ_row (idx q)), ← hidx_eq q]; simp [M, c, w, hne_r1]
    rw [hy_eq]; exact hAcol c
  · rw [SetLike.mem_coe, Set.mem_pPol_iff, Set.preservesPFun_iff] at hmem
    exact hmem M (thresholdTuple t m) (fun c => (eCol c).2) hψ_row rfl

/-- $\bigcap_{n \ge 2} \mathrm{pPol}(\Delta_n^{2n})$ equals the strong partial clone generated by
all constant partial operations on `Fin 2`. -/
theorem iInter_pPol_deltaRel_two_mul_eq_generated_const :
    (⋂ n : {n : ℕ // 2 ≤ n},
      (Set.pPol (deltaRel n.1 (2 * n.1)) : Set (PartialOp (Fin 2)))) =
      (StrongPartialClone.generated (StrongPartialClone.allConstOps (Fin 2)) :
        Set (PartialOp (Fin 2))) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_iInter fun n => ?_)
  · rw [← iInter_pPolFamilyF_eq_generated_const]
    refine Set.mem_iInter.mpr fun ⟨h, hh⟩ => ?_
    rw [SetLike.mem_coe, mem_pPolFamilyF_iff]; dsimp only; intro t ht hth
    have hph : p ∈ Set.pPol (deltaRel h (2 * h)) := Set.mem_iInter.mp hp ⟨h, hh⟩
    let σ : Fin (2 * h) → Fin h := fun i =>
      if hi1 : i.val < t then ⟨i.val, by omega⟩
      else if i.val < h then ⟨0, by omega⟩
      else if hi3 : i.val < h + (h - t) then ⟨t + (i.val - h), by omega⟩ else ⟨t, hth⟩
    have hsub := pPol_deltaRel_relabel_subset (t' := t) σ (fun i => ?_) (fun j => ?_) hph
    · exact (Set.mem_pPol_iff _ p).mp hsub
    · dsimp [σ]; split_ifs <;> (simp only [thresholdTuple_apply]; split_ifs <;> omega)
    · by_cases hjt : j.val < t
      · refine ⟨⟨j.val, by omega⟩, ?_⟩; dsimp [σ]; split_ifs; simp_all
      · refine ⟨⟨h + (j.val - t), by omega⟩, ?_⟩; have hj_lt : j.val < h := j.isLt
        dsimp [σ]; split_ifs <;> first | omega | exact Fin.ext (by dsimp; omega)
  · exact StrongPartialClone.generated_le (Set.allConstOps_subset_pPol_of_diag
      (diag_mem_deltaRel (by omega : 1 ≤ n.1) (by omega : n.1 < 2 * n.1)))

/-- The infinite subfamily $\{\Delta_n^{2n} \mid n \ge 2\}$ on `Fin 2` is hereditarily strongly
rigid. -/
theorem isHereditarilyStronglyRigidFamily_deltaTwoMul :
    IsHereditarilyStronglyRigidFamily
      (fun n : {n : ℕ // 2 ≤ n} => 2 * n.1)
      (fun n => deltaRel n.1 (2 * n.1)) := by
  rw [isHereditarilyStronglyRigidFamily_def, ← iInter_pPol_deltaRel_two_mul_eq_generated_const]
  ext p; simp [Set.mem_iInterPPol_iff]

/-- $\bigcap_{n \ge 1} \mathrm{pPol}(\Delta_n^{2n})$ equals the strong partial clone generated by
all constant partial operations on `Fin 2`. -/
theorem iInter_pPol_deltaRel_two_mul_pos_eq_generated_const :
    (⋂ n : {n : ℕ // 1 ≤ n},
      (Set.pPol (deltaRel n.1 (2 * n.1)) : Set (PartialOp (Fin 2)))) =
      (StrongPartialClone.generated (StrongPartialClone.allConstOps (Fin 2)) :
        Set (PartialOp (Fin 2))) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_iInter fun n =>
    StrongPartialClone.generated_le (Set.allConstOps_subset_pPol_of_diag
      (diag_mem_deltaRel n.2 (by omega : n.1 < 2 * n.1))))
  rw [← iInter_pPol_deltaRel_two_mul_eq_generated_const]
  exact Set.mem_iInter.mpr fun ⟨n, hn⟩ => Set.mem_iInter.mp hp ⟨n, by omega⟩

/-- The infinite subfamily $\{\Delta_n^{2n} \mid n \ge 1\}$ on `Fin 2` is hereditarily strongly
rigid. -/
theorem isHereditarilyStronglyRigidFamily_deltaTwoMul_pos :
    IsHereditarilyStronglyRigidFamily
      (fun n : {n : ℕ // 1 ≤ n} => 2 * n.1)
      (fun n => deltaRel n.1 (2 * n.1)) := by
  rw [isHereditarilyStronglyRigidFamily_def, ← iInter_pPol_deltaRel_two_mul_pos_eq_generated_const]
  ext p; simp [Set.mem_iInterPPol_iff]

end Papers.arxiv_1505_02691
