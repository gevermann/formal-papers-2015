module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_1505_01201.UnsignedOperators

/-!
# Commutator Lie Submodules, $\overline{\mathfrak{g}}'$, and Subalgebra Generation for $\mathbf{t}'$

Given a commutative ring `k` and a `k`-module `L`, this module establishes the base-ring-independent
Lie-algebraic and PBW-step results of Section 7 of Darij Grinberg, *The signed random-to-top
operator on tensor space* (`arXiv:1505.01201v2`), proved under standard Lean axioms:

1. **Associative commutator Lie structure (Propositions 7.5–7.6)**:
   the canonical associative Lie bracket `⁅U, V⁆ = U * V - V * U`, submodule commutator
   `submoduleComm`, subalgebra `unsignedKernelSubalgebra k L` ($\mathrm{Ker}(\mathbf{t}')$),
   and inclusions `[L, L] ⊆ Ker(t')` and `[L, Ker(t')] ⊆ Ker(t')`.
2. **Iterated commutator submodules (Definitions 7.7–7.8, Propositions 7.9–7.11)**:
   the iterated commutator submodules $L'_i$ (`unsignedLieComponent`) and $\overline{\mathfrak{g}}'$
   (`unsignedDerivedLieSubmodule`), Lie subalgebra structures `unsignedDerivedLieSubalgebra` and
   `unsignedGeneratedLieSubalgebra`, and inclusion
   $(\overline{\mathfrak{g}}')^\star \subseteq \mathrm{Ker}(\mathbf{t}')$.
3. **Polynomial-power subalgebra and derivation-annihilation lemmas (Lemmas 7.12–7.13)**:
   subalgebra closure of $\sum_{j \in \mathbb{N}} S^\star u^j$ when `[u, S] ⊆ S^★`, and vanishing
   of $\partial'_g$ on $N^\star$ whenever $\partial'_g(N) = 0$.

## Main declarations

- `Papers.arxiv_1505_01201.commutatorLinearMap`,
  `Papers.arxiv_1505_01201.commutator_mul_right`,
  `Papers.arxiv_1505_01201.commutator_jacobi`,
  `Papers.arxiv_1505_01201.submoduleComm`,
  `Papers.arxiv_1505_01201.unsignedKernelSubalgebra`: Propositions 7.5 and 7.6.
- `Papers.arxiv_1505_01201.unsignedLieComponent`,
  `Papers.arxiv_1505_01201.unsignedDerivedLieSubmodule`,
  `Papers.arxiv_1505_01201.unsignedDerivedLieSubalgebra`,
  `Papers.arxiv_1505_01201.unsignedGeneratedLieSubalgebra`,
  `Papers.arxiv_1505_01201.adjoin_unsignedDerivedLieSubmodule_le_ker`: Definitions 7.7–7.8 and
  Propositions 7.9, 7.10, and 7.11.
- `Papers.arxiv_1505_01201.unsignedPowerSumSubmodule`,
  `Papers.arxiv_1505_01201.unsignedStepSubalgebra`,
  `Papers.arxiv_1505_01201.unsignedInteriorDeriv_adjoin_eq_zero`,
  `Papers.arxiv_1505_01201.map_adjoin_unsignedInteriorDeriv_eq_bot`: Lemmas 7.12 and 7.13.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`):
  - Proposition 7.5 (lines 1802–1811): `commutator_mul_right` (part (a)),
    `commutator_jacobi` (part (b)).
  - Proposition 7.6 (lines 1815–1829): `pow_zero_range_ι_le_ker_unsignedRandomToTop` (part (a)),
    `mul_ker_unsignedRandomToTop_le` and `unsignedKernelSubalgebra` (part (b)),
    `submoduleComm_range_ι_self_le_ker_unsignedRandomToTop` (part (c)),
    `submoduleComm_range_ι_ker_unsignedRandomToTop_le` (part (d)).
  - Definitions 7.7–7.8 (lines 1840–1863): `unsignedLieComponent`, `unsignedDerivedLieSubmodule`.
  - Proposition 7.9 (lines 1876–1879): `submoduleComm_range_ι_unsignedDerivedLieSubmodule_le`.
  - Proposition 7.10 (lines 1888–1898): `submoduleComm_unsignedDerivedLieSubmodule_self_le`
    (part (a)), `unsignedDerivedLieSubalgebra`, `submoduleComm_unsignedDerived_sup_range_ι_le`,
    `unsignedGeneratedLieSubalgebra` (part (b)).
  - Proposition 7.11 (lines 1910–1913): `adjoin_unsignedDerivedLieSubmodule_le_ker`.
  - Lemma 7.12 (lines 1931–1936): `unsignedPowerSumSubmodule`, `unsignedStepSubalgebra`.
  - Lemma 7.13 (lines 2004–2008): `unsignedInteriorDeriv_adjoin_eq_zero`,
    `map_adjoin_unsignedInteriorDeriv_eq_bot`.
-/

@[expose] public section

namespace Papers.arxiv_1505_01201

section UnsignedLieStructure

attribute [local instance] LieRing.ofAssociativeRing

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

/-- The associative commutator `⁅U, V⁆ = U * V - V * U` on `TensorAlgebra k L` as a `k`-bilinear
map. -/
def commutatorLinearMap :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  LinearMap.mk₂ k (fun U V ↦ ⁅U, V⁆) add_lie smul_lie lie_add lie_smul

@[simp, grind =]
theorem commutatorLinearMap_apply (U V : TensorAlgebra k L) :
    commutatorLinearMap U V = ⁅U, V⁆ :=
  rfl

/-- Right Poisson (Leibniz) identity for the associative commutator on `TensorAlgebra k L`:
`⁅U, V * W⁆ = ⁅U, V⁆ * W + V * ⁅U, W⁆`. -/
theorem commutator_mul_right (U V W : TensorAlgebra k L) :
    ⁅U, V * W⁆ = ⁅U, V⁆ * W + V * ⁅U, W⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Left Jacobi (derivation) identity for the associative commutator on `TensorAlgebra k L`:
`⁅U, ⁅V, W⁆⁆ = ⁅⁅U, V⁆, W⁆ + ⁅V, ⁅U, W⁆⁆`. -/
theorem commutator_jacobi (U V W : TensorAlgebra k L) :
    ⁅U, ⁅V, W⁆⁆ = ⁅⁅U, V⁆, W⁆ + ⁅V, ⁅U, W⁆⁆ :=
  leibniz_lie U V W

/-- The `k`-linear span `[P, Q]` of commutators `⁅U, V⁆` with `U ∈ P` and `V ∈ Q`. -/
def submoduleComm (P Q : Submodule k (TensorAlgebra k L)) :
    Submodule k (TensorAlgebra k L) :=
  Submodule.map₂ commutatorLinearMap P Q

/-- Every commutator `⁅U, V⁆` of `U ∈ P` and `V ∈ Q` belongs to `submoduleComm P Q`. -/
theorem mem_submoduleComm_of_mem {P Q : Submodule k (TensorAlgebra k L)}
    {U V : TensorAlgebra k L} (hU : U ∈ P) (hV : V ∈ Q) :
    ⁅U, V⁆ ∈ submoduleComm P Q :=
  Submodule.apply_mem_map₂ commutatorLinearMap hU hV

/-- Symmetry of the commutator span: `[P, Q] = [Q, P]`. -/
theorem submoduleComm_comm (P Q : Submodule k (TensorAlgebra k L)) :
    submoduleComm P Q = submoduleComm Q P := by
  refine le_antisymm (Submodule.map₂_le.mpr fun u hu v hv ↦ ?_)
    (Submodule.map₂_le.mpr fun u hu v hv ↦ ?_)
  · rw [commutatorLinearMap_apply, ← lie_skew]
    exact neg_mem (mem_submoduleComm_of_mem hv hu)
  · rw [commutatorLinearMap_apply, ← lie_skew]
    exact neg_mem (mem_submoduleComm_of_mem hv hu)

/-- The degree-`0` component `LinearMap.range (TensorAlgebra.ι k) ^ 0` is contained in
`LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem pow_zero_range_ι_le_ker_unsignedRandomToTop :
    LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 0 ≤
      LinearMap.ker (unsignedRandomToTop k L) := by
  rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, LinearMap.mem_ker]
  exact unsignedRandomToTop_one

/-- `LinearMap.ker (unsignedRandomToTop k L)` is closed under multiplication. -/
theorem mul_ker_unsignedRandomToTop_le :
    LinearMap.ker (unsignedRandomToTop k L) * LinearMap.ker (unsignedRandomToTop k L) ≤
      LinearMap.ker (unsignedRandomToTop k L) := by
  rw [Submodule.mul_le]
  intro U hU V hV
  rw [LinearMap.mem_ker] at hU hV ⊢
  rw [unsignedRandomToTop_mul, hU, hV, zero_mul, map_zero, add_zero]

variable (k L) in
/-- `LinearMap.ker (unsignedRandomToTop k L)` bundled as a `k`-subalgebra of `TensorAlgebra k L`. -/
noncomputable def unsignedKernelSubalgebra : Subalgebra k (TensorAlgebra k L) :=
  Submodule.toSubalgebra (LinearMap.ker (unsignedRandomToTop k L)) unsignedRandomToTop_one
    fun _ _ hU hV ↦ mul_ker_unsignedRandomToTop_le (Submodule.mul_mem_mul hU hV)

@[simp]
theorem unsignedKernelSubalgebra_toSubmodule :
    (unsignedKernelSubalgebra k L).toSubmodule = LinearMap.ker (unsignedRandomToTop k L) :=
  rfl

@[simp, grind =]
theorem mem_unsignedKernelSubalgebra_iff {U : TensorAlgebra k L} :
    U ∈ unsignedKernelSubalgebra k L ↔ U ∈ LinearMap.ker (unsignedRandomToTop k L) :=
  Iff.rfl

/-- Commutators of degree-`1` generators lie in `LinearMap.ker (unsignedRandomToTop k L)`:
`[L, L] ⊆ Ker(t')`. -/
theorem submoduleComm_range_ι_self_le_ker_unsignedRandomToTop :
    submoduleComm (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L))
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L)) ≤
      LinearMap.ker (unsignedRandomToTop k L) := by
  refine Submodule.map₂_le.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, commutatorLinearMap_apply, Ring.lie_def, map_sub,
    unsignedRandomToTop_mul, unsignedRandomToTop_mul, unsignedRandomToTop_ι,
    unsignedRandomToTop_ι, secondSlotInsert_ι, secondSlotInsert_ι]
  abel

/-- Commutators between `L` and `LinearMap.ker (unsignedRandomToTop k L)` remain in
`LinearMap.ker (unsignedRandomToTop k L)`: `[L, Ker(t')] ⊆ Ker(t')`. -/
theorem submoduleComm_range_ι_ker_unsignedRandomToTop_le :
    submoduleComm (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L))
      (LinearMap.ker (unsignedRandomToTop k L)) ≤
      LinearMap.ker (unsignedRandomToTop k L) := by
  refine Submodule.map₂_le.mpr ?_
  rintro _ ⟨u, rfl⟩ V hV
  rw [LinearMap.mem_ker] at hV ⊢
  rw [commutatorLinearMap_apply, Ring.lie_def, map_sub, unsignedRandomToTop_mul,
    unsignedRandomToTop_mul, unsignedRandomToTop_ι, hV, map_zero, add_zero, zero_mul, zero_add,
    secondSlotInsert_ι, sub_self]

variable (k L) in
/-- The iterated commutator submodules $L'_i \subseteq \mathrm{T}(L)$, with
`unsignedLieComponent k L 0 = ⊥`, `unsignedLieComponent k L 1 = range (ι k)`, and
`unsignedLieComponent k L (i + 1) = [L, unsignedLieComponent k L i]` for `i ≥ 1`. -/
def unsignedLieComponent :
    ℕ → Submodule k (TensorAlgebra k L)
  | 0 => ⊥
  | 1 => LinearMap.range (TensorAlgebra.ι k)
  | n + 2 => submoduleComm (LinearMap.range (TensorAlgebra.ι k))
      (unsignedLieComponent (n + 1))

@[simp]
theorem unsignedLieComponent_zero :
    unsignedLieComponent k L 0 = ⊥ :=
  rfl

@[simp]
theorem unsignedLieComponent_one :
    unsignedLieComponent k L 1 = LinearMap.range (TensorAlgebra.ι k) :=
  rfl

/-- Step recurrence `L'_{i + 1} = [L, L'_i]` for `1 ≤ i`. -/
theorem unsignedLieComponent_succ_of_pos {i : ℕ} (hi : 1 ≤ i) :
    unsignedLieComponent k L (i + 1) =
      submoduleComm (LinearMap.range (TensorAlgebra.ι k)) (unsignedLieComponent k L i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- Every `unsignedLieComponent k L i` is contained in `LinearMap.range (TensorAlgebra.ι k) ^ i`. -/
theorem unsignedLieComponent_le_pow_range_ι :
    ∀ i : ℕ,
      unsignedLieComponent k L i ≤
        LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ i
  | 0 => bot_le
  | 1 => by rw [unsignedLieComponent_one, pow_one]
  | n + 2 => by
    rw [unsignedLieComponent_succ_of_pos (Nat.succ_pos n)]
    refine Submodule.map₂_le.mpr fun u hu v hv ↦ ?_
    have hv' := unsignedLieComponent_le_pow_range_ι (n + 1) hv
    rw [commutatorLinearMap_apply, Ring.lie_def]
    refine sub_mem ?_ ?_
    · rw [pow_succ']
      exact Submodule.mul_mem_mul hu hv'
    · rw [pow_succ]
      exact Submodule.mul_mem_mul hv' hu

/-- Graded Lie bracket inclusion `[L'_i, L'_j] ⊆ L'_{i + j}` for `1 ≤ i` and `1 ≤ j`. -/
theorem submoduleComm_unsignedLieComponent_le :
    ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j →
      submoduleComm (unsignedLieComponent k L i) (unsignedLieComponent k L j) ≤
        unsignedLieComponent k L (i + j) := by
  intro i j hi hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction m generalizing i with
  | zero =>
    rw [Nat.zero_add, unsignedLieComponent_one, submoduleComm_comm,
      ← unsignedLieComponent_succ_of_pos hi]
  | succ n ihn =>
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, unsignedLieComponent_succ_of_pos h1]
    refine Submodule.map₂_le.mpr fun x hx ↦ ?_
    change submoduleComm _ _ ≤
      (unsignedLieComponent k L (i + (n + 1 + 1))).comap (commutatorLinearMap x)
    refine Submodule.map₂_le.mpr fun u hu w hw ↦ ?_
    rw [Submodule.mem_comap, commutatorLinearMap_apply, commutatorLinearMap_apply,
      commutator_jacobi]
    refine add_mem ?_ ?_
    · have hxu : ⁅x, u⁆ ∈ unsignedLieComponent k L (i + 1) := by
        rw [unsignedLieComponent_succ_of_pos hi, submoduleComm_comm]
        exact mem_submoduleComm_of_mem hx hu
      have hsub := ihn (Nat.le_add_left 1 i) h1 (mem_submoduleComm_of_mem hxu hw)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsub
    · have hxw : ⁅x, w⁆ ∈ unsignedLieComponent k L (i + (n + 1)) :=
        ihn hi h1 (mem_submoduleComm_of_mem hx hw)
      have hpos : 1 ≤ i + (n + 1) := by omega
      have hsub : ⁅u, ⁅x, w⁆⁆ ∈ unsignedLieComponent k L (i + (n + 1) + 1) := by
        rw [unsignedLieComponent_succ_of_pos hpos]
        exact mem_submoduleComm_of_mem hu hxw
      simpa [Nat.add_assoc] using hsub

variable (k L) in
/-- The derived commutator submodule
$\overline{\mathfrak{g}}' = L'_2 + L'_3 + \cdots = \bigsqcup_{i \ge 2} L'_i$. -/
def unsignedDerivedLieSubmodule :
    Submodule k (TensorAlgebra k L) :=
  ⨆ i : ℕ, unsignedLieComponent k L (i + 2)

/-- Every iterated commutator component `L'_i` (`2 ≤ i`) lies in `unsignedDerivedLieSubmodule`. -/
theorem unsignedLieComponent_le_unsignedDerivedLieSubmodule {i : ℕ} (hi : 2 ≤ i) :
    unsignedLieComponent k L i ≤ unsignedDerivedLieSubmodule k L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact le_iSup (fun j : ℕ ↦ unsignedLieComponent k L (j + 2)) m

/-- Commutator invariance `[L, \overline{\mathfrak{g}}'] ⊆ \overline{\mathfrak{g}}'`. -/
theorem submoduleComm_range_ι_unsignedDerivedLieSubmodule_le :
    submoduleComm (LinearMap.range (TensorAlgebra.ι k)) (unsignedDerivedLieSubmodule k L) ≤
      unsignedDerivedLieSubmodule k L := by
  rw [unsignedDerivedLieSubmodule, submoduleComm, Submodule.map₂_iSup_right]
  refine iSup_le fun i ↦ ?_
  change submoduleComm _ _ ≤ _
  rw [← unsignedLieComponent_succ_of_pos (by omega : 1 ≤ i + 2)]
  exact unsignedLieComponent_le_unsignedDerivedLieSubmodule (by omega)

/-- Commutator closure `[\overline{\mathfrak{g}}', \overline{\mathfrak{g}}'] ⊆
\overline{\mathfrak{g}}'`. -/
theorem submoduleComm_unsignedDerivedLieSubmodule_self_le :
    submoduleComm (unsignedDerivedLieSubmodule k L) (unsignedDerivedLieSubmodule k L) ≤
      unsignedDerivedLieSubmodule k L := by
  rw [unsignedDerivedLieSubmodule, submoduleComm, Submodule.map₂_iSup_left]
  refine iSup_le fun i ↦ ?_
  rw [Submodule.map₂_iSup_right]
  refine iSup_le fun j ↦ ?_
  exact (submoduleComm_unsignedLieComponent_le (by omega) (by omega)).trans
    (unsignedLieComponent_le_unsignedDerivedLieSubmodule (by omega))

variable (k L) in
/-- $\overline{\mathfrak{g}}'$ bundled as a `LieSubalgebra` of `TensorAlgebra k L`. -/
def unsignedDerivedLieSubalgebra :
    LieSubalgebra k (TensorAlgebra k L) where
  toSubmodule := unsignedDerivedLieSubmodule k L
  lie_mem' hx hy :=
    submoduleComm_unsignedDerivedLieSubmodule_self_le (mem_submoduleComm_of_mem hx hy)

@[simp]
theorem unsignedDerivedLieSubalgebra_toSubmodule :
    (unsignedDerivedLieSubalgebra k L).toSubmodule = unsignedDerivedLieSubmodule k L :=
  rfl

/-- Commutators of elements in $\overline{\mathfrak{g}}' + L$ land inside
$\overline{\mathfrak{g}}'$. -/
theorem submoduleComm_unsignedDerived_sup_range_ι_le :
    submoduleComm
      (unsignedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k))
      (unsignedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k)) ≤
      unsignedDerivedLieSubmodule k L := by
  refine Submodule.map₂_le.mpr fun x hx y hy ↦ ?_
  rw [commutatorLinearMap_apply]
  rcases Submodule.mem_sup.mp hx with ⟨g₁, hg₁, l₁, hl₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨g₂, hg₂, l₂, hl₂, rfl⟩
  rw [add_lie, lie_add, lie_add]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
  · exact submoduleComm_unsignedDerivedLieSubmodule_self_le (mem_submoduleComm_of_mem hg₁ hg₂)
  · rw [← lie_skew]
    exact neg_mem (submoduleComm_range_ι_unsignedDerivedLieSubmodule_le
      (mem_submoduleComm_of_mem hl₂ hg₁))
  · exact submoduleComm_range_ι_unsignedDerivedLieSubmodule_le
      (mem_submoduleComm_of_mem hl₁ hg₂)
  · have hll : ⁅l₁, l₂⁆ ∈ unsignedLieComponent k L 2 :=
      mem_submoduleComm_of_mem hl₁ hl₂
    exact unsignedLieComponent_le_unsignedDerivedLieSubmodule (le_refl 2) hll

variable (k L) in
/-- $\overline{\mathfrak{g}}' + L$ bundled as a `LieSubalgebra` of `TensorAlgebra k L`. -/
def unsignedGeneratedLieSubalgebra :
    LieSubalgebra k (TensorAlgebra k L) where
  toSubmodule := unsignedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k)
  lie_mem' hx hy := Submodule.mem_sup_left <|
    submoduleComm_unsignedDerived_sup_range_ι_le (mem_submoduleComm_of_mem hx hy)

@[simp]
theorem unsignedGeneratedLieSubalgebra_toSubmodule :
    (unsignedGeneratedLieSubalgebra k L).toSubmodule =
      unsignedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k) :=
  rfl

/-- Every iterated commutator component $L'_{i + 2}$ is contained in
`LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem unsignedLieComponent_le_ker_unsignedRandomToTop :
    ∀ i : ℕ,
      unsignedLieComponent k L (i + 2) ≤ LinearMap.ker (unsignedRandomToTop k L)
  | 0 => submoduleComm_range_ι_self_le_ker_unsignedRandomToTop
  | n + 1 =>
    (Submodule.map₂_le_map₂_right (unsignedLieComponent_le_ker_unsignedRandomToTop n)).trans
      submoduleComm_range_ι_ker_unsignedRandomToTop_le

/-- $\overline{\mathfrak{g}}'$ is contained in `LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem unsignedDerivedLieSubmodule_le_ker_unsignedRandomToTop :
    unsignedDerivedLieSubmodule k L ≤ LinearMap.ker (unsignedRandomToTop k L) :=
  iSup_le unsignedLieComponent_le_ker_unsignedRandomToTop

/-- The subalgebra $(\overline{\mathfrak{g}}')^\star$ generated by $\overline{\mathfrak{g}}'$ is
contained in $\mathrm{Ker}(\mathbf{t}')$. -/
theorem adjoin_unsignedDerivedLieSubmodule_le_ker :
    (Algebra.adjoin k (unsignedDerivedLieSubmodule k L : Set (TensorAlgebra k L))).toSubmodule ≤
      LinearMap.ker (unsignedRandomToTop k L) := by
  change Algebra.adjoin k (unsignedDerivedLieSubmodule k L : Set (TensorAlgebra k L)) ≤
    unsignedKernelSubalgebra k L
  exact Algebra.adjoin_le unsignedDerivedLieSubmodule_le_ker_unsignedRandomToTop

/-- The `k`-submodule $\sum_{j \in \mathbb{N}} S^\star u^j$ of `TensorAlgebra k L` associated to
`u : L` and a submodule `S : Submodule k (TensorAlgebra k L)`. -/
def unsignedPowerSumSubmodule (u : L) (S : Submodule k (TensorAlgebra k L)) :
    Submodule k (TensorAlgebra k L) :=
  ⨆ j : ℕ,
    (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
      (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ j))

private theorem mulLeft_adjoin_le_of_comm_mem (u : L) (S : Submodule k (TensorAlgebra k L))
    (hcomm : ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    ∀ x ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)),
      TensorAlgebra.ι k u * x ∈
        (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule ⊔
          (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
            (LinearMap.mulRight k (TensorAlgebra.ι k u)) := by
  let A := Algebra.adjoin k (S : Set (TensorAlgebra k L))
  have hpow : ∀ i : ℕ,
      (S ^ i).map (LinearMap.mulLeft k (TensorAlgebra.ι k u)) ≤
        A.toSubmodule ⊔ (S ^ i).map (LinearMap.mulRight k (TensorAlgebra.ι k u)) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span, Submodule.map_span, Submodule.map_span,
        Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rcases Set.mem_singleton_iff.mp hy with rfl
      refine Submodule.mem_sup_right ?_
      refine Submodule.subset_span ⟨1, Set.mem_singleton 1, ?_⟩
      simp
    | succ m ihm =>
      rw [pow_succ, Submodule.map_le_iff_le_comap, Submodule.mul_le]
      intro y hy s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
      have huy : TensorAlgebra.ι k u * y ∈
          A.toSubmodule ⊔ (S ^ m).map (LinearMap.mulRight k (TensorAlgebra.ι k u)) :=
        ihm ⟨y, hy, rfl⟩
      rcases Submodule.mem_sup.mp huy with ⟨a, ha, b, ⟨z, hz, rfl⟩, hab⟩
      rw [← hab, add_mul]
      refine add_mem (Submodule.mem_sup_left (A.mul_mem ha (Algebra.subset_adjoin hs))) ?_
      change z * TensorAlgebra.ι k u * s ∈ _
      have hus : TensorAlgebra.ι k u * s = ⁅TensorAlgebra.ι k u, s⁆ + s * TensorAlgebra.ι k u := by
        rw [Ring.lie_def, sub_add_cancel]
      rw [mul_assoc, hus, mul_add]
      have hzA : z ∈ A.toSubmodule := by
        rw [adjoin_toSubmodule_eq_iSup_pow]
        exact Submodule.mem_iSup_of_mem m hz
      refine add_mem (Submodule.mem_sup_left (A.mul_mem hzA (hcomm s hs))) ?_
      refine Submodule.mem_sup_right ⟨z * s, ?_, by simp [mul_assoc]⟩
      exact Submodule.mul_mem_mul hz hs
  intro x hx
  have hx' : x ∈ A.toSubmodule := hx
  rw [adjoin_toSubmodule_eq_iSup_pow] at hx'
  refine Submodule.iSup_induction (fun i : ℕ ↦ S ^ i)
    (motive := fun x ↦ TensorAlgebra.ι k u * x ∈ _) hx'
    (fun i x hxi ↦ ?_) (by simp) (fun a b ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
  have hmem := hpow i ⟨x, hxi, rfl⟩
  have hle :
      A.toSubmodule ⊔ (S ^ i).map (LinearMap.mulRight k (TensorAlgebra.ι k u)) ≤
        A.toSubmodule ⊔ A.toSubmodule.map (LinearMap.mulRight k (TensorAlgebra.ι k u)) := by
    refine sup_le le_sup_left (le_sup_of_le_right (Submodule.map_mono ?_))
    rw [adjoin_toSubmodule_eq_iSup_pow]
    exact le_iSup (fun j : ℕ ↦ S ^ j) i
  exact hle hmem

private theorem mem_unsignedPowerSumSubmodule_of_mem (u : L) (S : Submodule k (TensorAlgebra k L))
    (j : ℕ) {a : TensorAlgebra k L}
    (ha : a ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    a * (TensorAlgebra.ι k u) ^ j ∈ unsignedPowerSumSubmodule u S := by
  let F : ℕ → Submodule k (TensorAlgebra k L) := fun m ↦
    (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
      (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ m))
  have hmem : a * (TensorAlgebra.ι k u) ^ j ∈ F j := ⟨a, ha, rfl⟩
  exact Submodule.mem_iSup_of_mem j hmem

private theorem pow_mul_adjoin_le_unsignedPowerSum (u : L) (S : Submodule k (TensorAlgebra k L))
    (hcomm : ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    ∀ (j : ℕ) {x : TensorAlgebra k L},
      x ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)) →
      (TensorAlgebra.ι k u) ^ j * x ∈ unsignedPowerSumSubmodule u S
  | 0, x, hx => by
    rw [pow_zero, one_mul]
    have h := mem_unsignedPowerSumSubmodule_of_mem u S 0 hx
    rw [pow_zero, mul_one] at h
    exact h
  | j + 1, x, hx => by
    let F : ℕ → Submodule k (TensorAlgebra k L) := fun m ↦
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
        (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ m))
    rw [pow_succ', mul_assoc]
    have ih : (TensorAlgebra.ι k u) ^ j * x ∈ ⨆ m, F m :=
      pow_mul_adjoin_le_unsignedPowerSum u S hcomm j hx
    refine Submodule.iSup_induction F
      (motive := fun y ↦ TensorAlgebra.ι k u * y ∈ unsignedPowerSumSubmodule u S) ih
      (fun m y hy ↦ ?_) (by simp) (fun a b ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
    rcases hy with ⟨z, hz, rfl⟩
    change TensorAlgebra.ι k u * (z * (TensorAlgebra.ι k u) ^ m) ∈ _
    rw [← mul_assoc]
    rcases Submodule.mem_sup.mp (mulLeft_adjoin_le_of_comm_mem u S hcomm z hz) with
      ⟨a, ha, b, ⟨w, hw, rfl⟩, hab⟩
    rw [← hab, add_mul]
    refine add_mem (mem_unsignedPowerSumSubmodule_of_mem u S m ha) ?_
    change w * TensorAlgebra.ι k u * (TensorAlgebra.ι k u) ^ m ∈ _
    rw [mul_assoc, ← pow_succ']
    exact mem_unsignedPowerSumSubmodule_of_mem u S (m + 1) hw

/-- The multiplicative identity `1` belongs to `unsignedPowerSumSubmodule u S`. -/
theorem one_mem_unsignedPowerSumSubmodule (u : L) (S : Submodule k (TensorAlgebra k L)) :
    (1 : TensorAlgebra k L) ∈ unsignedPowerSumSubmodule u S := by
  have h1 : (1 : TensorAlgebra k L) ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)) := one_mem _
  have h := mem_unsignedPowerSumSubmodule_of_mem u S 0 h1
  rw [pow_zero, mul_one] at h
  exact h

/-- If `[u, S] ⊆ S^★`, then `unsignedPowerSumSubmodule u S` is closed under multiplication. -/
theorem mul_mem_unsignedPowerSumSubmodule (u : L) (S : Submodule k (TensorAlgebra k L))
    (hcomm : ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)))
    {x y : TensorAlgebra k L} (hx : x ∈ unsignedPowerSumSubmodule u S)
    (hy : y ∈ unsignedPowerSumSubmodule u S) :
    x * y ∈ unsignedPowerSumSubmodule u S := by
  let F : ℕ → Submodule k (TensorAlgebra k L) := fun m ↦
    (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
      (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ m))
  have hx' : x ∈ ⨆ m, F m := hx
  have hy' : y ∈ ⨆ m, F m := hy
  refine Submodule.iSup_induction F
    (motive := fun x ↦ x * y ∈ unsignedPowerSumSubmodule u S) hx'
    (fun j x hxj ↦ ?_) (by simp) (fun a b ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
  rcases hxj with ⟨a, ha, rfl⟩
  refine Submodule.iSup_induction F
    (motive := fun y ↦ a * (TensorAlgebra.ι k u) ^ j * y ∈ unsignedPowerSumSubmodule u S) hy'
    (fun i y hyi ↦ ?_) (by simp) (fun c d hc hd ↦ by rw [mul_add]; exact add_mem hc hd)
  rcases hyi with ⟨b, hb, rfl⟩
  change (a * (TensorAlgebra.ι k u) ^ j) * (b * (TensorAlgebra.ι k u) ^ i) ∈ _
  have hmid : (TensorAlgebra.ι k u) ^ j * b ∈ ⨆ m, F m :=
    pow_mul_adjoin_le_unsignedPowerSum u S hcomm j hb
  have hassoc :
      (a * (TensorAlgebra.ι k u) ^ j) * (b * (TensorAlgebra.ι k u) ^ i) =
        a * ((TensorAlgebra.ι k u) ^ j * b) * (TensorAlgebra.ι k u) ^ i := by
    simp [mul_assoc]
  rw [hassoc]
  refine Submodule.iSup_induction F
    (motive := fun z ↦ a * z * (TensorAlgebra.ι k u) ^ i ∈ unsignedPowerSumSubmodule u S)
    hmid (fun m z hzm ↦ ?_) (by simp)
    (fun c d hc hd ↦ by rw [mul_add, add_mul]; exact add_mem hc hd)
  rcases hzm with ⟨c, hc, rfl⟩
  change a * (c * (TensorAlgebra.ι k u) ^ m) * (TensorAlgebra.ι k u) ^ i ∈ _
  have hmul :
      a * (c * (TensorAlgebra.ι k u) ^ m) * (TensorAlgebra.ι k u) ^ i =
        (a * c) * (TensorAlgebra.ι k u) ^ (m + i) := by
    rw [← mul_assoc a c, mul_assoc (a * c), pow_add]
  rw [hmul]
  exact mem_unsignedPowerSumSubmodule_of_mem u S (m + i) (mul_mem ha hc)

/-- If `[u, S] ⊆ S^★`, then $\sum_{j \in \mathbb{N}} S^\star u^j$ is a `k`-subalgebra of
`TensorAlgebra k L`. -/
noncomputable def unsignedStepSubalgebra (u : L) (S : Submodule k (TensorAlgebra k L))
    (hcomm : ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    Subalgebra k (TensorAlgebra k L) :=
  Submodule.toSubalgebra (unsignedPowerSumSubmodule u S)
    (one_mem_unsignedPowerSumSubmodule u S)
    fun _ _ hx hy ↦ mul_mem_unsignedPowerSumSubmodule u S hcomm hx hy

@[simp]
theorem unsignedStepSubalgebra_toSubmodule (u : L) (S : Submodule k (TensorAlgebra k L))
    (hcomm : ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    (unsignedStepSubalgebra u S hcomm).toSubmodule = unsignedPowerSumSubmodule u S :=
  rfl

/-- Submodule-level statement that `unsignedPowerSumSubmodule u S` is closed under multiplication
and contains `1` whenever `submoduleComm (span {ι u}) S ≤ S^★`. -/
theorem mul_unsignedPowerSumSubmodule_le (u : L) (S : Submodule k (TensorAlgebra k L))
    (hcomm : submoduleComm (Submodule.span k {TensorAlgebra.ι k u}) S ≤
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule) :
    unsignedPowerSumSubmodule u S * unsignedPowerSumSubmodule u S ≤
      unsignedPowerSumSubmodule u S := by
  have hcomm' :
      ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)) :=
    fun s hs ↦ hcomm (mem_submoduleComm_of_mem (Submodule.subset_span (Set.mem_singleton _)) hs)
  rw [Submodule.mul_le]
  intro x hx y hy
  exact mul_mem_unsignedPowerSumSubmodule u S hcomm' hx hy

/-- If `unsignedInteriorDeriv g` vanishes on a `k`-submodule `N` of `TensorAlgebra k L`, then it
vanishes on the generated `k`-subalgebra `Algebra.adjoin k (N : Set _)`. -/
theorem unsignedInteriorDeriv_adjoin_eq_zero {N : Submodule k (TensorAlgebra k L)}
    {g : Module.Dual k L} (hN : ∀ x ∈ N, unsignedInteriorDeriv g x = 0)
    {x : TensorAlgebra k L}
    (hx : x ∈ Algebra.adjoin k (N : Set (TensorAlgebra k L))) :
    unsignedInteriorDeriv g x = 0 := by
  let K : Subalgebra k (TensorAlgebra k L) :=
    Submodule.toSubalgebra (LinearMap.ker (unsignedInteriorDeriv g))
      (unsignedInteriorDeriv_one g)
      fun a b ha hb ↦ by
        rw [LinearMap.mem_ker] at ha hb ⊢
        rw [unsignedInteriorDeriv_mul, ha, hb, zero_mul, mul_zero, add_zero]
  have hle : Algebra.adjoin k (N : Set (TensorAlgebra k L)) ≤ K :=
    Algebra.adjoin_le fun y hy ↦ hN y hy
  exact LinearMap.mem_ker.mp (hle hx)

/-- Submodule-image formulation of derivation vanishing on $N^\star$: if
`N.map (unsignedInteriorDeriv g) = ⊥`, then `(Algebra.adjoin k (N : Set _)).toSubmodule` maps to
`⊥` under `unsignedInteriorDeriv g`. -/
theorem map_adjoin_unsignedInteriorDeriv_eq_bot {N : Submodule k (TensorAlgebra k L)}
    {g : Module.Dual k L} (hN : N.map (unsignedInteriorDeriv g) = ⊥) :
    (Algebra.adjoin k (N : Set (TensorAlgebra k L))).toSubmodule.map
      (unsignedInteriorDeriv g) = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  refine unsignedInteriorDeriv_adjoin_eq_zero (fun y hy ↦ ?_) hx
  have hy0 : unsignedInteriorDeriv g y ∈ (⊥ : Submodule k (TensorAlgebra k L)) :=
    hN ▸ Submodule.mem_map_of_mem hy
  exact (Submodule.mem_bot (R := k)).mp hy0

end UnsignedLieStructure

end Papers.arxiv_1505_01201
