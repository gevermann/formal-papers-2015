module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Papers.arxiv_1505_01201.SignedOperators

/-!
# Supercommutator Lie Superalgebras, $\overline{\mathfrak{g}}$, $P$, and $\mathfrak{h}$

Given a commutative ring `k` and a `k`-module `L`, this module formalizes Sections 4 and 5 of
Darij Grinberg, *The signed random-to-top operator on tensor space* (`arXiv:1505.01201v2`, lines
617–1262), proved under standard Lean axioms:

1. **Supercommutator and graded Lie identities (Definition 4.1, Proposition 4.2)**:
   `scomm` ($[U, V]_{\mathrm{s}}$), homogeneous formula `scomm_of_mem`, `scomm_unique`,
   `scomm_skew_of_mem`, `scomm_mul_right_of_mem`, and `scomm_jacobi_of_mem`.
2. **Invariance of $\mathrm{Ker}(\mathbf{t})$ (Proposition 4.4)**: `submoduleScomm`,
   `signedKernelSubalgebra`, $[L, L]_{\mathrm{s}} \subseteq \mathrm{Ker}(\mathbf{t})$,
   $[L, \mathrm{Ker}(\mathbf{t})]_{\mathrm{s}} \subseteq \mathrm{Ker}(\mathbf{t})$, and
   $x^2 \in \mathrm{Ker}(\mathbf{t})$.
3. **Section 5 submodules and Lie superalgebras (Propositions 5.4, 5.6, and 5.7)**:
   $L_i$ (`signedLieComponent`), $\overline{\mathfrak{g}}$ (`signedDerivedLieSubmodule`), $P$
   (`signedSquareSubmodule`), $\mathfrak{h} = \overline{\mathfrak{g}} + P$
   (`signedTotalLieSubmodule`), collapse when `IsUnit (2 : k)`,
   $[U, x^2]_{\mathrm{s}} = [[U, x]_{\mathrm{s}}, x]_{\mathrm{s}}$,
   $[L_i, L_j]_{\mathrm{s}} \subseteq L_{i + j}$, and `LieSuperalgebra` structures on
   $\overline{\mathfrak{g}}$, $\mathfrak{h}$, $\overline{\mathfrak{g}} + L$, $\mathfrak{h} + L$.

## Main declarations

- `Papers.arxiv_1505_01201.scomm`, `Papers.arxiv_1505_01201.scomm_of_mem`,
  `Papers.arxiv_1505_01201.scomm_unique`, `Papers.arxiv_1505_01201.scomm_skew_of_mem`,
  `Papers.arxiv_1505_01201.scomm_mul_right_of_mem`,
  `Papers.arxiv_1505_01201.scomm_jacobi_of_mem`: Definition 4.1 and Proposition 4.2.
- `Papers.arxiv_1505_01201.submoduleScomm`, `Papers.arxiv_1505_01201.signedKernelSubalgebra`,
  `Papers.arxiv_1505_01201.submoduleScomm_range_ι_self_le_ker_signedRandomToTop`,
  `Papers.arxiv_1505_01201.submoduleScomm_range_ι_ker_signedRandomToTop_le`,
  `Papers.arxiv_1505_01201.ι_mul_self_mem_ker_signedRandomToTop`: Definition 4.3 and
  Proposition 4.4.
- `Papers.arxiv_1505_01201.signedLieComponent`,
  `Papers.arxiv_1505_01201.signedLieComponent_le_pow_range_ι`,
  `Papers.arxiv_1505_01201.signedDerivedLieSubmodule`,
  `Papers.arxiv_1505_01201.signedSquareSubmodule`,
  `Papers.arxiv_1505_01201.signedSquareSubmodule_le_signedLieComponent_two`,
  `Papers.arxiv_1505_01201.signedTotalLieSubmodule`,
  `Papers.arxiv_1505_01201.signedTotalLieSubmodule_eq_of_isUnit_two`: Definitions 5.1–5.3,
  Proposition 5.4, and Definition 5.5.
- `Papers.arxiv_1505_01201.submoduleScomm_range_ι_signedDerivedLieSubmodule_le`,
  `Papers.arxiv_1505_01201.scomm_ι_mul_self`,
  `Papers.arxiv_1505_01201.submoduleScomm_range_ι_signedTotalLieSubmodule_le`,
  `Papers.arxiv_1505_01201.submoduleScomm_signedLieComponent_le`,
  `Papers.arxiv_1505_01201.submoduleScomm_signedTotalLieSubmodule_self_le`,
  `Papers.arxiv_1505_01201.signedDerivedLieSuperalgebra`,
  `Papers.arxiv_1505_01201.signedTotalLieSuperalgebra`,
  `Papers.arxiv_1505_01201.signedDerivedPlusGenLieSuperalgebra`,
  `Papers.arxiv_1505_01201.signedTotalPlusGenLieSuperalgebra`: Propositions 5.6 and 5.7.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`):
  - Definition 4.1 (lines 625–656): `scomm`, `scomm_of_mem`, `scomm_unique`,
    `scomm_skew_of_mem`, `scomm_ι_ι`.
  - Proposition 4.2 (lines 661–673): `scomm_mul_right_of_mem` (part (a)),
    `scomm_jacobi_of_mem` (part (b)).
  - Definition 4.3 & Proposition 4.4 (lines 680–704): `submoduleScomm`,
    `pow_zero_range_ι_le_ker_signedRandomToTop` (part (a)), `mul_ker_signedRandomToTop_le` and
    `signedKernelSubalgebra` (part (b)), `submoduleScomm_range_ι_self_le_ker_signedRandomToTop`
    (part (c)), `submoduleScomm_range_ι_ker_signedRandomToTop_le` (part (d)),
    `ι_mul_self_mem_ker_signedRandomToTop` (part (e)).
  - Definitions 5.1–5.3, Proposition 5.4, and Definition 5.5 (lines 937–995):
    `signedLieComponent`, `signedLieComponent_le_pow_range_ι`, `signedDerivedLieSubmodule`,
    `signedSquareSubmodule` (Definition 5.3), `signedSquareSubmodule_le_signedLieComponent_two`,
    `signedSquareSubmodule_le_signedDerivedLieSubmodule`, `signedTotalLieSubmodule`,
    `signedTotalLieSubmodule_eq_of_isUnit_two`.
  - Proposition 5.6 (lines 999–1050):
    `submoduleScomm_range_ι_signedDerivedLieSubmodule_le` (part (a)), `scomm_ι_mul_self`
    (Eq. (5)), `submoduleScomm_range_ι_signedSquareSubmodule_le` and
    `submoduleScomm_range_ι_signedTotalLieSubmodule_le` (part (b)).
  - Proposition 5.7 (lines 1056–1262): `submoduleScomm_signedLieComponent_le`
    (Eq. (7)), `submoduleScomm_signedTotalLieSubmodule_self_le` (part (a)),
    `submoduleScomm_signedDerivedLieSubmodule_self_le`,
    `submoduleScomm_signedTotal_sup_range_ι_le`, `submoduleScomm_signedDerived_sup_range_ι_le`,
    `signedDerivedLieSuperalgebra`, `signedTotalLieSuperalgebra`,
    `signedDerivedPlusGenLieSuperalgebra`, `signedTotalPlusGenLieSuperalgebra` (part (b)).
-/

@[expose] public section

namespace Papers.arxiv_1505_01201

open scoped DirectSum

section SignedLieStructure

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

/-! ### 1. Supercommutator and graded Lie identities (Definition 4.1, Proposition 4.2) -/

private theorem ι_mem_pow_one_range_ι (x : L) :
    TensorAlgebra.ι k x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 1 := by
  rw [pow_one]; exact LinearMap.mem_range_self _ x

private theorem isHomogeneous_of_le_pow_range_ι {n : ℕ} {S : Submodule k (TensorAlgebra k L)}
    (hS : S ≤ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n) :
    S.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) := (LinearMap.range (TensorAlgebra.ι k) ^ ·)
  intro i x hx
  by_cases hi : i = n
  · subst hi; rw [DirectSum.decompose_of_mem_same 𝒜 (hS hx)]; exact hx
  · rw [DirectSum.decompose_of_mem_ne 𝒜 (hS hx) (Ne.symm hi)]; exact zero_mem S

private theorem isHomogeneous_sup_pow_range_ι {P Q : Submodule k (TensorAlgebra k L)}
    (hP : P.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (hQ : Q.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·)) :
    (P ⊔ Q).IsHomogeneous (LinearMap.range (TensorAlgebra.ι k) ^ ·) := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) := (LinearMap.range (TensorAlgebra.ι k) ^ ·)
  intro i x hx
  rcases Submodule.mem_sup.mp hx with ⟨p, hp, q, hq, rfl⟩
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  exact Submodule.add_mem_sup (hP i hp) (hQ i hq)

private theorem isHomogeneous_iSup_pow_range_ι {ι : Sort*}
    (F : ι → Submodule k (TensorAlgebra k L))
    (hF : ∀ j, (F j).IsHomogeneous (LinearMap.range (TensorAlgebra.ι k) ^ ·)) :
    (⨆ j, F j).IsHomogeneous (LinearMap.range (TensorAlgebra.ι k) ^ ·) := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) := (LinearMap.range (TensorAlgebra.ι k) ^ ·)
  intro i x hx
  refine Submodule.iSup_induction F
    (motive := fun y ↦ (DirectSum.decompose 𝒜 y i : TensorAlgebra k L) ∈ ⨆ j, F j) hx
    (fun j y hy ↦ Submodule.mem_iSup_of_mem j (hF j i hy)) (by simp) fun y z hy hz ↦ by
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]; exact add_mem hy hz

/-- The `k`-bilinear supercommutator $[U, V]_{\mathrm{s}}$ on `TensorAlgebra k L`, defined via
`tensorParityGrading`. -/
noncomputable def scomm : TensorAlgebra k L →ₗ[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  (LieSuperalgebra.ofGradedAlgebra (tensorParityGrading k L)).bracket

/-- On parity-homogeneous elements, `scomm U V = Superalgebra.supercommutator p q U V`. -/
theorem scomm_of_mem_tensorParityGrading {p q : ZMod 2} {U V : TensorAlgebra k L}
    (hU : U ∈ tensorParityGrading k L p) (hV : V ∈ tensorParityGrading k L q) :
    scomm U V = Superalgebra.supercommutator p q U V :=
  LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (tensorParityGrading k L) hU hV

/-- Homogeneous formula `scomm U V = U * V - (-1 : k) ^ (n * m) • (V * U)`. -/
theorem scomm_of_mem {n m : ℕ} {U V : TensorAlgebra k L}
    (hU : U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (hV : V ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    scomm U V = U * V - (-1 : k) ^ (n * m) • (V * U) := by
  rw [scomm_of_mem_tensorParityGrading (mem_tensorParityGrading_of_mem_pow_range_ι hU)
      (mem_tensorParityGrading_of_mem_pow_range_ι hV),
    Superalgebra.supercommutator_def, koszulSign_natCast_smul (k := k)]

/-- `scomm` adds `ℕ`-degrees on homogeneous components of `TensorAlgebra k L`. -/
theorem scomm_mem_pow_range_ι {n m : ℕ} {U V : TensorAlgebra k L}
    (hU : U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (hV : V ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    scomm U V ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ (n + m) := by
  rw [scomm_of_mem hU hV]
  exact sub_mem (by rw [pow_add]; exact Submodule.mul_mem_mul hU hV)
    (Submodule.smul_mem _ _ (by rw [Nat.add_comm, pow_add]; exact Submodule.mul_mem_mul hV hU))

/-- Uniqueness of the `k`-bilinear supercommutator. -/
theorem scomm_unique {B : TensorAlgebra k L →ₗ[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L}
    (hB : ∀ (n m : ℕ) {U V : TensorAlgebra k L},
      U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n →
      V ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m →
      B U V = U * V - (-1 : k) ^ (n * m) • (V * U)) :
    B = scomm :=
  linearMap_ext_tprod fun n u ↦ linearMap_ext_tprod fun m v ↦
    (hB n m (tprod_mem_pow_range_ι n u) (tprod_mem_pow_range_ι m v)).trans
      (scomm_of_mem (tprod_mem_pow_range_ι n u) (tprod_mem_pow_range_ι m v)).symm

/-- Graded skew-symmetry of `scomm`: `scomm U V = -((-1 : k) ^ (n * m) • scomm V U)`. -/
theorem scomm_skew_of_mem {n m : ℕ} {U V : TensorAlgebra k L}
    (hU : U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (hV : V ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    scomm U V = -((-1 : k) ^ (n * m) • scomm V U) := by
  have hU' := mem_tensorParityGrading_of_mem_pow_range_ι hU
  have hV' := mem_tensorParityGrading_of_mem_pow_range_ι hV
  rw [scomm_of_mem_tensorParityGrading hU' hV', scomm_of_mem_tensorParityGrading hV' hU',
    Superalgebra.supercommutator_skew, koszulSign_natCast_smul (k := k)]

/-- On degree-`1` generators, `scomm` is the anticommutator `ι k x * ι k y + ι k y * ι k x`. -/
@[simp, grind =]
theorem scomm_ι_ι (x y : L) :
    scomm (TensorAlgebra.ι k x) (TensorAlgebra.ι k y) =
      TensorAlgebra.ι k x * TensorAlgebra.ι k y + TensorAlgebra.ι k y * TensorAlgebra.ι k x := by
  rw [scomm_of_mem_tensorParityGrading (ι_mem_tensorParityGrading_one x)
      (ι_mem_tensorParityGrading_one y), Superalgebra.supercommutator_one_one]

/-- Right graded Poisson (Leibniz) identity for `scomm`. -/
theorem scomm_mul_right_of_mem {n m : ℕ} {U V : TensorAlgebra k L}
    (hU : U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (hV : V ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m)
    (W : TensorAlgebra k L) :
    scomm U (V * W) = scomm U V * W + (-1 : k) ^ (n * m) • (V * scomm U W) := by
  have hU' := mem_tensorParityGrading_of_mem_pow_range_ι hU
  have hV' := mem_tensorParityGrading_of_mem_pow_range_ι hV
  have hhom : ∀ (p : ZMod 2) {w : TensorAlgebra k L}, w ∈ tensorParityGrading k L p →
      scomm U (V * w) = scomm U V * w + (-1 : k) ^ (n * m) • (V * scomm U w) := fun p _ hw ↦ by
    rw [scomm_of_mem_tensorParityGrading hU' (SetLike.mul_mem_graded hV' hw),
      scomm_of_mem_tensorParityGrading hU' hV', scomm_of_mem_tensorParityGrading hU' hw,
      Superalgebra.supercommutator_mul_right, koszulSign_natCast_smul (k := k)]
  conv_lhs => rw [← Superalgebra.proj_zero_add_proj_one (tensorParityGrading k L) W,
    mul_add, map_add]
  rw [hhom 0 (Superalgebra.proj_mem _ 0 W), hhom 1 (Superalgebra.proj_mem _ 1 W)]
  conv_rhs => rw [← Superalgebra.proj_zero_add_proj_one (tensorParityGrading k L) W]
  simp only [mul_add, map_add, smul_add]; abel

/-- Graded Jacobi identity for `scomm`. -/
theorem scomm_jacobi_of_mem {n m : ℕ} {U V : TensorAlgebra k L}
    (hU : U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (hV : V ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m)
    (W : TensorAlgebra k L) :
    scomm U (scomm V W) = scomm (scomm U V) W + (-1 : k) ^ (n * m) • scomm V (scomm U W) := by
  have hjac := (LieSuperalgebra.ofGradedAlgebra (tensorParityGrading k L)).bracket_jacobi W
    (mem_tensorParityGrading_of_mem_pow_range_ι hU) (mem_tensorParityGrading_of_mem_pow_range_ι hV)
  change scomm U (scomm V W) =
    scomm (scomm U V) W + Superalgebra.koszulSign (n : ZMod 2) (m : ZMod 2) • scomm V (scomm U W)
    at hjac
  rw [hjac, koszulSign_natCast_smul (k := k)]

/-! ### 2. Submodule supercommutator & subalgebra properties of $\mathrm{Ker}(\mathbf{t})$ -/

/-- The `k`-linear span $[P, Q]_{\mathrm{s}}$ of `scomm U V` for `U ∈ P`, `V ∈ Q`. -/
noncomputable def submoduleScomm (P Q : Submodule k (TensorAlgebra k L)) :
    Submodule k (TensorAlgebra k L) :=
  Submodule.map₂ scomm P Q

/-- Every supercommutator `scomm U V` of `U ∈ P` and `V ∈ Q` belongs to `submoduleScomm P Q`. -/
theorem mem_submoduleScomm_of_mem {P Q : Submodule k (TensorAlgebra k L)}
    {U V : TensorAlgebra k L} (hU : U ∈ P) (hV : V ∈ Q) : scomm U V ∈ submoduleScomm P Q :=
  Submodule.apply_mem_map₂ scomm hU hV

private theorem submoduleScomm_le_swap_of_isHomogeneous {P Q : Submodule k (TensorAlgebra k L)}
    (hP : P.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (hQ : Q.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·)) :
    submoduleScomm P Q ≤ submoduleScomm Q P := by
  have hPg := isGradedSubmodule_tensorParityGrading_of_isHomogeneous hP
  have hQg := isGradedSubmodule_tensorParityGrading_of_isHomogeneous hQ
  refine Submodule.map₂_le.mpr fun u hu v hv ↦ ?_
  have hhom : ∀ {p q : ZMod 2} {a b : TensorAlgebra k L},
      a ∈ P → a ∈ tensorParityGrading k L p → b ∈ Q → b ∈ tensorParityGrading k L q →
      scomm a b ∈ submoduleScomm Q P := fun {p q a b} haP hap hbQ hbq ↦ by
    have hskew := (LieSuperalgebra.ofGradedAlgebra (tensorParityGrading k L)).bracket_skew hap hbq
    change scomm a b = -(Superalgebra.koszulSign p q • scomm b a) at hskew; rw [hskew]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign p q) with h | h
    · rw [h, one_smul]; exact neg_mem (mem_submoduleScomm_of_mem hbQ haP)
    · rw [h, Units.neg_smul, one_smul, neg_neg]; exact mem_submoduleScomm_of_mem hbQ haP
  rw [← Superalgebra.proj_zero_add_proj_one (tensorParityGrading k L) u,
    ← Superalgebra.proj_zero_add_proj_one (tensorParityGrading k L) v]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (hPg _ u hu) (Superalgebra.proj_mem _ _ u) (hQg _ v hv) (Superalgebra.proj_mem _ _ v)

/-- Symmetry `[P, Q]_s = [Q, P]_s` for `ℕ`-homogeneous submodules. -/
theorem submoduleScomm_comm_of_isHomogeneous {P Q : Submodule k (TensorAlgebra k L)}
    (hP : P.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (hQ : Q.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·)) :
    submoduleScomm P Q = submoduleScomm Q P :=
  le_antisymm (submoduleScomm_le_swap_of_isHomogeneous hP hQ)
    (submoduleScomm_le_swap_of_isHomogeneous hQ hP)

/-- `LinearMap.range (TensorAlgebra.ι k) ^ 0 ≤ LinearMap.ker (signedRandomToTop k L)`. -/
theorem pow_zero_range_ι_le_ker_signedRandomToTop :
    LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 0 ≤
      LinearMap.ker (signedRandomToTop k L) := by
  rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
  exact signedRandomToTop_one

/-- `LinearMap.ker (signedRandomToTop k L)` is closed under multiplication. -/
theorem mul_ker_signedRandomToTop_le :
    LinearMap.ker (signedRandomToTop k L) * LinearMap.ker (signedRandomToTop k L) ≤
      LinearMap.ker (signedRandomToTop k L) := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) := (LinearMap.range (TensorAlgebra.ι k) ^ ·)
  rw [Submodule.mul_le]; intro U hU V hV
  have hV0 : signedRandomToTop k L V = 0 := LinearMap.mem_ker.mp hV
  rw [LinearMap.mem_ker, ← DirectSum.sum_support_decompose 𝒜 U, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hUn_ker : signedRandomToTop k L (DirectSum.decompose 𝒜 U n : TensorAlgebra k L) = 0 :=
    LinearMap.mem_ker.mp (isHomogeneous_ker_signedRandomToTop n hU)
  rw [signedRandomToTop_mul_of_mem (DirectSum.decompose 𝒜 U n).2 V, hUn_ker, hV0,
    zero_mul, map_zero, smul_zero, add_zero]

variable (k L) in
/-- `LinearMap.ker (signedRandomToTop k L)` bundled as a `k`-subalgebra. -/
noncomputable def signedKernelSubalgebra : Subalgebra k (TensorAlgebra k L) :=
  Submodule.toSubalgebra (LinearMap.ker (signedRandomToTop k L)) signedRandomToTop_one
    fun _ _ hU hV ↦ mul_ker_signedRandomToTop_le (Submodule.mul_mem_mul hU hV)

/-- The underlying `k`-submodule of `signedKernelSubalgebra k L` is
`LinearMap.ker (signedRandomToTop k L)`. -/
@[simp]
theorem signedKernelSubalgebra_toSubmodule :
    (signedKernelSubalgebra k L).toSubmodule = LinearMap.ker (signedRandomToTop k L) := rfl

/-- Membership in `signedKernelSubalgebra k L` coincides with `ker (signedRandomToTop k L)`. -/
@[simp, grind =]
theorem mem_signedKernelSubalgebra_iff {U : TensorAlgebra k L} :
    U ∈ signedKernelSubalgebra k L ↔ U ∈ LinearMap.ker (signedRandomToTop k L) := Iff.rfl

/-- `[L, L]_s ⊆ Ker(t)`. -/
theorem submoduleScomm_range_ι_self_le_ker_signedRandomToTop :
    submoduleScomm (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L))
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L)) ≤
      LinearMap.ker (signedRandomToTop k L) := by
  refine Submodule.map₂_le.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, scomm_ι_ι, map_add,
    signedRandomToTop_mul_of_mem (ι_mem_pow_one_range_ι x),
    signedRandomToTop_mul_of_mem (ι_mem_pow_one_range_ι y),
    signedRandomToTop_ι, signedRandomToTop_ι, secondSlotInsert_ι, secondSlotInsert_ι,
    pow_one, neg_one_smul, neg_one_smul]; abel

/-- `[L, Ker(t)]_s ⊆ Ker(t)`. -/
theorem submoduleScomm_range_ι_ker_signedRandomToTop_le :
    submoduleScomm (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L))
      (LinearMap.ker (signedRandomToTop k L)) ≤ LinearMap.ker (signedRandomToTop k L) := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) := (LinearMap.range (TensorAlgebra.ι k) ^ ·)
  refine Submodule.map₂_le.mpr ?_
  rintro _ ⟨u, rfl⟩ V hV
  rw [LinearMap.mem_ker, ← DirectSum.sum_support_decompose 𝒜 V, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  let Vm : TensorAlgebra k L := DirectSum.decompose 𝒜 V m
  have hVm_mem : Vm ∈ 𝒜 m := (DirectSum.decompose 𝒜 V m).2
  have hVm_ker : signedRandomToTop k L Vm = 0 :=
    LinearMap.mem_ker.mp (isHomogeneous_ker_signedRandomToTop m hV)
  change signedRandomToTop k L (scomm (TensorAlgebra.ι k u) Vm) = 0
  rw [scomm_of_mem (ι_mem_pow_one_range_ι u) hVm_mem, one_mul, map_sub, map_smul,
    signedRandomToTop_mul_of_mem (ι_mem_pow_one_range_ι u) Vm,
    signedRandomToTop_mul_of_mem hVm_mem (TensorAlgebra.ι k u),
    signedRandomToTop_ι, hVm_ker, map_zero, smul_zero, add_zero, zero_mul, zero_add,
    secondSlotInsert_ι, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul, sub_self]

/-- For every `x : L`, `TensorAlgebra.ι k x * TensorAlgebra.ι k x ∈ ker (signedRandomToTop k L)`. -/
theorem ι_mul_self_mem_ker_signedRandomToTop (x : L) :
    TensorAlgebra.ι k x * TensorAlgebra.ι k x ∈ LinearMap.ker (signedRandomToTop k L) := by
  rw [LinearMap.mem_ker, signedRandomToTop_mul_of_mem (ι_mem_pow_one_range_ι x),
    signedRandomToTop_ι, secondSlotInsert_ι, pow_one, neg_one_smul, add_neg_cancel]

/-! ### 3. Section 5 submodules $L_i$, $\overline{\mathfrak{g}}$, $P$, and $\mathfrak{h}$ -/

variable (k L) in
/-- The iterated supercommutator submodules $L_i \subseteq \mathrm{T}(L)$,
totalized at `0` by `0 ↦ ⊥`, with `1 ↦ range (ι k)` and `i + 2 ↦ [L, L_{i + 1}]_s`. -/
noncomputable def signedLieComponent : ℕ → Submodule k (TensorAlgebra k L)
  | 0 => ⊥
  | 1 => LinearMap.range (TensorAlgebra.ι k)
  | i + 2 => submoduleScomm (LinearMap.range (TensorAlgebra.ι k)) (signedLieComponent (i + 1))

/-- At index `0`, `signedLieComponent k L 0` is `⊥`. -/
@[simp] theorem signedLieComponent_zero : signedLieComponent k L 0 = ⊥ := rfl

/-- At index `1`, `signedLieComponent k L 1` is `LinearMap.range (TensorAlgebra.ι k)`. -/
@[simp]
theorem signedLieComponent_one : signedLieComponent k L 1 = LinearMap.range (TensorAlgebra.ι k) :=
  rfl

/-- At index `2`, `signedLieComponent k L 2` is `[L, L]_s`. -/
theorem signedLieComponent_two :
    signedLieComponent k L 2 =
      submoduleScomm (LinearMap.range (TensorAlgebra.ι k)) (LinearMap.range (TensorAlgebra.ι k)) :=
  rfl

/-- Recursive step `L_{i + 1} = [L, L_i]_s` for every positive integer `1 ≤ i`. -/
theorem signedLieComponent_succ_of_pos {i : ℕ} (hi : 1 ≤ i) :
    signedLieComponent k L (i + 1) =
      submoduleScomm (LinearMap.range (TensorAlgebra.ι k)) (signedLieComponent k L i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi; rfl

/-- Every `signedLieComponent k L i` is contained in `LinearMap.range (TensorAlgebra.ι k) ^ i`. -/
theorem signedLieComponent_le_pow_range_ι :
    ∀ i : ℕ, signedLieComponent k L i ≤ LinearMap.range (TensorAlgebra.ι k) ^ i
  | 0 => bot_le
  | 1 => by rw [signedLieComponent_one, pow_one]
  | n + 2 => by
    rw [signedLieComponent_succ_of_pos (Nat.succ_pos n)]
    refine Submodule.map₂_le.mpr fun u hu v hv ↦ ?_
    have hu1 : u ∈ LinearMap.range (TensorAlgebra.ι k) ^ 1 := by rwa [pow_one]
    rw [show n + 2 = 1 + (n + 1) from (Nat.add_comm 1 (n + 1)).symm]
    exact scomm_mem_pow_range_ι hu1 (signedLieComponent_le_pow_range_ι (n + 1) hv)

/-- Every `signedLieComponent k L i` is an `ℕ`-homogeneous submodule of `TensorAlgebra k L`. -/
theorem isHomogeneous_signedLieComponent (i : ℕ) :
    (signedLieComponent k L i).IsHomogeneous (LinearMap.range (TensorAlgebra.ι k) ^ ·) :=
  isHomogeneous_of_le_pow_range_ι (signedLieComponent_le_pow_range_ι i)

private theorem isHomogeneous_range_ι :
    (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L)).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k) ^ ·) :=
  isHomogeneous_signedLieComponent 1

variable (k L) in
/-- The derived supercommutator submodule $\overline{\mathfrak{g}} = \bigsqcup_{i \ge 2} L_i$. -/
noncomputable def signedDerivedLieSubmodule : Submodule k (TensorAlgebra k L) :=
  ⨆ i ∈ Set.Ici 2, signedLieComponent k L i

private theorem signedDerivedLieSubmodule_eq_iSup_add_two :
    signedDerivedLieSubmodule k L = ⨆ j : ℕ, signedLieComponent k L (j + 2) := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (iSup_le fun j ↦ ?_)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact le_iSup (fun m : ℕ ↦ signedLieComponent k L (m + 2)) j
  · exact le_biSup (signedLieComponent k L) (show 2 ≤ j + 2 by omega)

/-- Every component $L_i$ with `2 ≤ i` lies in `signedDerivedLieSubmodule k L`. -/
theorem signedLieComponent_le_signedDerivedLieSubmodule {i : ℕ} (hi : 2 ≤ i) :
    signedLieComponent k L i ≤ signedDerivedLieSubmodule k L :=
  le_biSup (signedLieComponent k L) hi

/-- `signedDerivedLieSubmodule k L` ($\overline{\mathfrak{g}}$) is `ℕ`-homogeneous. -/
theorem isHomogeneous_signedDerivedLieSubmodule :
    (signedDerivedLieSubmodule k L).IsHomogeneous (LinearMap.range (TensorAlgebra.ι k) ^ ·) := by
  rw [signedDerivedLieSubmodule_eq_iSup_add_two]
  exact isHomogeneous_iSup_pow_range_ι (fun j : ℕ ↦ signedLieComponent k L (j + 2))
    fun j ↦ isHomogeneous_signedLieComponent (j + 2)

variable (k L) in
/-- The `k`-submodule $P \subseteq L^{\otimes 2}$ spanned by squares `ι k x * ι k x`. -/
def signedSquareSubmodule : Submodule k (TensorAlgebra k L) :=
  Submodule.span k (Set.range fun x : L ↦ TensorAlgebra.ι k x * TensorAlgebra.ι k x)

/-- Unfolding lemma for `signedSquareSubmodule k L`. -/
theorem signedSquareSubmodule_def :
    signedSquareSubmodule k L =
      Submodule.span k (Set.range fun x : L ↦ TensorAlgebra.ι k x * TensorAlgebra.ι k x) := rfl

/-- Every generator square `ι k x * ι k x` lies in `signedSquareSubmodule k L`. -/
theorem ι_mul_self_mem_signedSquareSubmodule (x : L) :
    TensorAlgebra.ι k x * TensorAlgebra.ι k x ∈ signedSquareSubmodule k L :=
  Submodule.subset_span ⟨x, rfl⟩

/-- `signedSquareSubmodule k L` ($P$) lies inside `LinearMap.range (TensorAlgebra.ι k) ^ 2`. -/
theorem signedSquareSubmodule_le_pow_two_range_ι :
    signedSquareSubmodule k L ≤ LinearMap.range (TensorAlgebra.ι k) ^ 2 := by
  rw [signedSquareSubmodule_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [sq]; exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)

/-- `signedSquareSubmodule k L` ($P$) is `ℕ`-homogeneous. -/
theorem isHomogeneous_signedSquareSubmodule :
    (signedSquareSubmodule k L).IsHomogeneous (LinearMap.range (TensorAlgebra.ι k) ^ ·) :=
  isHomogeneous_of_le_pow_range_ι signedSquareSubmodule_le_pow_two_range_ι

/-- When `2` is invertible in `k`, $P \subseteq L_2$. -/
theorem signedSquareSubmodule_le_signedLieComponent_two (h2 : IsUnit (2 : k)) :
    signedSquareSubmodule k L ≤ signedLieComponent k L 2 := by
  obtain ⟨u, hu⟩ := h2
  rw [signedSquareSubmodule_def, Submodule.span_le]; rintro _ ⟨x, rfl⟩; dsimp only
  have hmem : scomm (TensorAlgebra.ι k x) (TensorAlgebra.ι k x) ∈ signedLieComponent k L 2 :=
    mem_submoduleScomm_of_mem (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have hxx : (↑u⁻¹ : k) • scomm (TensorAlgebra.ι k x) (TensorAlgebra.ι k x) =
      TensorAlgebra.ι k x * TensorAlgebra.ι k x := by
    rw [scomm_ι_ι, ← two_smul k, smul_smul, ← hu, Units.inv_mul, one_smul]
  rw [← hxx]; exact Submodule.smul_mem _ _ hmem

/-- When `2` is invertible in `k`, $P \subseteq \overline{\mathfrak{g}}$. -/
theorem signedSquareSubmodule_le_signedDerivedLieSubmodule (h2 : IsUnit (2 : k)) :
    signedSquareSubmodule k L ≤ signedDerivedLieSubmodule k L :=
  (signedSquareSubmodule_le_signedLieComponent_two h2).trans
    (signedLieComponent_le_signedDerivedLieSubmodule (le_refl 2))

variable (k L) in
/-- The total generator submodule $\mathfrak{h} = \overline{\mathfrak{g}} + P$. -/
noncomputable def signedTotalLieSubmodule : Submodule k (TensorAlgebra k L) :=
  signedDerivedLieSubmodule k L ⊔ signedSquareSubmodule k L

/-- `signedTotalLieSubmodule k L` ($\mathfrak{h}$) is `ℕ`-homogeneous. -/
theorem isHomogeneous_signedTotalLieSubmodule :
    (signedTotalLieSubmodule k L).IsHomogeneous (LinearMap.range (TensorAlgebra.ι k) ^ ·) :=
  isHomogeneous_sup_pow_range_ι isHomogeneous_signedDerivedLieSubmodule
    isHomogeneous_signedSquareSubmodule

/-- $\overline{\mathfrak{g}} + L$ is `ℕ`-homogeneous. -/
theorem isHomogeneous_signedDerived_sup_range_ι :
    (signedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k)).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k) ^ ·) :=
  isHomogeneous_sup_pow_range_ι isHomogeneous_signedDerivedLieSubmodule isHomogeneous_range_ι

/-- $\mathfrak{h} + L$ is `ℕ`-homogeneous. -/
theorem isHomogeneous_signedTotal_sup_range_ι :
    (signedTotalLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k)).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k) ^ ·) :=
  isHomogeneous_sup_pow_range_ι isHomogeneous_signedTotalLieSubmodule isHomogeneous_range_ι

/-- When `2` is invertible in `k`, $\mathfrak{h} = \overline{\mathfrak{g}}$. -/
theorem signedTotalLieSubmodule_eq_of_isUnit_two (h2 : IsUnit (2 : k)) :
    signedTotalLieSubmodule k L = signedDerivedLieSubmodule k L :=
  sup_eq_left.mpr (signedSquareSubmodule_le_signedDerivedLieSubmodule h2)

/-! ### 4. Supercommutator closure & Lie superalgebras (Propositions 5.6 and 5.7) -/

/-- Supercommutator invariance $[L, \overline{\mathfrak{g}}]_{\mathrm{s}} \subseteq
\overline{\mathfrak{g}}$. -/
theorem submoduleScomm_range_ι_signedDerivedLieSubmodule_le :
    submoduleScomm (LinearMap.range (TensorAlgebra.ι k)) (signedDerivedLieSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
  conv_lhs =>
    rw [signedDerivedLieSubmodule_eq_iSup_add_two, submoduleScomm, Submodule.map₂_iSup_right]
  refine iSup_le fun j ↦ ?_
  change submoduleScomm _ _ ≤ signedDerivedLieSubmodule k L
  rw [← signedLieComponent_succ_of_pos (show 1 ≤ j + 2 by omega)]
  exact signedLieComponent_le_signedDerivedLieSubmodule (k := k) (L := L)
    (show 2 ≤ j + 2 + 1 by omega)

/-- Adjoint square identity $[U, x^2]_{\mathrm{s}} = [[U, x]_{\mathrm{s}}, x]_{\mathrm{s}}$. -/
theorem scomm_ι_mul_self (U : TensorAlgebra k L) (x : L) :
    scomm U (TensorAlgebra.ι k x * TensorAlgebra.ι k x) =
      scomm (scomm U (TensorAlgebra.ι k x)) (TensorAlgebra.ι k x) := by
  let X := TensorAlgebra.ι k x
  have hX : X ∈ tensorParityGrading k L 1 := ι_mem_tensorParityGrading_one x
  have hXX : X * X ∈ tensorParityGrading k L 0 := by
    have h := SetLike.mul_mem_graded hX hX
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
  have h0 : ∀ {A : TensorAlgebra k L}, A ∈ tensorParityGrading k L 0 →
      scomm A (X * X) = scomm (scomm A X) X := fun {A} hA ↦ by
    have hAX : scomm A X ∈ tensorParityGrading k L 1 := by
      rw [scomm_of_mem_tensorParityGrading hA hX]
      simpa using Superalgebra.supercommutator_mem hA hX
    rw [scomm_of_mem_tensorParityGrading hA hXX, scomm_of_mem_tensorParityGrading hAX hX,
      scomm_of_mem_tensorParityGrading hA hX, Superalgebra.supercommutator_zero_left,
      Superalgebra.supercommutator_one_one, Superalgebra.supercommutator_zero_left,
      sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]; abel
  have h1 : ∀ {A : TensorAlgebra k L}, A ∈ tensorParityGrading k L 1 →
      scomm A (X * X) = scomm (scomm A X) X := fun {A} hA ↦ by
    have hAX : scomm A X ∈ tensorParityGrading k L 0 := by
      rw [scomm_of_mem_tensorParityGrading hA hX]
      have h := Superalgebra.supercommutator_mem hA hX
      rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
    rw [scomm_of_mem_tensorParityGrading hA hXX, scomm_of_mem_tensorParityGrading hAX hX,
      scomm_of_mem_tensorParityGrading hA hX, Superalgebra.supercommutator_zero_right,
      Superalgebra.supercommutator_zero_left, Superalgebra.supercommutator_one_one,
      add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]; abel
  change scomm U (X * X) = scomm (scomm U X) X
  rw [← Superalgebra.proj_zero_add_proj_one (tensorParityGrading k L) U]
  simp only [map_add, LinearMap.add_apply]
  rw [h0 (Superalgebra.proj_mem _ 0 U), h1 (Superalgebra.proj_mem _ 1 U)]

/-- Supercommutator inclusion $[L, P]_{\mathrm{s}} \subseteq \overline{\mathfrak{g}}$. -/
theorem submoduleScomm_range_ι_signedSquareSubmodule_le :
    submoduleScomm (LinearMap.range (TensorAlgebra.ι k)) (signedSquareSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
  have hswap : submoduleScomm (signedDerivedLieSubmodule k L)
      (LinearMap.range (TensorAlgebra.ι k)) ≤ signedDerivedLieSubmodule k L := by
    rw [submoduleScomm_comm_of_isHomogeneous isHomogeneous_signedDerivedLieSubmodule
      isHomogeneous_range_ι]
    exact submoduleScomm_range_ι_signedDerivedLieSubmodule_le
  refine Submodule.map₂_le.mpr ?_
  rintro _ ⟨u, rfl⟩ v hv
  change v ∈ (signedDerivedLieSubmodule k L).comap (scomm (TensorAlgebra.ι k u))
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, scomm_ι_mul_self]
  exact hswap (mem_submoduleScomm_of_mem
    (signedLieComponent_le_signedDerivedLieSubmodule (le_refl 2)
      (mem_submoduleScomm_of_mem (LinearMap.mem_range_self _ u) (LinearMap.mem_range_self _ x)))
    (LinearMap.mem_range_self _ x))

/-- Supercommutator inclusion $[L, \mathfrak{h}]_{\mathrm{s}} \subseteq \overline{\mathfrak{g}}$. -/
theorem submoduleScomm_range_ι_signedTotalLieSubmodule_le :
    submoduleScomm (LinearMap.range (TensorAlgebra.ι k)) (signedTotalLieSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
  rw [signedTotalLieSubmodule, submoduleScomm, Submodule.map₂_sup_right]
  exact sup_le submoduleScomm_range_ι_signedDerivedLieSubmodule_le
    submoduleScomm_range_ι_signedSquareSubmodule_le

/-- Graded Lie superbracket inclusion $[L_i, L_j]_{\mathrm{s}} \subseteq L_{i + j}$ for `1 ≤ i` and
`1 ≤ j`. -/
theorem submoduleScomm_signedLieComponent_le :
    ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j →
      submoduleScomm (signedLieComponent k L i) (signedLieComponent k L j) ≤
        signedLieComponent k L (i + j) := by
  intro i j hi hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction m generalizing i with
  | zero =>
    rw [Nat.zero_add,
      submoduleScomm_comm_of_isHomogeneous (isHomogeneous_signedLieComponent i)
        (isHomogeneous_signedLieComponent 1),
      signedLieComponent_one, ← signedLieComponent_succ_of_pos hi]
  | succ n ihn =>
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, signedLieComponent_succ_of_pos h1]
    refine Submodule.map₂_le.mpr fun x hx ↦ ?_
    change submoduleScomm _ _ ≤ (signedLieComponent k L (i + (n + 1 + 1))).comap (scomm x)
    refine Submodule.map₂_le.mpr fun u hu w hw ↦ ?_
    have hu_pow : u ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 1 := by
      rwa [pow_one]
    rw [Submodule.mem_comap, scomm_jacobi_of_mem (signedLieComponent_le_pow_range_ι i hx) hu_pow w]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have hxu : scomm x u ∈ signedLieComponent k L (i + 1) := by
        rw [signedLieComponent_succ_of_pos hi,
          submoduleScomm_comm_of_isHomogeneous isHomogeneous_range_ι
            (isHomogeneous_signedLieComponent i)]
        exact mem_submoduleScomm_of_mem hx hu
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ihn (Nat.le_add_left 1 i) h1 (mem_submoduleScomm_of_mem hxu hw)
    · have hxw := ihn hi h1 (mem_submoduleScomm_of_mem hx hw)
      have hsub : scomm u (scomm x w) ∈ signedLieComponent k L (i + (n + 1) + 1) := by
        rw [signedLieComponent_succ_of_pos (by omega : 1 ≤ i + (n + 1))]
        exact mem_submoduleScomm_of_mem hu hxw
      simpa [Nat.add_assoc] using hsub

private theorem submoduleScomm_signedSquare_signedLieComponent_le {i : ℕ} (hi : 1 ≤ i) :
    submoduleScomm (signedSquareSubmodule k L) (signedLieComponent k L i) ≤
      signedDerivedLieSubmodule k L := by
  rw [submoduleScomm_comm_of_isHomogeneous isHomogeneous_signedSquareSubmodule
    (isHomogeneous_signedLieComponent i)]
  refine Submodule.map₂_le.mpr fun u hu v hv ↦ ?_
  change v ∈ (signedDerivedLieSubmodule k L).comap (scomm u)
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, scomm_ι_mul_self]
  have hux : scomm u (TensorAlgebra.ι k x) ∈ signedLieComponent k L (i + 1) := by
    rw [signedLieComponent_succ_of_pos hi,
      submoduleScomm_comm_of_isHomogeneous isHomogeneous_range_ι
        (isHomogeneous_signedLieComponent i)]
    exact mem_submoduleScomm_of_mem hu (LinearMap.mem_range_self _ x)
  have huxx : scomm (scomm u (TensorAlgebra.ι k x)) (TensorAlgebra.ι k x) ∈
      signedLieComponent k L (i + 2) := by
    rw [show i + 2 = (i + 1) + 1 from rfl,
      signedLieComponent_succ_of_pos (Nat.le_add_left 1 i),
      submoduleScomm_comm_of_isHomogeneous isHomogeneous_range_ι
        (isHomogeneous_signedLieComponent (i + 1))]
    exact mem_submoduleScomm_of_mem hux (LinearMap.mem_range_self _ x)
  exact signedLieComponent_le_signedDerivedLieSubmodule (show 2 ≤ i + 2 by omega) huxx

/-- Supercommutator closure $[\overline{\mathfrak{g}}, \overline{\mathfrak{g}}]_{\mathrm{s}}
\subseteq \overline{\mathfrak{g}}$. -/
theorem submoduleScomm_signedDerivedLieSubmodule_self_le :
    submoduleScomm (signedDerivedLieSubmodule k L) (signedDerivedLieSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
  conv_lhs =>
    rw [signedDerivedLieSubmodule_eq_iSup_add_two, submoduleScomm, Submodule.map₂_iSup_left]
  refine iSup_le fun i ↦ ?_
  conv_lhs => rw [Submodule.map₂_iSup_right]
  refine iSup_le fun j ↦ ?_
  exact (submoduleScomm_signedLieComponent_le (k := k) (L := L) (show 1 ≤ i + 2 by omega)
      (show 1 ≤ j + 2 by omega)).trans
    (signedLieComponent_le_signedDerivedLieSubmodule (k := k) (L := L)
      (show 2 ≤ i + 2 + (j + 2) by omega))

/-- Supercommutator inclusion $[\mathfrak{h}, \mathfrak{h}]_{\mathrm{s}} \subseteq
\overline{\mathfrak{g}}$. -/
theorem submoduleScomm_signedTotalLieSubmodule_self_le :
    submoduleScomm (signedTotalLieSubmodule k L) (signedTotalLieSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
  have hhL : submoduleScomm (signedTotalLieSubmodule k L) (LinearMap.range (TensorAlgebra.ι k)) ≤
      signedDerivedLieSubmodule k L := by
    rw [submoduleScomm_comm_of_isHomogeneous isHomogeneous_signedTotalLieSubmodule
      isHomogeneous_range_ι]
    exact submoduleScomm_range_ι_signedTotalLieSubmodule_le
  have hgL : submoduleScomm (signedDerivedLieSubmodule k L) (LinearMap.range (TensorAlgebra.ι k)) ≤
      signedDerivedLieSubmodule k L := by
    rw [submoduleScomm_comm_of_isHomogeneous isHomogeneous_signedDerivedLieSubmodule
      isHomogeneous_range_ι]
    exact submoduleScomm_range_ι_signedDerivedLieSubmodule_le
  have hPg : submoduleScomm (signedSquareSubmodule k L) (signedDerivedLieSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
    conv_lhs =>
      rw [signedDerivedLieSubmodule_eq_iSup_add_two, submoduleScomm, Submodule.map₂_iSup_right]
    exact iSup_le fun j ↦
      submoduleScomm_signedSquare_signedLieComponent_le (k := k) (L := L)
        (show 1 ≤ j + 2 by omega)
  have hhg : submoduleScomm (signedTotalLieSubmodule k L) (signedDerivedLieSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
    rw [signedTotalLieSubmodule, submoduleScomm, Submodule.map₂_sup_left]
    exact sup_le submoduleScomm_signedDerivedLieSubmodule_self_le hPg
  have hhP : submoduleScomm (signedTotalLieSubmodule k L) (signedSquareSubmodule k L) ≤
      signedDerivedLieSubmodule k L := by
    refine Submodule.map₂_le.mpr fun u hu v hv ↦ ?_
    change v ∈ (signedDerivedLieSubmodule k L).comap (scomm u)
    refine (Submodule.span_le.mpr ?_) hv
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, scomm_ι_mul_self]
    exact hgL (mem_submoduleScomm_of_mem
      (hhL (mem_submoduleScomm_of_mem hu (LinearMap.mem_range_self _ x)))
      (LinearMap.mem_range_self _ x))
  conv_lhs => rw [signedTotalLieSubmodule, submoduleScomm, Submodule.map₂_sup_right]
  exact sup_le hhg hhP

/-- Supercommutator closure $[\mathfrak{h} + L, \mathfrak{h} + L]_{\mathrm{s}} \subseteq
\overline{\mathfrak{g}}$. -/
theorem submoduleScomm_signedTotal_sup_range_ι_le :
    submoduleScomm
      (signedTotalLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k))
      (signedTotalLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k)) ≤
      signedDerivedLieSubmodule k L := by
  have hhL : submoduleScomm (signedTotalLieSubmodule k L) (LinearMap.range (TensorAlgebra.ι k)) ≤
      signedDerivedLieSubmodule k L := by
    rw [submoduleScomm_comm_of_isHomogeneous isHomogeneous_signedTotalLieSubmodule
      isHomogeneous_range_ι]
    exact submoduleScomm_range_ι_signedTotalLieSubmodule_le
  refine Submodule.map₂_le.mpr fun x hx y hy ↦ ?_
  rcases Submodule.mem_sup.mp hx with ⟨h₁, hh₁, l₁, hl₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨h₂, hh₂, l₂, hl₂, rfl⟩
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
  · exact submoduleScomm_signedTotalLieSubmodule_self_le (mem_submoduleScomm_of_mem hh₁ hh₂)
  · exact submoduleScomm_range_ι_signedTotalLieSubmodule_le (mem_submoduleScomm_of_mem hl₁ hh₂)
  · exact hhL (mem_submoduleScomm_of_mem hh₁ hl₂)
  · exact signedLieComponent_le_signedDerivedLieSubmodule (le_refl 2)
      (mem_submoduleScomm_of_mem hl₁ hl₂)

/-- Supercommutator closure $[\overline{\mathfrak{g}} + L, \overline{\mathfrak{g}} + L]_{\mathrm{s}}
\subseteq \overline{\mathfrak{g}}$. -/
theorem submoduleScomm_signedDerived_sup_range_ι_le :
    submoduleScomm
      (signedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k))
      (signedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k)) ≤
      signedDerivedLieSubmodule k L := by
  have hle : signedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k) ≤
      signedTotalLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k) :=
    sup_le_sup_right le_sup_left _
  exact (Submodule.map₂_le_map₂ hle hle).trans submoduleScomm_signedTotal_sup_range_ι_le

variable (k L) in
/-- Canonical `LieSuperalgebra` on $\overline{\mathfrak{g}}$. -/
@[instance_reducible] noncomputable def signedDerivedLieSuperalgebra :
    let _ := Superalgebra.decompositionSubGrading (tensorParityGrading k L)
      (isGradedSubmodule_tensorParityGrading_of_isHomogeneous
        isHomogeneous_signedDerivedLieSubmodule)
    LieSuperalgebra k
      (Superalgebra.subGrading (tensorParityGrading k L) (signedDerivedLieSubmodule k L)) :=
  let _ := LieSuperalgebra.ofGradedAlgebra (tensorParityGrading k L)
  LieSuperalgebra.subalgebra (tensorParityGrading k L)
    (isGradedSubmodule_tensorParityGrading_of_isHomogeneous isHomogeneous_signedDerivedLieSubmodule)
    fun _ hx _ hy ↦
      submoduleScomm_signedDerivedLieSubmodule_self_le (mem_submoduleScomm_of_mem hx hy)

variable (k L) in
/-- Canonical `LieSuperalgebra` on $\mathfrak{h}$. -/
@[instance_reducible] noncomputable def signedTotalLieSuperalgebra :
    let _ := Superalgebra.decompositionSubGrading (tensorParityGrading k L)
      (isGradedSubmodule_tensorParityGrading_of_isHomogeneous isHomogeneous_signedTotalLieSubmodule)
    LieSuperalgebra k
      (Superalgebra.subGrading (tensorParityGrading k L) (signedTotalLieSubmodule k L)) :=
  let _ := LieSuperalgebra.ofGradedAlgebra (tensorParityGrading k L)
  LieSuperalgebra.subalgebra (tensorParityGrading k L)
    (isGradedSubmodule_tensorParityGrading_of_isHomogeneous isHomogeneous_signedTotalLieSubmodule)
    fun _ hx _ hy ↦ Submodule.mem_sup_left
      (submoduleScomm_signedTotalLieSubmodule_self_le (mem_submoduleScomm_of_mem hx hy))

variable (k L) in
/-- Canonical `LieSuperalgebra` on $\overline{\mathfrak{g}} + L$. -/
@[instance_reducible] noncomputable def signedDerivedPlusGenLieSuperalgebra :
    let _ := Superalgebra.decompositionSubGrading (tensorParityGrading k L)
      (isGradedSubmodule_tensorParityGrading_of_isHomogeneous
        isHomogeneous_signedDerived_sup_range_ι)
    LieSuperalgebra k (Superalgebra.subGrading (tensorParityGrading k L)
      (signedDerivedLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k))) :=
  let _ := LieSuperalgebra.ofGradedAlgebra (tensorParityGrading k L)
  LieSuperalgebra.subalgebra (tensorParityGrading k L)
    (isGradedSubmodule_tensorParityGrading_of_isHomogeneous isHomogeneous_signedDerived_sup_range_ι)
    fun _ hx _ hy ↦ Submodule.mem_sup_left
      (submoduleScomm_signedDerived_sup_range_ι_le (mem_submoduleScomm_of_mem hx hy))

variable (k L) in
/-- Canonical `LieSuperalgebra` on $\mathfrak{h} + L$. -/
@[instance_reducible] noncomputable def signedTotalPlusGenLieSuperalgebra :
    let _ := Superalgebra.decompositionSubGrading (tensorParityGrading k L)
      (isGradedSubmodule_tensorParityGrading_of_isHomogeneous isHomogeneous_signedTotal_sup_range_ι)
    LieSuperalgebra k (Superalgebra.subGrading (tensorParityGrading k L)
      (signedTotalLieSubmodule k L ⊔ LinearMap.range (TensorAlgebra.ι k))) :=
  let _ := LieSuperalgebra.ofGradedAlgebra (tensorParityGrading k L)
  LieSuperalgebra.subalgebra (tensorParityGrading k L)
    (isGradedSubmodule_tensorParityGrading_of_isHomogeneous isHomogeneous_signedTotal_sup_range_ι)
    fun _ hx _ hy ↦ Submodule.mem_sup_left (Submodule.mem_sup_left
      (submoduleScomm_signedTotal_sup_range_ι_le (mem_submoduleScomm_of_mem hx hy)))

end SignedLieStructure

end Papers.arxiv_1505_01201
