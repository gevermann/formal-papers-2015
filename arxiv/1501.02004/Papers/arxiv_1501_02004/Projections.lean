module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanya Kostova, Geoffrey Oxberry, Kyle
   Chand, William Arrighi, "Error bounds and analysis of proper orthogonal decomposition model
   reduction methods using snapshots from the solution and the time derivatives",
   arXiv:1501.02004, https://arxiv.org/abs/1501.02004. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Pod
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Partitioned Orthogonal Projections and SVD Snapshot Estimates

Formalization of the preliminary proper orthogonal decomposition (POD) projections and singular
value decomposition (SVD) snapshot truncation estimates:

1. **Partitioned orthogonal projections**: Given an orthonormal basis `(u_k)` of
   `EuclideanSpace ℝ (Fin n)` and cutoff indices `l ≤ m`, we define `projTilde u l` (onto
   modes `k < l`), `projBreve u l m` (onto modes `l ≤ k < m`), `projBar u m` (onto modes
   `m ≤ k`), and `projOrth u l = I - projTilde u l`, and prove their resolution of the
   identity, unit operator norms on nonempty blocks, idempotence, self-adjointness, mutual
   orthogonality, and compatibility with `ReducedOrder.podProjectCLM`.
2. **SVD snapshot expansions and truncation bounds**: Given a snapshot matrix
   `Y : Matrix (Fin n) (Fin m) ℝ`, we expand each snapshot column in the singular basis of
   `Y.toEuclideanLin`, prove the `l`-term truncation error bound `≤ σ_l`, derive the
   norm bounds for `projTilde`, `projBreve`, `projBar`, and `projOrth` on snapshot columns,
   and specialize to the combined snapshot matrix `combinedSnapshots Y F = [Y | F]`.

All results are proved under standard Lean axioms.
-/

public section

open PaperLib
open scoped InnerProductSpace

namespace Papers.arxiv_1501_02004

local notation "PodBasis" n => OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
local notation "PodOp" n => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### Index-subset orthogonal projections on Euclidean space -/

section IndexSubsetProjection

variable {n : ℕ}

/-- Orthogonal projection onto the span of `{u k | k ∈ S}` for an orthonormal basis `u` of
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def basisSetProj (u : PodBasis n) (S : Finset (Fin n)) : PodOp n :=
  ∑ k ∈ S, (innerSL ℝ (u k)).smulRight (u k)

private theorem basisSetProj_apply (u : PodBasis n) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    basisSetProj u S x = ∑ k ∈ S, ⟪x, u k⟫_ℝ • u k := by
  simp only [basisSetProj, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_comm]
private theorem basisSetProj_basis_of_mem (u : PodBasis n) {S : Finset (Fin n)}
    {k : Fin n} (hk : k ∈ S) : basisSetProj u S (u k) = u k := by
  rw [basisSetProj_apply, Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, u.norm_eq_one, one_pow, one_smul]
  · intro j _ hjk; rw [u.orthonormal.2 hjk.symm, zero_smul]
  · intro hkS; exact absurd hk hkS
private theorem basisSetProj_basis_of_notMem (u : PodBasis n) {S : Finset (Fin n)}
    {k : Fin n} (hk : k ∉ S) : basisSetProj u S (u k) = 0 := by
  rw [basisSetProj_apply, Finset.sum_eq_zero]
  intro j hj; have hkj : k ≠ j := fun h ↦ hk (h ▸ hj); rw [u.orthonormal.2 hkj, zero_smul]
private theorem inner_basisSetProj_left (u : PodBasis n) (S : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪basisSetProj u S x, y⟫_ℝ = ⟪x, basisSetProj u S y⟫_ℝ := by
  simp only [basisSetProj_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, real_inner_comm (u k) y]
private theorem norm_basisSetProj_apply_sq (u : PodBasis n) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ‖basisSetProj u S x‖ ^ 2 = ∑ k ∈ S, ⟪x, u k⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, basisSetProj_apply, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single k]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, u.norm_eq_one, one_pow, mul_one, sq]
  · intro j _ hjk; rw [real_inner_smul_right, u.orthonormal.2 hjk.symm, mul_zero]
  · intro hkS; exact absurd hk hkS
private theorem norm_basisSetProj_le_one (u : PodBasis n) (S : Finset (Fin n)) :
    ‖basisSetProj u S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖basisSetProj u S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_basisSetProj_apply_sq]
    calc ∑ k ∈ S, ⟪x, u k⟫_ℝ ^ 2
        ≤ ∑ k : Fin n, ⟪x, u k⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
      _ = ∑ k : Fin n, ‖⟪u k, x⟫_ℝ‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
      _ ≤ ‖x‖ ^ 2 := u.orthonormal.sum_inner_products_le x
  nlinarith [norm_nonneg (basisSetProj u S x), norm_nonneg x]
private theorem norm_basisSetProj_eq_one (u : PodBasis n) {S : Finset (Fin n)}
    (hS : S.Nonempty) : ‖basisSetProj u S‖ = 1 := by
  refine le_antisymm (norm_basisSetProj_le_one u S) ?_
  obtain ⟨k, hk⟩ := hS
  have h1 := (basisSetProj u S).le_opNorm (u k)
  rwa [basisSetProj_basis_of_mem u hk, u.norm_eq_one, mul_one] at h1
private theorem basisSetProj_comp_of_disjoint (u : PodBasis n) {S T : Finset (Fin n)}
    (hST : Disjoint S T) : basisSetProj u S ∘L basisSetProj u T = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  rw [basisSetProj_apply u T x, map_sum]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [map_smul, basisSetProj_basis_of_notMem u (Finset.disjoint_right.mp hST hk), smul_zero]
private theorem basisSetProj_comp_self (u : PodBasis n) (S : Finset (Fin n)) :
    basisSetProj u S ∘L basisSetProj u S = basisSetProj u S := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  conv_rhs => rw [basisSetProj_apply u S x]
  rw [basisSetProj_apply u S x, map_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [map_smul, basisSetProj_basis_of_mem u hk]
private theorem basisSetProj_union_of_disjoint (u : PodBasis n) {S T : Finset (Fin n)}
    (hST : Disjoint S T) : basisSetProj u (S ∪ T) = basisSetProj u S + basisSetProj u T := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [basisSetProj_apply, add_apply, Finset.sum_union hST]
private theorem basisSetProj_univ (u : PodBasis n) :
    basisSetProj u Finset.univ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [basisSetProj_apply, ContinuousLinearMap.id_apply]
  conv_rhs => rw [← u.sum_repr' x]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]

end IndexSubsetProjection

/-! ### Partitioned POD projections (`projTilde`, `projBreve`, `projBar`, `projOrth`) -/

section PartitionedProjections

variable {n : ℕ}

/-- Reduced-basis projection `P̃` onto the span of the first `l` basis modes `{u k | k < l}`. -/
@[expose] noncomputable def projTilde (u : PodBasis n) (l : ℕ) : PodOp n :=
  basisSetProj u (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < l)

/-- Unfolds `projTilde` as `basisSetProj` on `{k : Fin n | k < l}`. -/
theorem projTilde_def (u : PodBasis n) (l : ℕ) :
    projTilde u l = basisSetProj u (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < l) := rfl

/-- Pointwise evaluation of `projTilde`. -/
@[simp] theorem projTilde_apply (u : PodBasis n) (l : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projTilde u l x =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < l), ⟪x, u k⟫_ℝ • u k :=
  basisSetProj_apply u _ x

/-- Truncated active-mode projection `P̆` onto `{u k | l ≤ k < m}`. -/
@[expose] noncomputable def projBreve (u : PodBasis n) (l m : ℕ) : PodOp n :=
  basisSetProj u (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < m)

/-- Unfolds `projBreve` as `basisSetProj` on `{k : Fin n | l ≤ k ∧ k < m}`. -/
theorem projBreve_def (u : PodBasis n) (l m : ℕ) :
    projBreve u l m =
      basisSetProj u (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < m) := rfl

/-- Pointwise evaluation of `projBreve`. -/
@[simp] theorem projBreve_apply (u : PodBasis n) (l m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projBreve u l m x =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < m), ⟪x, u k⟫_ℝ • u k :=
  basisSetProj_apply u _ x

/-- Null-space / tail projection `P̄` onto `{u k | m ≤ k < n}`. -/
@[expose] noncomputable def projBar (u : PodBasis n) (m : ℕ) : PodOp n :=
  basisSetProj u (Finset.univ.filter fun k : Fin n ↦ m ≤ (k : ℕ))

/-- Unfolds `projBar` as `basisSetProj` on `{k : Fin n | m ≤ k}`. -/
theorem projBar_def (u : PodBasis n) (m : ℕ) :
    projBar u m = basisSetProj u (Finset.univ.filter fun k : Fin n ↦ m ≤ (k : ℕ)) := rfl

/-- Pointwise evaluation of `projBar`. -/
@[simp] theorem projBar_apply (u : PodBasis n) (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projBar u m x =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ (k : ℕ)), ⟪x, u k⟫_ℝ • u k :=
  basisSetProj_apply u _ x

/-- Orthogonal complement projection `P̃⊥ = I - P̃` onto the orthogonal complement of the
reduced basis space. -/
@[expose] noncomputable def projOrth (u : PodBasis n) (l : ℕ) : PodOp n :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - projTilde u l

/-- Unfolds `projOrth u l` as `I - projTilde u l`. -/
theorem projOrth_def (u : PodBasis n) (l : ℕ) :
    projOrth u l = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - projTilde u l := rfl

/-- Pointwise evaluation of `projOrth u l`. -/
@[simp] theorem projOrth_apply (u : PodBasis n) (l : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projOrth u l x = x - projTilde u l x := rfl

private theorem projOrth_eq_basisSetProj (u : PodBasis n) (l : ℕ) :
    projOrth u l = basisSetProj u (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ)) := by
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < l)
      (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ)) := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
  have hunion : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < l) ∪
      (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ)) = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsum := basisSetProj_union_of_disjoint u hdisj
  rw [hunion, basisSetProj_univ] at hsum
  rw [projOrth_def, projTilde_def, hsum]; abel

/-- Identification of `projTilde u l` with `ReducedOrder.podProjectCLM` when `l ≤ n`. -/
theorem projTilde_eq_podProjectCLM (u : PodBasis n) {l : ℕ} (hl : l ≤ n) :
    projTilde u l = ReducedOrder.podProjectCLM (fun k : Fin l ↦ u (Fin.castLE hl k)) := by
  rw [projTilde_def, basisSetProj, ReducedOrder.podProjectCLM_def]
  have himg : (Finset.univ : Finset (Fin l)).image (Fin.castLEEmb hl) =
      Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < l) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.coe_castLEEmb, Finset.mem_filter]
    exact ⟨by rintro ⟨j, rfl⟩; exact j.2, fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ (Fin.castLEEmb hl).injective h)]
  rfl

/-- Resolution of the identity: `P̃ + P̆ + P̄ = I` for `l ≤ m`. -/
theorem projTilde_add_projBreve_add_projBar (u : PodBasis n) {l m : ℕ} (hlm : l ≤ m) :
    projTilde u l + projBreve u l m + projBar u m =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hd1 : Disjoint (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < l)
      (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < m) := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
  have hd2 : Disjoint ((Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < l) ∪
      (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < m))
      (Finset.univ.filter fun k : Fin n ↦ m ≤ (k : ℕ)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
  have hunion : ((Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < l) ∪
      (Finset.univ.filter fun k : Fin n ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < m)) ∪
      (Finset.univ.filter fun k : Fin n ↦ m ≤ (k : ℕ)) = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [projTilde_def, projBreve_def, projBar_def, ← basisSetProj_union_of_disjoint u hd1,
    ← basisSetProj_union_of_disjoint u hd2, hunion, basisSetProj_univ]

/-- Decomposition `P̃⊥ = P̆ + P̄` for `l ≤ m`. -/
theorem projOrth_eq_projBreve_add_projBar (u : PodBasis n) {l m : ℕ} (hlm : l ≤ m) :
    projOrth u l = projBreve u l m + projBar u m := by
  have h := projTilde_add_projBreve_add_projBar u hlm
  rw [add_assoc] at h
  rw [projOrth_def, ← h, add_sub_cancel_left]
/-- Operator norm upper bound `‖P̃‖ ≤ 1`. -/
theorem norm_projTilde_le_one (u : PodBasis n) (l : ℕ) : ‖projTilde u l‖ ≤ 1 :=
  norm_basisSetProj_le_one u _
/-- Operator norm upper bound `‖P̆‖ ≤ 1`. -/
theorem norm_projBreve_le_one (u : PodBasis n) (l m : ℕ) : ‖projBreve u l m‖ ≤ 1 :=
  norm_basisSetProj_le_one u _
/-- Operator norm upper bound `‖P̄‖ ≤ 1`. -/
theorem norm_projBar_le_one (u : PodBasis n) (m : ℕ) : ‖projBar u m‖ ≤ 1 :=
  norm_basisSetProj_le_one u _
/-- Operator norm upper bound `‖P̃⊥‖ ≤ 1`. -/
theorem norm_projOrth_le_one (u : PodBasis n) (l : ℕ) : ‖projOrth u l‖ ≤ 1 := by
  rw [projOrth_eq_basisSetProj]; exact norm_basisSetProj_le_one u _
/-- Exact operator norm `‖P̃‖ = 1` whenever `0 < l ≤ n`. -/
theorem norm_projTilde_eq_one (u : PodBasis n) {l : ℕ} (hl0 : 0 < l) (hln : l ≤ n) :
    ‖projTilde u l‖ = 1 :=
  norm_basisSetProj_eq_one u ⟨⟨0, lt_of_lt_of_le hl0 hln⟩, by simp [hl0]⟩
/-- Exact operator norm `‖P̆‖ = 1` whenever `l < m ≤ n`. -/
theorem norm_projBreve_eq_one (u : PodBasis n) {l m : ℕ} (hlm : l < m) (hmn : m ≤ n) :
    ‖projBreve u l m‖ = 1 :=
  norm_basisSetProj_eq_one u ⟨⟨l, lt_of_lt_of_le hlm hmn⟩, by simp [hlm]⟩
/-- Exact operator norm `‖P̄‖ = 1` whenever `m < n`. -/
theorem norm_projBar_eq_one (u : PodBasis n) {m : ℕ} (hmn : m < n) : ‖projBar u m‖ = 1 :=
  norm_basisSetProj_eq_one u ⟨⟨m, hmn⟩, by simp⟩
/-- Idempotence `P̃ ∘L P̃ = P̃`. -/
theorem projTilde_comp_self (u : PodBasis n) (l : ℕ) :
    projTilde u l ∘L projTilde u l = projTilde u l := basisSetProj_comp_self u _
/-- Idempotence `P̃⊥ ∘L P̃⊥ = P̃⊥`. -/
theorem projOrth_comp_self (u : PodBasis n) (l : ℕ) :
    projOrth u l ∘L projOrth u l = projOrth u l := by
  rw [projOrth_eq_basisSetProj]; exact basisSetProj_comp_self u _
/-- Self-adjointness of `projTilde u l`. -/
theorem inner_projTilde_left (u : PodBasis n) (l : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪projTilde u l x, y⟫_ℝ = ⟪x, projTilde u l y⟫_ℝ := inner_basisSetProj_left u _ x y
/-- Self-adjointness of `projOrth u l`. -/
theorem inner_projOrth_left (u : PodBasis n) (l : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪projOrth u l x, y⟫_ℝ = ⟪x, projOrth u l y⟫_ℝ := by
  rw [projOrth_eq_basisSetProj]; exact inner_basisSetProj_left u _ x y
/-- Mutual orthogonality `P̃⊥ ∘L P̃ = 0`. -/
theorem projOrth_comp_projTilde (u : PodBasis n) (l : ℕ) :
    projOrth u l ∘L projTilde u l = 0 := by
  rw [projOrth_eq_basisSetProj, projTilde_def]
  refine basisSetProj_comp_of_disjoint u ?_
  rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
/-- Mutual orthogonality `P̃ ∘L P̃⊥ = 0`. -/
theorem projTilde_comp_projOrth (u : PodBasis n) (l : ℕ) :
    projTilde u l ∘L projOrth u l = 0 := by
  rw [projOrth_eq_basisSetProj, projTilde_def]
  refine basisSetProj_comp_of_disjoint u ?_
  rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
/-- Mutual orthogonality `P̄ ∘L P̃ = 0` for `l ≤ m`. -/
theorem projBar_comp_projTilde (u : PodBasis n) {l m : ℕ} (hlm : l ≤ m) :
    projBar u m ∘L projTilde u l = 0 := by
  rw [projBar_def, projTilde_def]
  refine basisSetProj_comp_of_disjoint u ?_
  rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
/-- Mutual orthogonality `P̄ ∘L P̆ = 0`. -/
theorem projBar_comp_projBreve (u : PodBasis n) (l m : ℕ) :
    projBar u m ∘L projBreve u l m = 0 := by
  rw [projBar_def, projBreve_def]
  refine basisSetProj_comp_of_disjoint u ?_
  rw [Finset.disjoint_filter]; intro k _ h1 h2; omega

end PartitionedProjections

/-! ### SVD snapshot expansion and projection truncation bounds -/

section SnapshotSvd

variable {n m : ℕ}

/-- The `i`-th column of `Y : Matrix (Fin n) (Fin m) ℝ` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def matrixCol (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Y.col i)

/-- Unfolds `matrixCol Y i`. -/
theorem matrixCol_def (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    matrixCol Y i = WithLp.toLp 2 (Y.col i) := rfl

/-- Coordinate evaluation of `matrixCol Y i`. -/
@[simp] theorem matrixCol_apply (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    (matrixCol Y i).ofLp j = Y j i := rfl

/-- The `k`-th singular value of a snapshot matrix `Y : Matrix (Fin n) (Fin m) ℝ`. -/
@[expose] noncomputable def singularValue (Y : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : ℝ :=
  Y.toEuclideanLin.singularValues k

/-- Unfolds `singularValue Y k`. -/
theorem singularValue_def (Y : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    singularValue Y k = Y.toEuclideanLin.singularValues k := rfl

/-- Nonnegativity of `singularValue Y k`. -/
theorem singularValue_nonneg (Y : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : 0 ≤ singularValue Y k :=
  Y.toEuclideanLin.singularValues_nonneg k

/-- Nonincreasing ordering of `singularValue Y`. -/
theorem singularValue_antitone (Y : Matrix (Fin n) (Fin m) ℝ) : Antitone (singularValue Y) :=
  Y.toEuclideanLin.singularValues_antitone

private theorem singularValue_of_le_rows (Y : Matrix (Fin n) (Fin m) ℝ) {k : ℕ} (hk : n ≤ k) :
    singularValue Y k = 0 := by
  apply Y.toEuclideanLin.singularValues_of_finrank_le_right
  simpa [finrank_euclideanSpace_fin] using hk

private theorem singularValue_eq_zero_of_rank_le (Y : Matrix (Fin n) (Fin m) ℝ) {k : ℕ}
    (hk : Y.rank ≤ k) : singularValue Y k = 0 := by
  rw [singularValue_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact hk

/-- The `k`-th right singular vector of `Y` in `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def rightSingularVec (Y : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) :
    EuclideanSpace ℝ (Fin m) :=
  Y.toEuclideanLin.rightSingularBasis (Fin.cast finrank_euclideanSpace_fin.symm k)

/-- Unfolds `rightSingularVec Y k`. -/
theorem rightSingularVec_def (Y : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) :
    rightSingularVec Y k =
      Y.toEuclideanLin.rightSingularBasis (Fin.cast finrank_euclideanSpace_fin.symm k) := rfl

private theorem orthonormal_rightSingularVec (Y : Matrix (Fin n) (Fin m) ℝ) :
    Orthonormal ℝ (rightSingularVec Y) :=
  Y.toEuclideanLin.rightSingularBasis.orthonormal.comp _ (Fin.cast_injective _)

private theorem sum_sq_rightSingularVec_coord_le (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m)
    (S : Finset (Fin m)) : ∑ k ∈ S, (rightSingularVec Y k).ofLp i ^ 2 ≤ 1 := by
  have hinner (k : Fin m) :
      ⟪rightSingularVec Y k, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        (rightSingularVec Y k).ofLp i := by simp [EuclideanSpace.inner_single_right]
  calc ∑ k ∈ S, (rightSingularVec Y k).ofLp i ^ 2
      ≤ ∑ k : Fin m, (rightSingularVec Y k).ofLp i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
    _ = ∑ k : Fin m, ‖⟪rightSingularVec Y k, EuclideanSpace.single i (1 : ℝ)⟫_ℝ‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hinner k, Real.norm_eq_abs, sq_abs]
    _ ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 :=
        (orthonormal_rightSingularVec Y).sum_inner_products_le _
    _ = 1 := by simp

/-- The `k`-th left singular vector of `Y` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def leftSingularVec (Y : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  Y.toEuclideanLin.leftSingularVector (Fin.cast finrank_euclideanSpace_fin.symm k)

/-- Unfolds `leftSingularVec Y k`. -/
theorem leftSingularVec_def (Y : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) :
    leftSingularVec Y k =
      Y.toEuclideanLin.leftSingularVector (Fin.cast finrank_euclideanSpace_fin.symm k) := rfl

private theorem inner_leftSingularVec (Y : Matrix (Fin n) (Fin m) ℝ) (j k : Fin m) :
    ⟪leftSingularVec Y j, leftSingularVec Y k⟫_ℝ =
      if j = k ∧ singularValue Y j ≠ 0 then 1 else 0 := by
  rw [leftSingularVec_def, leftSingularVec_def, LinearMap.inner_leftSingularVector]
  simp only [singularValue_def, Fin.cast_inj]; rfl

private theorem norm_leftSingularVec_le_one (Y : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) :
    ‖leftSingularVec Y k‖ ≤ 1 :=
  Y.toEuclideanLin.norm_leftSingularVector_le_one _

private lemma toEuclideanLin_single (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    Y.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) = matrixCol Y i := by
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single, matrixCol_apply]

/-- Elementwise dyadic SVD expansion of each column `matrixCol Y i` over `Fin m`. -/
theorem matrixCol_eq_sum_singularValue (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    matrixCol Y i =
      ∑ k : Fin m,
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k := by
  rw [← toEuclideanLin_single, Y.toEuclideanLin.apply_eq_sum_singularValues_smul,
    ← Equiv.sum_comp (finCongr finrank_euclideanSpace_fin.symm)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      ⟪Y.toEuclideanLin.rightSingularBasis (finCongr finrank_euclideanSpace_fin.symm k),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ = (rightSingularVec Y k).ofLp i := by
    simp [rightSingularVec_def, finCongr_apply, EuclideanSpace.inner_single_right]
  rw [hinner]
  simp only [finCongr_apply, singularValue_def, leftSingularVec_def, Fin.val_cast,
    RCLike.ofReal_real_eq_id, id_eq, smul_smul]

/-- Rank-truncated dyadic SVD expansion of each column `matrixCol Y i`. -/
theorem matrixCol_eq_sum_singularValue_lt_rank (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    matrixCol Y i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < Y.rank),
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k := by
  rw [matrixCol_eq_sum_singularValue, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun k : Fin m ↦ (k : ℕ) < Y.rank)]
  suffices hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ (k : ℕ) < Y.rank),
      (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
  rw [singularValue_eq_zero_of_rank_le Y hk, zero_mul, zero_smul]

/-- Norm bound for a partial dyadic sum over any subset `S : Finset (Fin m)` whose singular
values are bounded above by `C ≥ 0`. -/
theorem norm_sum_dyadic_le (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (S : Finset (Fin m))
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ k ∈ S, singularValue Y k ≤ C) :
    ‖∑ k ∈ S, (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k‖ ≤ C := by
  let a : Fin m → ℝ := fun k ↦ singularValue Y k * (rightSingularVec Y k).ofLp i
  have hnorm_sq :
      ‖∑ k ∈ S, a k • leftSingularVec Y k‖ ^ 2 = ∑ k ∈ S, ‖a k • leftSingularVec Y k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq]
    · intro k _ hkj
      rw [real_inner_smul_left, real_inner_smul_right, inner_leftSingularVec,
        ite_eq_right_iff.mpr (by tauto)]; ring
    · intro hjS; exact absurd hj hjS
  have hbound : ‖∑ k ∈ S, a k • leftSingularVec Y k‖ ^ 2 ≤ C ^ 2 := by
    calc ‖∑ k ∈ S, a k • leftSingularVec Y k‖ ^ 2
        = ∑ k ∈ S, ‖a k • leftSingularVec Y k‖ ^ 2 := hnorm_sq
      _ ≤ ∑ k ∈ S, a k ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hu1 : ‖leftSingularVec Y k‖ ^ 2 ≤ 1 := by
            nlinarith [norm_leftSingularVec_le_one Y k, norm_nonneg (leftSingularVec Y k)]
          nlinarith [sq_nonneg (a k)]
      _ ≤ ∑ k ∈ S, C ^ 2 * (rightSingularVec Y k).ofLp i ^ 2 := Finset.sum_le_sum fun k hk ↦ by
          dsimp only [a]; rw [mul_pow]
          have hσ : singularValue Y k ^ 2 ≤ C ^ 2 := by
            nlinarith [hS k hk, singularValue_nonneg Y k]
          nlinarith [sq_nonneg ((rightSingularVec Y k).ofLp i)]
      _ = C ^ 2 * ∑ k ∈ S, (rightSingularVec Y k).ofLp i ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ C ^ 2 * 1 := by nlinarith [sum_sq_rightSingularVec_coord_le Y i S, sq_nonneg C]
      _ = C ^ 2 := mul_one _
  nlinarith [norm_nonneg (∑ k ∈ S, a k • leftSingularVec Y k)]

/-- Predicate asserting that an orthonormal basis `u` of `EuclideanSpace ℝ (Fin n)` extends all
nonzero left singular vectors of `Y : Matrix (Fin n) (Fin m) ℝ`. -/
@[expose] def IsPodBasisOf (Y : Matrix (Fin n) (Fin m) ℝ) (u : PodBasis n) : Prop :=
  ∀ (k : Fin m) (j : Fin n), (k : ℕ) = (j : ℕ) → singularValue Y k ≠ 0 →
    u j = leftSingularVec Y k

/-- Unfolds `IsPodBasisOf Y u`. -/
theorem isPodBasisOf_def (Y : Matrix (Fin n) (Fin m) ℝ) (u : PodBasis n) :
    IsPodBasisOf Y u ↔ ∀ (k : Fin m) (j : Fin n), (k : ℕ) = (j : ℕ) →
      singularValue Y k ≠ 0 → u j = leftSingularVec Y k := Iff.rfl

/-- Simplification lemma for `IsPodBasisOf Y u`. -/
@[simp] theorem isPodBasisOf_iff (Y : Matrix (Fin n) (Fin m) ℝ) (u : PodBasis n) :
    IsPodBasisOf Y u ↔ ∀ (k : Fin m) (j : Fin n), (k : ℕ) = (j : ℕ) →
      singularValue Y k ≠ 0 → u j = leftSingularVec Y k := Iff.rfl

/-- Every snapshot matrix `Y` admits an orthonormal POD basis extending its nonzero left
singular vectors. -/
theorem exists_isPodBasisOf (Y : Matrix (Fin n) (Fin m) ℝ) :
    ∃ u : PodBasis n, IsPodBasisOf Y u := by
  obtain ⟨w, hw⟩ := Y.toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector
  refine ⟨w.reindex (finCongr finrank_euclideanSpace_fin), fun k j hkj hσ ↦ ?_⟩
  simp only [OrthonormalBasis.reindex_apply, finCongr_symm, finCongr_apply]
  exact hw (Fin.cast finrank_euclideanSpace_fin.symm k)
    (Fin.cast finrank_euclideanSpace_fin.symm j) (by simpa using hkj)
    (by simpa [singularValue_def] using hσ)

/-- Scaling `u j` by `singularValue Y k` matches scaling `leftSingularVec Y k`. -/
theorem singularValue_smul_basis_eq_leftSingularVec {Y : Matrix (Fin n) (Fin m) ℝ}
    {u : PodBasis n} (hu : IsPodBasisOf Y u) {k : Fin m} {j : Fin n} (hkj : (k : ℕ) = (j : ℕ)) :
    singularValue Y k • u j = singularValue Y k • leftSingularVec Y k := by
  by_cases hσ : singularValue Y k = 0
  · simp [hσ]
  · rw [hu k j hkj hσ]

private lemma basisSetProj_dyadic_term {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (S : Finset (Fin n)) (i k : Fin m) :
    basisSetProj u S
      ((singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k) =
      if ∃ hk : (k : ℕ) < n, ⟨k.1, hk⟩ ∈ S then
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k
      else 0 := by
  by_cases hkn : (k : ℕ) < n
  · have hterm : (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k =
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • u ⟨k.1, hkn⟩ := by
      rw [mul_comm, mul_smul, mul_smul, singularValue_smul_basis_eq_leftSingularVec hu rfl]
    rw [hterm, map_smul]
    by_cases hkS : (⟨k.1, hkn⟩ : Fin n) ∈ S
    · rw [basisSetProj_basis_of_mem u hkS]; symm
      exact ite_eq_left_iff.mpr fun hp ↦ absurd ⟨hkn, hkS⟩ hp
    · rw [basisSetProj_basis_of_notMem u hkS, smul_zero]; symm
      exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h hkS
  · simp [singularValue_of_le_rows Y (le_of_not_gt hkn), hkn]

private lemma basisSetProj_natPred_matrixCol {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (P : ℕ → Prop) [DecidablePred P] (i : Fin m) :
    basisSetProj u (Finset.univ.filter fun k : Fin n ↦ P k.1) (matrixCol Y i) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ P k.1),
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k := by
  rw [matrixCol_eq_sum_singularValue, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [basisSetProj_dyadic_term hu]
  by_cases hP : P k.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h, ite_eq_left_iff.mpr ?_]
    intro hp
    by_cases hkn : (k : ℕ) < n
    · exact absurd ⟨hkn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩ hp
    · simp [singularValue_of_le_rows Y (le_of_not_gt hkn)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP, ite_eq_right_iff.mpr ?_]
    rintro ⟨_, h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact absurd h hP

/-- Snapshot `l`-term truncation error bound `‖y_i - ∑_{k < l} σ_k v_{ik} u_k‖ ≤ σ_l`. -/
theorem norm_matrixCol_sub_truncation_le {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) {l : ℕ} (hl : l ≤ n) (i : Fin m) :
    ‖matrixCol Y i -
      ∑ k ∈ (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < l).attach,
        (singularValue Y k.1 * (rightSingularVec Y k.1).ofLp i) •
          u ⟨k.1.1, lt_of_lt_of_le (Finset.mem_filter.mp k.2).2 hl⟩‖ ≤ singularValue Y l := by
  have htrunc :
      ∑ k ∈ (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < l).attach,
        (singularValue Y k.1 * (rightSingularVec Y k.1).ofLp i) •
          u ⟨k.1.1, lt_of_lt_of_le (Finset.mem_filter.mp k.2).2 hl⟩ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < l),
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k := by
    rw [← Finset.sum_attach (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < l)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_comm, mul_smul, mul_smul, singularValue_smul_basis_eq_leftSingularVec hu rfl]
  rw [htrunc, matrixCol_eq_sum_singularValue, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun k : Fin m ↦ (k : ℕ) < l), add_sub_cancel_left]
  refine norm_sum_dyadic_le Y i _ (singularValue_nonneg Y l) fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
  exact singularValue_antitone Y hk

/-- Exact dyadic expansion of `projTilde u l (matrixCol Y i)`. -/
theorem projTilde_matrixCol {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (l : ℕ) (i : Fin m) :
    projTilde u l (matrixCol Y i) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < l),
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k :=
  basisSetProj_natPred_matrixCol hu (fun k ↦ k < l) i

/-- Exact dyadic expansion of `projBreve u l m' (matrixCol Y i)`. -/
theorem projBreve_matrixCol {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (l m' : ℕ) (i : Fin m) :
    projBreve u l m' (matrixCol Y i) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ l ≤ (k : ℕ) ∧ (k : ℕ) < m'),
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k :=
  basisSetProj_natPred_matrixCol hu (fun k ↦ l ≤ k ∧ k < m') i

/-- Null-space projection `projBar u m` annihilates every snapshot column `matrixCol Y i`. -/
theorem projBar_matrixCol {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (i : Fin m) : projBar u m (matrixCol Y i) = 0 := by
  rw [projBar_def, basisSetProj_natPred_matrixCol hu (fun k ↦ m ≤ k) i]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hge := (Finset.mem_filter.mp hk).2
  omega

/-- Exact dyadic expansion of `projOrth u l (matrixCol Y i)`. -/
theorem projOrth_matrixCol {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (l : ℕ) (i : Fin m) :
    projOrth u l (matrixCol Y i) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ l ≤ (k : ℕ)),
        (singularValue Y k * (rightSingularVec Y k).ofLp i) • leftSingularVec Y k := by
  rw [projOrth_apply, projTilde_matrixCol hu l i, matrixCol_eq_sum_singularValue,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ (k : ℕ) < l),
    add_sub_cancel_left]
  congr 1; ext k; simp [not_lt]

/-- Reduced-basis projection bound `‖P̃ y_i‖ ≤ σ_0` on snapshot columns. -/
theorem norm_projTilde_matrixCol_le {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (l : ℕ) (i : Fin m) :
    ‖projTilde u l (matrixCol Y i)‖ ≤ singularValue Y 0 := by
  rw [projTilde_matrixCol hu l i]
  exact norm_sum_dyadic_le Y i _ (singularValue_nonneg Y 0) fun k _ ↦
    singularValue_antitone Y (Nat.zero_le _)

/-- Truncated active-mode projection bound `‖P̆ y_i‖ ≤ σ_l` on snapshot columns. -/
theorem norm_projBreve_matrixCol_le {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (l m' : ℕ) (i : Fin m) :
    ‖projBreve u l m' (matrixCol Y i)‖ ≤ singularValue Y l := by
  rw [projBreve_matrixCol hu l m' i]
  refine norm_sum_dyadic_le Y i _ (singularValue_nonneg Y l) fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact singularValue_antitone Y hk.1

/-- Null-space projection norm `‖P̄ y_i‖ = 0` on snapshot columns. -/
theorem norm_projBar_matrixCol_eq_zero {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (i : Fin m) : ‖projBar u m (matrixCol Y i)‖ = 0 := by
  rw [projBar_matrixCol hu i, norm_zero]

/-- Equality `‖P̃⊥ y_i‖ = ‖P̆ y_i‖` on snapshot columns when `l ≤ m`. -/
theorem norm_projOrth_matrixCol_eq_norm_projBreve {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) {l : ℕ} (hlm : l ≤ m) (i : Fin m) :
    ‖projOrth u l (matrixCol Y i)‖ = ‖projBreve u l m (matrixCol Y i)‖ := by
  have h := congrFun (congrArg DFunLike.coe (projOrth_eq_projBreve_add_projBar u hlm))
    (matrixCol Y i)
  simp only [add_apply, projBar_matrixCol hu i, add_zero] at h
  rw [h]

/-- Orthogonal complement projection bound `‖P̃⊥ y_i‖ ≤ σ_l` on snapshot columns. -/
theorem norm_projOrth_matrixCol_le {Y : Matrix (Fin n) (Fin m) ℝ} {u : PodBasis n}
    (hu : IsPodBasisOf Y u) (l : ℕ) (i : Fin m) :
    ‖projOrth u l (matrixCol Y i)‖ ≤ singularValue Y l := by
  rw [projOrth_matrixCol hu l i]
  refine norm_sum_dyadic_le Y i _ (singularValue_nonneg Y l) fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact singularValue_antitone Y hk

end SnapshotSvd

/-! ### Combined solution and time-derivative snapshot matrix `Z = [Y | F]` -/

section CombinedSnapshots

variable {n m : ℕ}

/-- Horizontal concatenation `Z = [Y | F] : Matrix (Fin n) (Fin (m + m)) ℝ` of solution
snapshots `Y` and time-derivative snapshots `F`. -/
@[expose] def combinedSnapshots (Y F : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (m + m)) ℝ :=
  Matrix.of fun r c ↦ if h : c.val < m then Y r ⟨c.val, h⟩ else F r ⟨c.val - m, by omega⟩

/-- Unfolds `combinedSnapshots Y F`. -/
theorem combinedSnapshots_def (Y F : Matrix (Fin n) (Fin m) ℝ) :
    combinedSnapshots Y F =
      Matrix.of fun r c ↦ if h : c.val < m then Y r ⟨c.val, h⟩ else F r ⟨c.val - m, by omega⟩ :=
  rfl

/-- Entrywise evaluation of `combinedSnapshots Y F` on the first `m` columns. -/
@[simp] theorem combinedSnapshots_apply_castAdd
    (Y F : Matrix (Fin n) (Fin m) ℝ) (r : Fin n) (i : Fin m) :
    combinedSnapshots Y F r (Fin.castAdd m i) = Y r i := by simp [combinedSnapshots_def]

/-- Entrywise evaluation of `combinedSnapshots Y F` on the last `m` columns (`i.addNat m`). -/
@[simp] theorem combinedSnapshots_apply_addNat
    (Y F : Matrix (Fin n) (Fin m) ℝ) (r : Fin n) (i : Fin m) :
    combinedSnapshots Y F r (i.addNat m) = F r i := by
  rw [combinedSnapshots_def, Matrix.of_apply]; simp

/-- The `i`-th column of `combinedSnapshots Y F` equals `matrixCol Y i`. -/
theorem matrixCol_combinedSnapshots_castAdd (Y F : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    matrixCol (combinedSnapshots Y F) (Fin.castAdd m i) = matrixCol Y i := by ext r; simp

/-- The `(m + i)`-th column of `combinedSnapshots Y F` equals `matrixCol F i`. -/
theorem matrixCol_combinedSnapshots_natAdd (Y F : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    matrixCol (combinedSnapshots Y F) (Fin.natAdd m i) = matrixCol F i := by ext r; simp

/-- Orthogonal complement projection bound `‖(P̃^Z)⊥ y_i‖ ≤ σ^Z_l` for solution snapshots
in `Z`. -/
theorem norm_projOrth_combinedSnapshots_left_le {Y F : Matrix (Fin n) (Fin m) ℝ} {uZ : PodBasis n}
    (huZ : IsPodBasisOf (combinedSnapshots Y F) uZ) (l : ℕ) (i : Fin m) :
    ‖projOrth uZ l (matrixCol Y i)‖ ≤ singularValue (combinedSnapshots Y F) l := by
  rw [← matrixCol_combinedSnapshots_castAdd Y F i]
  exact norm_projOrth_matrixCol_le huZ l (Fin.castAdd m i)

/-- Orthogonal complement projection bound `‖(P̃^Z)⊥ f_i‖ ≤ σ^Z_l` for derivative snapshots in
`Z`. -/
theorem norm_projOrth_combinedSnapshots_right_le {Y F : Matrix (Fin n) (Fin m) ℝ}
    {uZ : PodBasis n} (huZ : IsPodBasisOf (combinedSnapshots Y F) uZ) (l : ℕ) (i : Fin m) :
    ‖projOrth uZ l (matrixCol F i)‖ ≤ singularValue (combinedSnapshots Y F) l := by
  rw [← matrixCol_combinedSnapshots_natAdd Y F i]
  exact norm_projOrth_matrixCol_le huZ l (Fin.natAdd m i)

end CombinedSnapshots

end Papers.arxiv_1501_02004
