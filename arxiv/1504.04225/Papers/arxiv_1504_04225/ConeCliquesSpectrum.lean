module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifang Liu, Jie Xue, and Litao Guo,
   "On the second largest distance eigenvalue of a graph", arXiv:1504.04225v1,
   https://arxiv.org/abs/1504.04225v1. Original paper copyright (c) 2015 Ruifang Liu, Jie Xue,
   and Litao Guo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1504_04225.Defs

/-!
# Distance Characteristic Polynomial and Spectral Determination of $K_n^{n_1,\ldots,n_k}$

Computes the distance characteristic polynomial of the cone-of-cliques graph
$K_n^{n_1,\ldots,n_k}$ (`Papers.arxiv_1504_04225.coneCliquesGraph`), determines the exact
multiplicity of the eigenvalue `-1`, and proves that no two non-isomorphic graphs in the family
$\mathbb{K}_n^{n_1,\ldots,n_k}$ are distance-cospectral.

The proof of non-cospectrality uses the exact `(X + 1)`-shift recurrence on the quotient
polynomial `Papers.arxiv_1504_04225.coneCliquesQuotientPoly`: substituting `Y = X + 1` (i.e.
evaluating at `X - 1`) expresses each coefficient `k + 1 - i` linearly in terms of the elementary
symmetric polynomials `esymm i` and `esymm (i - 1)`, recovering the multiset of clique orders via
Vieta's formula.

## Main declarations

- **Quotient polynomial & characteristic polynomial**:
  `coneCliquesQuotientPoly`, `coneCliquesQuotientPoly_def`, `coneCliquesQuotientPoly_map`,
  `eval_coneCliquesQuotientPoly`, `distCharpoly_coneCliquesGraph`,
  `eval_distCharpoly_coneCliquesGraph_eq_div`.
- **Multiplicity of `-1`**: `eval_neg_one_coneCliquesQuotientPoly`,
  `rootMultiplicity_neg_one_distCharpoly_coneCliquesGraph`.
- **Shift recurrence & spectral determination**:
  `coneCliquesQuotientPoly_comp_X_sub_one_coeff`, `esymm_eq_of_coneCliquesQuotientPoly_eq`,
  `multiset_ofFn_eq_of_coneCliquesQuotientPoly_eq`, `iso_of_areDistCospectral_coneCliquesGraph`,
  `not_areDistCospectral_of_not_iso_inConeCliquesFamily`.

## Source correspondence

Corresponds to `arXiv:1504.04225v1`, Section 3:
- Lemma 3.4: `coneCliquesQuotientPoly`, `distCharpoly_coneCliquesGraph`,
  `eval_distCharpoly_coneCliquesGraph_eq_div`, `eval_neg_one_coneCliquesQuotientPoly`,
  `rootMultiplicity_neg_one_distCharpoly_coneCliquesGraph`.
- Theorem 3.5: `coneCliquesQuotientPoly_comp_X_sub_one_coeff`,
  `esymm_eq_of_coneCliquesQuotientPoly_eq`, `multiset_ofFn_eq_of_coneCliquesQuotientPoly_eq`,
  `iso_of_areDistCospectral_coneCliquesGraph`,
  `not_areDistCospectral_of_not_iso_inConeCliquesFamily`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1504_04225

open SimpleGraph

/-! ### 1. Quotient Polynomial and Multiplicity of `-1` (Lemma 3.4) -/

section QuotientPoly

/-- The degree-`(k + 1)` quotient factor
`X * ∏ i, (X + ns i + 1) - (2 * X + 1) * ∑ i, ns i * ∏_{j ≠ i} (X + ns j + 1)`
of the distance characteristic polynomial of `coneCliquesGraph ns`. -/
noncomputable def coneCliquesQuotientPoly {k : ℕ} (ns : Fin k → ℕ) (R : Type*) [CommRing R] :
    R[X] :=
  Polynomial.X * (∏ i : Fin k, (Polynomial.X + (ns i : R[X]) + 1)) -
    (2 * Polynomial.X + 1) *
      ∑ i : Fin k, (ns i : R[X]) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X + (ns j : R[X]) + 1)

theorem coneCliquesQuotientPoly_def {k : ℕ} (ns : Fin k → ℕ) (R : Type*) [CommRing R] :
    coneCliquesQuotientPoly ns R =
      Polynomial.X * (∏ i : Fin k, (Polynomial.X + (ns i : R[X]) + 1)) -
        (2 * Polynomial.X + 1) *
          ∑ i : Fin k, (ns i : R[X]) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + (ns j : R[X]) + 1) := rfl

@[simp, grind =]
theorem coneCliquesQuotientPoly_map {k : ℕ} (ns : Fin k → ℕ) {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) :
    (coneCliquesQuotientPoly ns R).map f = coneCliquesQuotientPoly ns S := by
  simp [coneCliquesQuotientPoly_def, Polynomial.map_prod, Polynomial.map_sum]

/-- Evaluation of `coneCliquesQuotientPoly ns R` at a scalar `x : R`. -/
theorem eval_coneCliquesQuotientPoly {k : ℕ} (ns : Fin k → ℕ) (R : Type*) [CommRing R] (x : R) :
    (coneCliquesQuotientPoly ns R).eval x =
      x * (∏ i : Fin k, (x + (ns i : R) + 1)) -
        (2 * x + 1) *
          ∑ i : Fin k, (ns i : R) * ∏ j ∈ Finset.univ.erase i, (x + (ns j : R) + 1) := by
  rw [coneCliquesQuotientPoly_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_prod, Polynomial.eval_natCast]
  congr 2
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- Evaluating `coneCliquesQuotientPoly ns R` at `-1` yields `(k - 1) * ∏ i, ns i`. -/
theorem eval_neg_one_coneCliquesQuotientPoly {k : ℕ} (ns : Fin k → ℕ) (R : Type*) [CommRing R] :
    (coneCliquesQuotientPoly ns R).eval (-1) = ((k : R) - 1) * ∏ i : Fin k, (ns i : R) := by
  rw [eval_coneCliquesQuotientPoly]
  have hprod : (∏ i : Fin k, ((-1 : R) + (ns i : R) + 1)) = ∏ i : Fin k, (ns i : R) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  have hsum :
      (∑ i : Fin k, (ns i : R) * ∏ j ∈ Finset.univ.erase i, ((-1 : R) + (ns j : R) + 1)) =
        (k : R) * ∏ j : Fin k, (ns j : R) := by
    calc
      (∑ i : Fin k, (ns i : R) * ∏ j ∈ Finset.univ.erase i, ((-1 : R) + (ns j : R) + 1))
          = ∑ i : Fin k, (ns i : R) * ∏ j ∈ Finset.univ.erase i, (ns j : R) := by
              refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
              exact Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = ∑ _i : Fin k, ∏ j : Fin k, (ns j : R) :=
            Finset.sum_congr rfl fun i _ ↦
              Finset.mul_prod_erase Finset.univ (fun j ↦ (ns j : R)) (Finset.mem_univ i)
      _ = (k : R) * ∏ j : Fin k, (ns j : R) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hprod, hsum]
  ring

end QuotientPoly

/-! ### 2. Distance Characteristic Polynomial of `coneCliquesGraph` (Lemma 3.4) -/

section DistCharpoly

private def finSuccArrowEquiv (k : ℕ) : Unit ⊕ (Fin k ⊕ Unit) ≃ Fin (k + 1) ⊕ Unit where
  toFun
  | .inl () => .inl 0
  | .inr (.inl i) => .inl i.succ
  | .inr (.inr ()) => .inr ()
  invFun
  | .inl i => Fin.cases (.inl ()) (fun j ↦ .inr (.inl j)) i
  | .inr () => .inr (.inr ())
  left_inv x := by rcases x with _ | (i | _) <;> simp
  right_inv x := by
    rcases x with i | _
    · refine Fin.cases ?_ ?_ i <;> simp
    · simp

private lemma prod_erase_zero_finSucc {A : Type*} [CommMonoid A] {k : ℕ} (d : Fin (k + 1) → A) :
    ∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), d j = ∏ j : Fin k, d j.succ := by
  symm
  refine Finset.prod_bij (fun (j : Fin k) _ ↦ j.succ)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hy).1
  exact ⟨j, Finset.mem_univ j, rfl⟩

private lemma prod_erase_succ_finSucc {A : Type*} [CommMonoid A] {k : ℕ}
    (d : Fin (k + 1) → A) (m : Fin k) :
    ∏ j ∈ Finset.univ.erase m.succ, d j = d 0 * ∏ j ∈ Finset.univ.erase m, d j.succ := by
  have h0 : (0 : Fin (k + 1)) ∈ Finset.univ.erase m.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero m).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase m.succ) d h0]
  congr 1
  symm
  refine Finset.prod_bij (fun (j : Fin k) _ ↦ j.succ)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨Fin.succ_ne_zero j, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.succ_inj.mp h), Finset.mem_univ _⟩⟩)
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hy).1
  have hjm : j ≠ m := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (congrArg _ h)
  exact ⟨j, Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩, rfl⟩

private lemma det_fromBlocks_arrow {A : Type*} [CommRing A] :
    ∀ (k : ℕ) (d : Fin k → A) (b : A) (c : Fin k → A) (x : A),
      (Matrix.fromBlocks (Matrix.diagonal d) (Matrix.of fun _ (_ : Unit) ↦ b)
        (Matrix.of fun (_ : Unit) j ↦ c j) (Matrix.of fun (_ _ : Unit) ↦ x)).det =
        x * (∏ i : Fin k, d i) -
          b * ∑ i : Fin k, c i * ∏ j ∈ Finset.univ.erase i, d j
  | 0, d, b, c, x => by
      have h0 : Matrix.fromBlocks (Matrix.diagonal d) (Matrix.of fun _ (_ : Unit) ↦ b)
          (Matrix.of fun (_ : Unit) j ↦ c j) (Matrix.of fun (_ _ : Unit) ↦ x) =
          Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) A) 0 0
            (Matrix.of fun (_ _ : Unit) ↦ x) := by
        ext (i | _) (j | _)
        · exact i.elim0
        · exact i.elim0
        · exact j.elim0
        · rfl
      rw [h0, Matrix.det_fromBlocks_zero₁₂, Matrix.det_isEmpty, one_mul, Matrix.det_unique]
      simp
  | k + 1, d, b, c, x => by
      let M := Matrix.fromBlocks (Matrix.diagonal d) (Matrix.of fun _ (_ : Unit) ↦ b)
        (Matrix.of fun (_ : Unit) j ↦ c j) (Matrix.of fun (_ _ : Unit) ↦ x)
      let e := finSuccArrowEquiv k
      let N : Matrix (Unit ⊕ (Fin k ⊕ Unit)) (Unit ⊕ (Fin k ⊕ Unit)) A := M.submatrix e e
      let u₁ : Unit ⊕ (Fin k ⊕ Unit) → A
        | .inl () => d 0
        | .inr _ => 0
      let u₂ : Unit ⊕ (Fin k ⊕ Unit) → A
        | .inr (.inr ()) => b
        | _ => 0
      have hrow : N (.inl ()) = u₁ + u₂ := by
        ext j
        rcases j with _ | (i | _)
        · simp [N, M, e, finSuccArrowEquiv, u₁, u₂]
        · simp [N, M, e, finSuccArrowEquiv, u₁, u₂, (Fin.succ_ne_zero i).symm]
        · simp [N, M, e, finSuccArrowEquiv, u₁, u₂]
      have hN : N = N.updateRow (.inl ()) (u₁ + u₂) := by
        ext r j
        rcases r with _ | p
        · simpa using congrFun hrow j
        · simp
      have hM_det : M.det = (N.updateRow (.inl ()) u₁).det + (N.updateRow (.inl ()) u₂).det := by
        rw [← Matrix.det_submatrix_equiv_self e M]
        change N.det = _
        conv_lhs => rw [hN, Matrix.det_updateRow_add]
      let M_tail := Matrix.fromBlocks (Matrix.diagonal (d ∘ Fin.succ))
        (Matrix.of fun _ (_ : Unit) ↦ b) (Matrix.of fun (_ : Unit) j ↦ c j.succ)
        (Matrix.of fun (_ _ : Unit) ↦ x)
      have hN₁ : N.updateRow (.inl ()) u₁ =
          Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ d 0) 0
            (Matrix.of fun p (_ : Unit) ↦ N (.inr p) (.inl ())) M_tail := by
        ext r j
        rcases r with _ | (i | _) <;> rcases j with _ | (l | _)
        · simp [u₁]
        · simp [u₁]
        · simp [u₁]
        · simp [N, M, M_tail, e, finSuccArrowEquiv]
        · simp [N, M, M_tail, e, finSuccArrowEquiv, Matrix.diagonal_apply]
        · simp [N, M, M_tail, e, finSuccArrowEquiv]
        · simp [N, M, M_tail, e, finSuccArrowEquiv]
        · simp [N, M, M_tail, e, finSuccArrowEquiv]
        · simp [N, M, M_tail, e, finSuccArrowEquiv]
      have hdet₁ : (N.updateRow (.inl ()) u₁).det =
          d 0 * (x * (∏ i : Fin k, d i.succ) -
            b * ∑ i : Fin k, c i.succ * ∏ j ∈ Finset.univ.erase i, d j.succ) := by
        rw [hN₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
        exact congrArg (d 0 * ·) (det_fromBlocks_arrow k (d ∘ Fin.succ) b (c ∘ Fin.succ) x)
      let σ : Equiv.Perm (Unit ⊕ (Fin k ⊕ Unit)) := Equiv.swap (.inl ()) (.inr (.inr ()))
      have hne : (.inl () : Unit ⊕ (Fin k ⊕ Unit)) ≠ .inr (.inr ()) := by simp
      have hperm : ((N.updateRow (.inl ()) u₂).submatrix id σ).det =
          -(N.updateRow (.inl ()) u₂).det := by
        rw [Matrix.det_permute', Equiv.Perm.sign_swap hne]
        simp
      have hP : (N.updateRow (.inl ()) u₂).submatrix id σ =
          Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ b) 0
            (Matrix.of fun p (_ : Unit) ↦
              ((N.updateRow (.inl ()) u₂).submatrix id σ) (.inr p) (.inl ()))
            (Matrix.fromBlocks (Matrix.diagonal (d ∘ Fin.succ)) 0
              (Matrix.of fun (_ : Unit) j ↦ c j.succ) (Matrix.of fun (_ _ : Unit) ↦ c 0)) := by
        ext r j
        have hsw (l : Fin k) : σ (.inr (.inl l)) = .inr (.inl l) :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        rcases r with _ | (i | _) <;> rcases j with _ | (l | _)
        · simp [u₂, σ]
        · simp [u₂, hsw l]
        · simp [u₂, σ]
        · simp [σ]
        · simp [N, M, e, finSuccArrowEquiv, hsw l, Matrix.diagonal_apply]
        · simp [N, M, e, finSuccArrowEquiv, σ, Fin.succ_ne_zero]
        · simp [σ]
        · simp [N, M, e, finSuccArrowEquiv, hsw l]
        · simp [N, M, e, finSuccArrowEquiv, σ]
      have hdet₂ : (N.updateRow (.inl ()) u₂).det =
          -(b * ((∏ i : Fin k, d i.succ) * c 0)) := by
        have hP_det : ((N.updateRow (.inl ()) u₂).submatrix id σ).det =
            b * ((∏ i : Fin k, d i.succ) * c 0) := by
          rw [hP, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.det_fromBlocks_zero₁₂,
            Matrix.det_diagonal, Matrix.det_unique]
          rfl
        rw [hP_det] at hperm
        exact neg_eq_iff_eq_neg.mp hperm.symm
      change M.det = _
      rw [hM_det, hdet₁, hdet₂, Fin.prod_univ_succ, Fin.sum_univ_succ, prod_erase_zero_finSucc]
      simp_rw [prod_erase_succ_finSucc]
      have hsplit :
          ∑ i : Fin k, c i.succ * (d 0 * ∏ j ∈ Finset.univ.erase i, d j.succ) =
            d 0 * ∑ i : Fin k, c i.succ * ∏ j ∈ Finset.univ.erase i, d j.succ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit]
      ring

private def coneCliquesHead {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i) (i : Fin k) :
    Fin (ns i) :=
  ⟨0, hns i⟩

private def coneCliquesSplitEquiv {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i) :
    (Fin k ⊕ Unit) ⊕ (Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i}) ≃
      Option (Σ i : Fin k, Fin (ns i)) where
  toFun
  | .inl (.inl i) => some ⟨i, coneCliquesHead hns i⟩
  | .inl (.inr ()) => none
  | .inr ⟨i, a⟩ => some ⟨i, a.1⟩
  invFun
  | none => .inl (.inr ())
  | some ⟨i, a⟩ =>
      if h : a = coneCliquesHead hns i then .inl (.inl i) else .inr ⟨i, ⟨a, h⟩⟩
  left_inv x := by
    rcases x with (i | _) | ⟨i, ⟨a, ha⟩⟩
    · simp
    · simp
    · simp [ha]
  right_inv x := by
    rcases x with _ | ⟨i, a⟩
    · simp
    · by_cases h : a = coneCliquesHead hns i <;> simp [h]

private lemma card_coneCliquesTail {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i) :
    Fintype.card (Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i}) =
      (∑ i : Fin k, ns i) - k := by
  classical
  rw [Fintype.card_sigma]
  have hpart (i : Fin k) :
      Fintype.card {a : Fin (ns i) // a ≠ coneCliquesHead hns i} = ns i - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  simp_rw [hpart]
  have hsum : (∑ i : Fin k, (ns i - 1)) + k = ∑ i : Fin k, ns i := by
    calc
      (∑ i : Fin k, (ns i - 1)) + k = ∑ i : Fin k, ((ns i - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
      _ = ∑ i : Fin k, ns i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hns i)
  omega

private lemma charmatrix_coneCliques_some_mk_same {k : ℕ} (ns : Fin k → ℕ) (R : Type*)
    [CommRing R] {i : Fin k} (a b : Fin (ns i)) :
    ((coneCliquesGraph ns).distanceMatrix R).charmatrix (some ⟨i, a⟩) (some ⟨i, b⟩) =
      if a = b then Polynomial.X else -1 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (some ⟨i, a⟩ : Option (Σ r, Fin (ns r))) ≠ some ⟨i, b⟩ := by
      intro h
      exact hab (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, distanceMatrix_apply,
      dist_coneCliquesGraph_some_some]
    simp [hab]

private lemma charmatrix_coneCliques_some_mk_ne {k : ℕ} (ns : Fin k → ℕ) (R : Type*)
    [CommRing R] {i j : Fin k} (hij : i ≠ j) (a : Fin (ns i)) (b : Fin (ns j)) :
    ((coneCliquesGraph ns).distanceMatrix R).charmatrix (some ⟨i, a⟩) (some ⟨j, b⟩) = -2 := by
  have hne : (some ⟨i, a⟩ : Option (Σ r, Fin (ns r))) ≠ some ⟨j, b⟩ := by
    intro h
    exact hij (Sigma.mk.inj_iff.mp (Option.some.inj h)).1
  rw [Matrix.charmatrix_apply_ne _ _ _ hne, distanceMatrix_apply,
    dist_coneCliquesGraph_some_some]
  simp [hij, Polynomial.C_ofNat]

private noncomputable def coneCliquesS {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R] :
    Matrix (Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i}) (Fin k ⊕ Unit) R[X] :=
  Matrix.of fun p q ↦ match q with
    | .inl j => if p.1 = j then 1 else 0
    | .inr () => 0

private lemma coneCliques_L_row {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R]
    (Z : Matrix ((Fin k ⊕ Unit) ⊕ (Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i}))
      ((Fin k ⊕ Unit) ⊕ (Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i})) R[X])
    (p : Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i})
    (col : (Fin k ⊕ Unit) ⊕ (Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i})) :
    let T := Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i};
    let L : Matrix ((Fin k ⊕ Unit) ⊕ T) ((Fin k ⊕ Unit) ⊕ T) R[X] :=
      Matrix.fromBlocks 1 0 (-coneCliquesS hns R) 1;
    (L * Z) (.inr p) col = Z (.inr p) col - Z (.inl (.inl p.1)) col := by
  classical
  dsimp only
  let T := Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i}
  let S := coneCliquesS hns R
  let L : Matrix ((Fin k ⊕ Unit) ⊕ T) ((Fin k ⊕ Unit) ⊕ T) R[X] := Matrix.fromBlocks 1 0 (-S) 1
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hleft :
      (∑ x : Fin k ⊕ Unit, L (.inr p) (.inl x) * Z (.inl x) col) =
        -Z (.inl (.inl p.1)) col := by
    simp only [L, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    rw [Fintype.sum_sum_type, Finset.sum_eq_single p.1]
    · simp [S, coneCliquesS]
    · intro r _ hr; simp [S, coneCliquesS, hr.symm]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have hright : (∑ q : T, L (.inr p) (.inr q) * Z (.inr q) col) = Z (.inr p) col := by
    simp [L, Matrix.one_apply]
  rw [hleft, hright]
  ring

private abbrev ConeCliquesTail {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i) : Type :=
  Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i}

private noncomputable abbrev coneCliquesCharmat {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R] :
    Matrix ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
      ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns) R[X] :=
  ((coneCliquesGraph ns).distanceMatrix R).charmatrix.submatrix
    (coneCliquesSplitEquiv hns) (coneCliquesSplitEquiv hns)

private lemma coneCliques_NU_col {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R]
    (row : (Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
    (q : Fin k ⊕ Unit) :
    let e := coneCliquesSplitEquiv hns;
    let M := ((coneCliquesGraph ns).distanceMatrix R).charmatrix;
    let N := coneCliquesCharmat hns R;
    let U : Matrix ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
        ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns) R[X] :=
      Matrix.fromBlocks 1 0 (coneCliquesS hns R) 1;
    (N * U) row (.inl q) = match q with
      | .inr () => M (e row) none
      | .inl j => ∑ b : Fin (ns j), M (e row) (some ⟨j, b⟩) := by
  classical
  dsimp only
  let e := coneCliquesSplitEquiv hns
  let M := ((coneCliquesGraph ns).distanceMatrix R).charmatrix
  let N := coneCliquesCharmat hns R
  let S := coneCliquesS hns R
  let U : Matrix ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
      ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns) R[X] := Matrix.fromBlocks 1 0 S 1
  rcases q with j | _
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hleft :
        (∑ x : Fin k ⊕ Unit, N row (.inl x) * U (.inl x) (.inl (.inl j))) =
          M (e row) (some ⟨j, coneCliquesHead hns j⟩) := by
      simp only [U, Matrix.fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single (.inl j)]
      · simp [N, coneCliquesCharmat, e, coneCliquesSplitEquiv]; rfl
      · intro x _ hx; simp [Matrix.one_apply_ne hx]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    have hright :
        (∑ p : ConeCliquesTail hns, N row (.inr p) * U (.inr p) (.inl (.inl j))) =
          ∑ b ∈ Finset.univ.erase (coneCliquesHead hns j), M (e row) (some ⟨j, b⟩) := by
      simp only [U, Matrix.fromBlocks_apply₂₁]
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · have heq :
            (∑ b : {b : Fin (ns j) // b ≠ coneCliquesHead hns j},
              N row (.inr ⟨j, b⟩) * S ⟨j, b⟩ (.inl j)) =
              ∑ b : {b : Fin (ns j) // b ≠ coneCliquesHead hns j},
                M (e row) (some ⟨j, b.1⟩) :=
          Finset.sum_congr rfl fun b _ ↦ by
            simp [N, coneCliquesCharmat, e, coneCliquesSplitEquiv, S, coneCliquesS]; rfl
        rw [heq]
        let eqv : {b : Fin (ns j) // b ≠ coneCliquesHead hns j} ≃
            ↥(Finset.univ.erase (coneCliquesHead hns j)) :=
          Equiv.subtypeEquivRight fun b ↦
            (Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _))).symm
        exact (Fintype.sum_equiv eqv _ (fun b ↦ M (e row) (some ⟨j, b.1⟩))
          fun _ ↦ rfl).trans (Finset.sum_coe_sort (Finset.univ.erase (coneCliquesHead hns j))
            (fun b ↦ M (e row) (some ⟨j, b⟩)))
      · intro r _ hrj
        exact Finset.sum_eq_zero fun b _ ↦ by simp [S, coneCliquesS, hrj]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    rw [hleft, hright]
    exact Finset.add_sum_erase Finset.univ (fun b ↦ M (e row) (some ⟨j, b⟩))
      (Finset.mem_univ (coneCliquesHead hns j))
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hleft :
        (∑ x : Fin k ⊕ Unit, N row (.inl x) * U (.inl x) (.inl (.inr ()))) = M (e row) none := by
      simp only [U, Matrix.fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single (.inr ())]
      · simp [N, coneCliquesCharmat, e, coneCliquesSplitEquiv]; rfl
      · intro x _ hx; simp [Matrix.one_apply_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hright :
        (∑ p : ConeCliquesTail hns, N row (.inr p) * U (.inr p) (.inl (.inr ()))) = 0 := by
      simp [U, S, coneCliquesS]
    rw [hleft, hright, add_zero]

private lemma coneCliques_BR_eq {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R] :
    let N := coneCliquesCharmat hns R;
    let S := coneCliquesS hns R;
    -S * N.toBlocks₁₂ + N.toBlocks₂₂ = Matrix.scalar (ConeCliquesTail hns) (Polynomial.X + 1) := by
  classical
  dsimp only
  let M := ((coneCliquesGraph ns).distanceMatrix R).charmatrix
  let N := coneCliquesCharmat hns R
  let S := coneCliquesS hns R
  let L : Matrix ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
      ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns) R[X] := Matrix.fromBlocks 1 0 (-S) 1
  ext p q : 1
  have hLNU_eq : (-S * N.toBlocks₁₂ + N.toBlocks₂₂) p q = (L * N) (.inr p) (.inr q) := by
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks N]
    simp only [L, Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.one_mul,
      Matrix.zero_mul, add_zero, Matrix.fromBlocks_apply₂₂]
  rw [hLNU_eq, coneCliques_L_row hns R N p (.inr q)]
  rcases p with ⟨i, ⟨a, ha⟩⟩
  rcases q with ⟨j, ⟨b, hb⟩⟩
  change M (some ⟨i, a⟩) (some ⟨j, b⟩) - M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨j, b⟩) = _
  dsimp only [M]
  by_cases hij : i = j
  · subst hij
    rw [charmatrix_coneCliques_some_mk_same, charmatrix_coneCliques_some_mk_same]
    by_cases hab : a = b
    · subst hab; simp [ha.symm]
    · rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne]
      · simp [hab, hb.symm]
      · intro h; exact hab (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  · rw [charmatrix_coneCliques_some_mk_ne _ _ hij, charmatrix_coneCliques_some_mk_ne _ _ hij,
      Matrix.scalar_apply, Matrix.diagonal_apply_ne]
    · simp
    · intro h; exact hij (Sigma.mk.inj_iff.mp h).1

private lemma coneCliques_BL_eq_zero {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R] :
    let N := coneCliquesCharmat hns R;
    let S := coneCliquesS hns R;
    -S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S) = 0 := by
  classical
  dsimp only
  let M := ((coneCliquesGraph ns).distanceMatrix R).charmatrix
  let N := coneCliquesCharmat hns R
  let S := coneCliquesS hns R
  let L : Matrix ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
      ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns) R[X] := Matrix.fromBlocks 1 0 (-S) 1
  let U : Matrix ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
      ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns) R[X] := Matrix.fromBlocks 1 0 S 1
  have hLNU : L * N * U = Matrix.fromBlocks (N.toBlocks₁₁ + N.toBlocks₁₂ * S) N.toBlocks₁₂
      (-S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S))
      (-S * N.toBlocks₁₂ + N.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N]
    simp only [L, U, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  ext p q : 1
  have hLNU_eq :
      (-S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S)) p q =
        (L * (N * U)) (.inr p) (.inl q) := by
    rw [← Matrix.mul_assoc, hLNU, Matrix.fromBlocks_apply₂₁]
  rw [hLNU_eq, coneCliques_L_row hns R (N * U) p (.inl q),
    coneCliques_NU_col hns R (.inr p) q, coneCliques_NU_col hns R (.inl (.inl p.1)) q]
  rcases p with ⟨i, ⟨a, ha⟩⟩
  rcases q with j | _
  · dsimp [coneCliquesSplitEquiv]
    rw [← Finset.sum_sub_distrib]
    by_cases hij : i = j
    · subst hij
      have hsum :
          ∑ b : Fin (ns i),
            (M (some ⟨i, a⟩) (some ⟨i, b⟩) - M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨i, b⟩)) =
            (M (some ⟨i, a⟩) (some ⟨i, a⟩) - M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨i, a⟩)) +
            (M (some ⟨i, a⟩) (some ⟨i, coneCliquesHead hns i⟩) -
              M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨i, coneCliquesHead hns i⟩)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) _
            (Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ _⟩)]
        have hrest :
            ∑ b ∈ (Finset.univ.erase a).erase (coneCliquesHead hns i),
              (M (some ⟨i, a⟩) (some ⟨i, b⟩) -
                M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨i, b⟩)) = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          have hbh : b ≠ coneCliquesHead hns i := (Finset.mem_erase.mp hb).1
          dsimp only [M]
          rw [charmatrix_coneCliques_some_mk_same, charmatrix_coneCliques_some_mk_same]
          simp [hba.symm, hbh.symm]
        rw [hrest, add_zero]
      rw [hsum]
      dsimp only [M]
      rw [charmatrix_coneCliques_some_mk_same, charmatrix_coneCliques_some_mk_same,
        charmatrix_coneCliques_some_mk_same, charmatrix_coneCliques_some_mk_same]
      simp [ha, ha.symm]
      ring
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [charmatrix_coneCliques_some_mk_ne _ _ hij, charmatrix_coneCliques_some_mk_ne _ _ hij]
      ring
  · simp [coneCliquesSplitEquiv]

private lemma coneCliques_K_det_eq {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R] :
    let N := coneCliquesCharmat hns R;
    (N.toBlocks₁₁ + N.toBlocks₁₂ * coneCliquesS hns R).det = coneCliquesQuotientPoly ns R := by
  classical
  dsimp only
  let e := coneCliquesSplitEquiv hns
  let M := ((coneCliquesGraph ns).distanceMatrix R).charmatrix
  let N := coneCliquesCharmat hns R
  let S := coneCliquesS hns R
  let U : Matrix ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns)
      ((Fin k ⊕ Unit) ⊕ ConeCliquesTail hns) R[X] := Matrix.fromBlocks 1 0 S 1
  let K : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) R[X] := N.toBlocks₁₁ + N.toBlocks₁₂ * S
  let L₂ : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) R[X] :=
    Matrix.fromBlocks 1 (Matrix.of fun _ (_ : Unit) ↦ -2) 0 (1 : Matrix Unit Unit R[X])
  have hL₂ : L₂.det = 1 := by simp [L₂]
  have hK_entry (r q : Fin k ⊕ Unit) : K r q = (N * U) (.inl r) (.inl q) := by
    rw [← Matrix.fromBlocks_toBlocks N]
    simp [K, U, Matrix.fromBlocks_multiply]
  have hL₂K : L₂ * K =
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin k ↦ Polynomial.X + (ns i : R[X]) + 1)
        (Matrix.of fun _ (_ : Unit) ↦ -(2 * Polynomial.X + 1))
        (Matrix.of fun (_ : Unit) j ↦ -(ns j : R[X]))
        (Matrix.of fun (_ _ : Unit) ↦ Polynomial.X) := by
    ext r q : 1
    rcases r with i | _ <;> rcases q with j | _
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [L₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fintype.sum_unique, Matrix.diagonal_apply, Matrix.of_apply]
      rw [hK_entry (.inl i) (.inl j), hK_entry (.inr ()) (.inl j),
        coneCliques_NU_col hns R (.inl (.inl i)) (.inl j),
        coneCliques_NU_col hns R (.inl (.inr ())) (.inl j)]
      dsimp [e, coneCliquesSplitEquiv]
      have hbot : (∑ b : Fin (ns j), M none (some ⟨j, b⟩)) = -(ns j : R[X]) := by simp [M]
      rw [hbot]
      by_cases hij : i = j
      · subst hij
        rw [← Finset.add_sum_erase Finset.univ (fun b ↦ M (some ⟨i, coneCliquesHead hns i⟩)
          (some ⟨i, b⟩)) (Finset.mem_univ (coneCliquesHead hns i))]
        have htail :
            ∑ b ∈ Finset.univ.erase (coneCliquesHead hns i),
              M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨i, b⟩) = -((ns i : R[X]) - 1) := by
          have hterm :
              ∀ b ∈ Finset.univ.erase (coneCliquesHead hns i),
                M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨i, b⟩) = (-1 : R[X]) := by
            intro b hb; dsimp only [M]; rw [charmatrix_coneCliques_some_mk_same]
            simp [(Finset.mem_erase.mp hb).1.symm]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_neg_one, Nat.cast_sub (hns i), Nat.cast_one]
        rw [htail]; dsimp only [M]; rw [charmatrix_coneCliques_some_mk_same]; simp; ring
      · have hrow_ne :
            ∑ b : Fin (ns j), M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨j, b⟩) =
              -2 * (ns j : R[X]) := by
          have hterm (b : Fin (ns j)) :
              M (some ⟨i, coneCliquesHead hns i⟩) (some ⟨j, b⟩) = (-2 : R[X]) := by
            dsimp only [M]; rw [charmatrix_coneCliques_some_mk_ne _ _ hij]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hrow_ne]; simp [hij]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [L₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fintype.sum_unique, Matrix.of_apply]
      rw [hK_entry (.inl i) (.inr ()), hK_entry (.inr ()) (.inr ()),
        coneCliques_NU_col hns R (.inl (.inl i)) (.inr ()),
        coneCliques_NU_col hns R (.inl (.inr ())) (.inr ())]
      simp [coneCliquesSplitEquiv]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [L₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply_eq, one_mul,
        Fintype.sum_unique, Matrix.of_apply]
      rw [hK_entry (.inr ()) (.inl j), coneCliques_NU_col hns R (.inl (.inr ())) (.inl j)]
      simp [coneCliquesSplitEquiv]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [L₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply_eq, one_mul,
        Fintype.sum_unique, Matrix.of_apply]
      rw [hK_entry (.inr ()) (.inr ()), coneCliques_NU_col hns R (.inl (.inr ())) (.inr ())]
      simp [coneCliquesSplitEquiv]
  calc
    K.det = (L₂ * K).det := by rw [Matrix.det_mul, hL₂, one_mul]
    _ = Polynomial.X * (∏ i : Fin k, (Polynomial.X + (ns i : R[X]) + 1)) -
          (-(2 * Polynomial.X + 1)) *
            ∑ i : Fin k, (-(ns i : R[X])) *
              ∏ j ∈ Finset.univ.erase i, (Polynomial.X + (ns j : R[X]) + 1) := by
          rw [hL₂K]
          exact det_fromBlocks_arrow k (fun i ↦ Polynomial.X + (ns i : R[X]) + 1)
            (-(2 * Polynomial.X + 1)) (fun j ↦ -(ns j : R[X])) Polynomial.X
    _ = coneCliquesQuotientPoly ns R := by
          rw [coneCliquesQuotientPoly_def]
          have hsum :
              (∑ i : Fin k, (-(ns i : R[X])) *
                ∏ j ∈ Finset.univ.erase i, (Polynomial.X + (ns j : R[X]) + 1)) =
                -∑ i : Fin k, (ns i : R[X]) *
                  ∏ j ∈ Finset.univ.erase i, (Polynomial.X + (ns j : R[X]) + 1) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum]
          ring

/-- The distance characteristic polynomial of `coneCliquesGraph ns` over any commutative ring `R`
when every clique has order at least `1`:
`distCharpoly (coneCliquesGraph ns) R = (X + 1) ^ ((∑ i, ns i) - k) * coneCliquesQuotientPoly ns R`.
-/
theorem distCharpoly_coneCliquesGraph {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (R : Type*) [CommRing R] :
    distCharpoly (coneCliquesGraph ns) R =
      (Polynomial.X + 1) ^ ((∑ i : Fin k, ns i) - k) * coneCliquesQuotientPoly ns R := by
  classical
  let T := Σ i : Fin k, {a : Fin (ns i) // a ≠ coneCliquesHead hns i}
  let e := coneCliquesSplitEquiv hns
  let M := ((coneCliquesGraph ns).distanceMatrix R).charmatrix
  let N : Matrix ((Fin k ⊕ Unit) ⊕ T) ((Fin k ⊕ Unit) ⊕ T) R[X] := M.submatrix e e
  let S := coneCliquesS hns R
  let L : Matrix ((Fin k ⊕ Unit) ⊕ T) ((Fin k ⊕ Unit) ⊕ T) R[X] := Matrix.fromBlocks 1 0 (-S) 1
  let U : Matrix ((Fin k ⊕ Unit) ⊕ T) ((Fin k ⊕ Unit) ⊕ T) R[X] := Matrix.fromBlocks 1 0 S 1
  have hchar : distCharpoly (coneCliquesGraph ns) R = (L * N * U).det := by
    rw [distCharpoly_def, Matrix.charpoly]
    change M.det = (L * N * U).det
    rw [Matrix.det_mul, Matrix.det_mul]
    simp only [L, U, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_one]
    exact (Matrix.det_submatrix_equiv_self e M).symm
  have hLNU : L * N * U =
      Matrix.fromBlocks (N.toBlocks₁₁ + N.toBlocks₁₂ * S) N.toBlocks₁₂
        (-S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S))
        (-S * N.toBlocks₁₂ + N.toBlocks₂₂) := by
    rw [← Matrix.fromBlocks_toBlocks N]
    simp only [L, U, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hchar, hLNU, coneCliques_BL_eq_zero hns R, coneCliques_BR_eq hns R,
    Matrix.det_fromBlocks_zero₂₁, coneCliques_K_det_eq hns R, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, card_coneCliquesTail hns, mul_comm]


/-- Rational evaluation formula for the real distance characteristic polynomial of
`coneCliquesGraph ns` away from the poles `-(ns i + 1)`. -/
theorem eval_distCharpoly_coneCliquesGraph_eq_div {k : ℕ} {ns : Fin k → ℕ} (hns : ∀ i, 1 ≤ ns i)
    {lam : ℝ} (hlam : ∀ i : Fin k, lam + (ns i : ℝ) + 1 ≠ 0) :
    (distCharpoly (coneCliquesGraph ns) ℝ).eval lam =
      (lam + 1) ^ ((∑ i : Fin k, ns i) - k) *
        (lam - ∑ i : Fin k, (ns i : ℝ) * (2 * lam + 1) / (lam + (ns i : ℝ) + 1)) *
        ∏ i : Fin k, (lam + (ns i : ℝ) + 1) := by
  rw [distCharpoly_coneCliquesGraph hns ℝ, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, eval_coneCliquesQuotientPoly]
  rw [mul_assoc]
  congr 1
  rw [sub_mul]
  congr 1
  rw [Finset.sum_mul]
  calc
    (2 * lam + 1) * ∑ i : Fin k, (ns i : ℝ) * ∏ j ∈ Finset.univ.erase i, (lam + (ns j : ℝ) + 1)
        = ∑ i : Fin k, (2 * lam + 1) *
            ((ns i : ℝ) * ∏ j ∈ Finset.univ.erase i, (lam + (ns j : ℝ) + 1)) :=
          Finset.mul_sum _ _ _
    _ = ∑ i : Fin k, (ns i : ℝ) * (2 * lam + 1) / (lam + (ns i : ℝ) + 1) *
          ∏ j : Fin k, (lam + (ns j : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ lam + (ns j : ℝ) + 1)
            (Finset.mem_univ i)]
          have hi := hlam i
          field_simp [hi]

/-- Exact multiplicity of `-1` as a root of `distCharpoly (coneCliquesGraph ns) R` when
`2 ≤ k` and `∀ i, 1 ≤ ns i`. -/
theorem rootMultiplicity_neg_one_distCharpoly_coneCliquesGraph {k : ℕ} {ns : Fin k → ℕ}
    (hk : 2 ≤ k) (hns : ∀ i, 1 ≤ ns i) (R : Type*) [CommRing R] [CharZero R] :
    (distCharpoly (coneCliquesGraph ns) R).rootMultiplicity (-1) = (∑ i : Fin k, ns i) - k := by
  let m := (∑ i : Fin k, ns i) - k
  let q := coneCliquesQuotientPoly ns R
  have hchar :
      distCharpoly (coneCliquesGraph ns) R = (Polynomial.X - Polynomial.C (-1)) ^ m * q := by
    rw [distCharpoly_coneCliquesGraph hns R, map_neg, map_one, sub_neg_eq_add]
  have hq_eval : q.eval (-1) ≠ 0 := by
    rw [eval_neg_one_coneCliquesQuotientPoly]
    have hnat : 1 ≤ (k - 1) * ∏ i : Fin k, ns i :=
      Nat.mul_pos (by omega) (Finset.prod_pos fun i _ ↦ hns i)
    have hcast : (((k - 1) * ∏ i : Fin k, ns i : ℕ) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hrew : ((k : R) - 1) * ∏ i : Fin k, (ns i : R) =
        (((k - 1) * ∏ i : Fin k, ns i : ℕ) : R) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
      rfl
    rwa [hrew]
  have hq_ne : q ≠ 0 := fun h0 ↦ hq_eval (by simp [h0])
  have hmon : ((Polynomial.X - Polynomial.C (-1 : R)) ^ m).Monic :=
    (Polynomial.monic_X_sub_C (-1 : R)).pow m
  have hp_ne : distCharpoly (coneCliquesGraph ns) R ≠ 0 := by
    rw [hchar]
    exact fun h0 ↦ hq_ne (hmon.isRegular.left (by simpa using h0))
  refine le_antisymm ?_ ?_
  · rw [Polynomial.rootMultiplicity_le_iff hp_ne]
    rintro ⟨c, hc⟩
    rw [hchar, pow_succ, mul_assoc] at hc
    have hdiv := hmon.isRegular.left hc
    have hev := congrArg (Polynomial.eval (-1)) hdiv
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul] at hev
    exact hq_eval hev
  · rw [Polynomial.le_rootMultiplicity_iff hp_ne, hchar]
    exact dvd_mul_right _ _

end DistCharpoly

/-! ### 3. Shift Recurrence and Spectral Determination (Theorem 3.5) -/

section ShiftAndDetermination

/-- Exact `(X + 1)`-shift recurrence for `coneCliquesQuotientPoly ns ℤ`:
substituting `X - 1` expresses the `(k + 1 - i)`-th coefficient linearly in terms of the
elementary symmetric functions `esymm i` and `esymm (i - 1)` of `ns`. -/
theorem coneCliquesQuotientPoly_comp_X_sub_one_coeff {k : ℕ} (ns : Fin k → ℕ)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ((coneCliquesQuotientPoly ns ℤ).comp (Polynomial.X - 1)).coeff (k + 1 - i) =
      (1 - 2 * (i : ℤ)) * (Finset.univ.val.map fun j : Fin k ↦ (ns j : ℤ)).esymm i +
        ((i : ℤ) - 2) * (Finset.univ.val.map fun j : Fin k ↦ (ns j : ℤ)).esymm (i - 1) := by
  let s : Multiset ℤ := Finset.univ.val.map fun j : Fin k ↦ (ns j : ℤ)
  let Q : ℤ[X] := ∏ j : Fin k, (Polynomial.X + Polynomial.C (ns j : ℤ))
  let R : ℤ[X] :=
    ∑ l : Fin k, Polynomial.C (ns l : ℤ) *
      ∏ j ∈ Finset.univ.erase l, (Polynomial.X + Polynomial.C (ns j : ℤ))
  have hcomp :
      (coneCliquesQuotientPoly ns ℤ).comp (Polynomial.X - 1) =
        (Polynomial.X - 1) * Q - (2 * Polynomial.X - 1) * R := by
    rw [coneCliquesQuotientPoly_def]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp, Polynomial.ofNat_comp, Polynomial.natCast_comp,
      Polynomial.prod_comp, Polynomial.sum_comp]
    have hlin (j : Fin k) :
        Polynomial.X - 1 + (ns j : ℤ[X]) + 1 = Polynomial.X + Polynomial.C (ns j : ℤ) := by
      rw [Polynomial.C_eq_natCast]
      ring
    simp_rw [hlin, Polynomial.C_eq_natCast]
    congr 1
    ring_nf
    rfl
  have hQ_coeff (d : ℕ) (hd : d ≤ k) : Q.coeff d = s.esymm (k - d) := by
    have hQ_eq : Q = (s.map fun r ↦ Polynomial.X + Polynomial.C r).prod := by
      dsimp [Q, s]
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    have hcard : s.card = k := by simp [s]
    rw [hQ_eq, Multiset.prod_X_add_C_coeff s (hcard ▸ hd), hcard]
  have hR_eq : R = (k : ℤ[X]) * Q - Polynomial.X * Polynomial.derivative Q := by
    have hderiv : Polynomial.derivative Q =
        ∑ l : Fin k, ∏ j ∈ Finset.univ.erase l, (Polynomial.X + Polynomial.C (ns j : ℤ)) := by
      dsimp [Q]
      rw [Polynomial.derivative_prod_finset]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp
    have hterm (l : Fin k) :
        Polynomial.C (ns l : ℤ) *
          ∏ j ∈ Finset.univ.erase l, (Polynomial.X + Polynomial.C (ns j : ℤ)) =
          Q - Polynomial.X *
            ∏ j ∈ Finset.univ.erase l, (Polynomial.X + Polynomial.C (ns j : ℤ)) := by
      have hC : Polynomial.C (ns l : ℤ) = (Polynomial.X + Polynomial.C (ns l : ℤ)) - Polynomial.X :=
        by ring
      rw [hC, sub_mul, Finset.mul_prod_erase Finset.univ
        (fun j ↦ Polynomial.X + Polynomial.C (ns j : ℤ)) (Finset.mem_univ l)]
    dsimp [R]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hderiv]
  have hR_coeff (d : ℕ) : R.coeff d = ((k : ℤ) - (d : ℤ)) * Q.coeff d := by
    rw [hR_eq, Polynomial.coeff_sub, Polynomial.coeff_natCast_mul]
    have hXd : (Polynomial.X * Polynomial.derivative Q).coeff d = (d : ℤ) * Q.coeff d := by
      cases d with
      | zero => simp
      | succ m =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]
          norm_cast
    rw [hXd]
    ring
  let d := k - i
  have hd_succ : k + 1 - i = d + 1 := by omega
  have hdk : d ≤ k := by omega
  have hd1k : d + 1 ≤ k := by omega
  have hkd : k - d = i := by omega
  have hkd1 : k - (d + 1) = i - 1 := by omega
  rw [hcomp, hd_succ, Polynomial.coeff_sub]
  have h1 : ((Polynomial.X - 1) * Q).coeff (d + 1) = Q.coeff d - Q.coeff (d + 1) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
  have h2 : ((2 * Polynomial.X - 1) * R).coeff (d + 1) = 2 * R.coeff d - R.coeff (d + 1) := by
    rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_mul]
  rw [h1, h2, hR_coeff d, hR_coeff (d + 1), hQ_coeff d hdk, hQ_coeff (d + 1) hd1k, hkd, hkd1]
  have hkd_int : (k : ℤ) - (d : ℤ) = (i : ℤ) := by omega
  have hkd1_int : (k : ℤ) - ((d + 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  rw [hkd_int, hkd1_int]
  ring

/-- Equality of `coneCliquesQuotientPoly ns ℤ` forces equality of all elementary symmetric
polynomials `esymm i` of the clique-order tuples. -/
theorem esymm_eq_of_coneCliquesQuotientPoly_eq {k : ℕ} {ns ns' : Fin k → ℕ}
    (h : coneCliquesQuotientPoly ns ℤ = coneCliquesQuotientPoly ns' ℤ) (i : ℕ) :
    (Finset.univ.val.map fun j : Fin k ↦ (ns j : ℤ)).esymm i =
      (Finset.univ.val.map fun j : Fin k ↦ (ns' j : ℤ)).esymm i := by
  let s : Multiset ℤ := Finset.univ.val.map fun j : Fin k ↦ (ns j : ℤ)
  let s' : Multiset ℤ := Finset.univ.val.map fun j : Fin k ↦ (ns' j : ℤ)
  change s.esymm i = s'.esymm i
  have hind : ∀ m : ℕ, m ≤ k → s.esymm m = s'.esymm m := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
        have hrk : r ≤ k := Nat.le_of_succ_le hm
        have hrec := congrArg (fun p : ℤ[X] ↦ (p.comp (Polynomial.X - 1)).coeff (k + 1 - (r + 1))) h
        rw [coneCliquesQuotientPoly_comp_X_sub_one_coeff ns (by omega) hm,
          coneCliquesQuotientPoly_comp_X_sub_one_coeff ns' (by omega) hm] at hrec
        change (1 - 2 * ((r + 1 : ℕ) : ℤ)) * s.esymm (r + 1) +
            (((r + 1 : ℕ) : ℤ) - 2) * s.esymm r =
          (1 - 2 * ((r + 1 : ℕ) : ℤ)) * s'.esymm (r + 1) +
            (((r + 1 : ℕ) : ℤ) - 2) * s'.esymm r at hrec
        rw [ih hrk] at hrec
        have hmul := add_right_cancel hrec
        have hnz : (1 - 2 * ((r + 1 : ℕ) : ℤ)) ≠ 0 := by omega
        exact mul_left_cancel₀ hnz hmul
  by_cases hik : i ≤ k
  · exact hind i hik
  · have hlt : s.card < i := by simp [s]; omega
    have hlt' : s'.card < i := by simp [s']; omega
    rw [Multiset.esymm_of_card_lt hlt, Multiset.esymm_of_card_lt hlt']

/-- Equality of `coneCliquesQuotientPoly ns ℤ` forces equality of the multisets of clique
orders `(List.ofFn ns : Multiset ℕ)`. -/
theorem multiset_ofFn_eq_of_coneCliquesQuotientPoly_eq {k : ℕ} {ns ns' : Fin k → ℕ}
    (h : coneCliquesQuotientPoly ns ℤ = coneCliquesQuotientPoly ns' ℤ) :
    (List.ofFn ns : Multiset ℕ) = (List.ofFn ns' : Multiset ℕ) := by
  let s : Multiset ℤ := Finset.univ.val.map fun j : Fin k ↦ (ns j : ℤ)
  let s' : Multiset ℤ := Finset.univ.val.map fun j : Fin k ↦ (ns' j : ℤ)
  have hcard : s.card = s'.card := by simp [s, s']
  have hprod :
      (s.map fun r ↦ Polynomial.X + Polynomial.C r).prod =
        (s'.map fun r ↦ Polynomial.X + Polynomial.C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm s, Multiset.prod_X_add_C_eq_sum_esymm s', hcard]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [esymm_eq_of_coneCliquesQuotientPoly_eq h j]
  have hneg : s.map Neg.neg = s'.map Neg.neg := by
    have hsub (m : Multiset ℤ) :
        (m.map fun r ↦ Polynomial.X + Polynomial.C r).prod =
          ((m.map Neg.neg).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun r _ ↦ by
        simp [Function.comp_apply, sub_eq_add_neg]
    rw [hsub s, hsub s'] at hprod
    have hroots := congrArg Polynomial.roots hprod
    rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
    exact hroots
  have hs_eq : s = s' := Multiset.map_injective neg_injective hneg
  have hmap_nat :
      (Finset.univ.val.map ns).map (Int.ofNat) =
        (Finset.univ.val.map ns').map (Int.ofNat) := by
    simpa [s, s', Multiset.map_map, Function.comp_def] using hs_eq
  have hfin_eq : Finset.univ.val.map ns = Finset.univ.val.map ns' :=
    Multiset.map_injective Nat.cast_injective hmap_nat
  simpa [Fin.univ_val_map] using hfin_eq

private def coneCliquesGraph_iso_of_equiv {k₁ k₂ : ℕ} {ns₁ : Fin k₁ → ℕ} {ns₂ : Fin k₂ → ℕ}
    (e : Fin k₁ ≃ Fin k₂) (h : ∀ i : Fin k₁, ns₁ i = ns₂ (e i)) :
    coneCliquesGraph ns₁ ≃g coneCliquesGraph ns₂ := by
  have hij_ns (j : Fin k₂) : ns₂ j = ns₁ (e.symm j) := by
    conv_lhs => rw [← e.apply_symm_apply j]
    exact (h (e.symm j)).symm
  let toFun : Option (Σ i : Fin k₁, Fin (ns₁ i)) → Option (Σ j : Fin k₂, Fin (ns₂ j))
    | none => none
    | some ⟨i, a⟩ => some ⟨e i, Fin.cast (h i) a⟩
  let invFun : Option (Σ j : Fin k₂, Fin (ns₂ j)) → Option (Σ i : Fin k₁, Fin (ns₁ i))
    | none => none
    | some ⟨j, b⟩ => some ⟨e.symm j, Fin.cast (hij_ns j) b⟩
  have hleft (x : Option (Σ i : Fin k₁, Fin (ns₁ i))) : invFun (toFun x) = x := by
    rcases x with _ | ⟨i, a⟩
    · rfl
    · simp only [toFun, invFun, Option.some.injEq]
      exact Sigma.ext (e.symm_apply_apply i)
        ((Fin.heq_ext_iff (congrArg ns₁ (e.symm_apply_apply i))).mpr (by simp))
  have hright (y : Option (Σ j : Fin k₂, Fin (ns₂ j))) : toFun (invFun y) = y := by
    rcases y with _ | ⟨j, b⟩
    · rfl
    · simp only [toFun, invFun, Option.some.injEq]
      exact Sigma.ext (e.apply_symm_apply j)
        ((Fin.heq_ext_iff (congrArg ns₂ (e.apply_symm_apply j))).mpr (by simp))
  refine { toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := (fun {x y} ↦ ?_) }
  change (coneCliquesGraph ns₂).Adj (toFun x) (toFun y) ↔ (coneCliquesGraph ns₁).Adj x y
  rcases x with _ | ⟨i₁, a₁⟩ <;> rcases y with _ | ⟨i₂, a₂⟩
  · simp [toFun]
  · simp [toFun]
  · simp [toFun]
  · simp only [toFun, coneCliquesGraph_adj_some_some, ne_eq]
    by_cases hij : i₁ = i₂
    · subst hij
      simp only [and_true, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.ext_iff, Fin.val_cast]
    · simp [hij]

/-- Two graphs `coneCliquesGraph ns₁` and `coneCliquesGraph ns₂` (with `2 ≤ k₁`, `2 ≤ k₂` and
all clique orders at least `1`) that are distance-cospectral are isomorphic. -/
theorem iso_of_areDistCospectral_coneCliquesGraph {k₁ k₂ : ℕ}
    {ns₁ : Fin k₁ → ℕ} {ns₂ : Fin k₂ → ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (hns₁ : ∀ i, 1 ≤ ns₁ i) (hns₂ : ∀ i, 1 ≤ ns₂ i)
    (hcos : AreDistCospectral (coneCliquesGraph ns₁) (coneCliquesGraph ns₂)) :
    Nonempty (coneCliquesGraph ns₁ ≃g coneCliquesGraph ns₂) := by
  have hcard : ∑ i : Fin k₁, ns₁ i = ∑ i : Fin k₂, ns₂ i := by
    have hc := hcos.card_eq
    simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin] at hc
    omega
  have hchar : distCharpoly (coneCliquesGraph ns₁) ℤ = distCharpoly (coneCliquesGraph ns₂) ℤ :=
    hcos.distCharpoly_eq ℤ
  have hk_eq : k₁ = k₂ := by
    have hmult := congrArg (Polynomial.rootMultiplicity (-1 : ℤ)) hchar
    rw [rootMultiplicity_neg_one_distCharpoly_coneCliquesGraph hk₁ hns₁ ℤ,
      rootMultiplicity_neg_one_distCharpoly_coneCliquesGraph hk₂ hns₂ ℤ] at hmult
    have hle₁ : k₁ ≤ ∑ i : Fin k₁, ns₁ i := by
      calc
        k₁ = ∑ _i : Fin k₁, 1 := by simp
        _ ≤ ∑ i : Fin k₁, ns₁ i := Finset.sum_le_sum fun i _ ↦ hns₁ i
    have hle₂ : k₂ ≤ ∑ i : Fin k₂, ns₂ i := by
      calc
        k₂ = ∑ _i : Fin k₂, 1 := by simp
        _ ≤ ∑ i : Fin k₂, ns₂ i := Finset.sum_le_sum fun i _ ↦ hns₂ i
    omega
  let ns₂' : Fin k₁ → ℕ := ns₂ ∘ Fin.cast hk_eq
  have iso₂ : coneCliquesGraph ns₂' ≃g coneCliquesGraph ns₂ :=
    coneCliquesGraph_iso_of_equiv (Fin.castOrderIso hk_eq).toEquiv fun _ ↦ rfl
  have hns₂' : ∀ i, 1 ≤ ns₂' i := fun i ↦ hns₂ (Fin.cast hk_eq i)
  have hcard' : ∑ i : Fin k₁, ns₁ i = ∑ i : Fin k₁, ns₂' i := by
    rw [hcard]
    exact (Fintype.sum_equiv (Fin.castOrderIso hk_eq).toEquiv _ _ fun _ ↦ rfl).symm
  have hchar' : distCharpoly (coneCliquesGraph ns₁) ℤ = distCharpoly (coneCliquesGraph ns₂') ℤ :=
    hchar.trans (Iso.distCharpoly_eq iso₂.symm ℤ)
  rw [distCharpoly_coneCliquesGraph hns₁ ℤ, distCharpoly_coneCliquesGraph hns₂' ℤ, hcard'] at hchar'
  have hmon : ((Polynomial.X + 1 : ℤ[X]) ^ ((∑ i : Fin k₁, ns₂' i) - k₁)).Monic :=
    (Polynomial.monic_X_add_C (1 : ℤ)).pow _
  have hq : coneCliquesQuotientPoly ns₁ ℤ = coneCliquesQuotientPoly ns₂' ℤ :=
    hmon.isRegular.left hchar'
  have hms : (List.ofFn ns₁ : Multiset ℕ) = (List.ofFn ns₂' : Multiset ℕ) :=
    multiset_ofFn_eq_of_coneCliquesQuotientPoly_eq hq
  have hperm : List.Perm (List.ofFn ns₁) (List.ofFn ns₂') := Multiset.coe_eq_coe.mp hms
  let σ₁ := Tuple.sort ns₁
  let σ₂ := Tuple.sort ns₂'
  have hperm_sort : List.Perm (List.ofFn (ns₁ ∘ σ₁)) (List.ofFn (ns₂' ∘ σ₂)) :=
    (σ₁.ofFn_comp_perm ns₁).trans (hperm.trans (σ₂.ofFn_comp_perm ns₂').symm)
  have hsort_eq : ns₁ ∘ σ₁ = ns₂' ∘ σ₂ := by
    refine List.ofFn_injective ?_
    exact hperm_sort.eq_of_pairwise' (Tuple.monotone_sort ns₁).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort ns₂').sortedLE_ofFn.pairwise
  let σ : Equiv.Perm (Fin k₁) := σ₁.symm.trans σ₂
  have hns_eq (i : Fin k₁) : ns₁ i = ns₂' (σ i) := by
    have h := congrFun hsort_eq (σ₁.symm i)
    simpa [σ] using h
  exact ⟨(coneCliquesGraph_iso_of_equiv σ hns_eq).trans iso₂⟩

/-- No two non-isomorphic graphs in the cone-of-cliques family $\mathbb{K}_n^{n_1,\ldots,n_k}$
are distance-cospectral. -/
theorem not_areDistCospectral_of_not_iso_inConeCliquesFamily {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : InConeCliquesFamily G) (hH : InConeCliquesFamily H)
    (hni : ¬ Nonempty (G ≃g H)) :
    ¬ AreDistCospectral G H := by
  intro hcos
  rcases hG with ⟨k₁, ns₁, hk₁, hns₁, ⟨isoG⟩⟩
  rcases hH with ⟨k₂, ns₂, hk₂, hns₂, ⟨isoH⟩⟩
  have hcos' : AreDistCospectral (coneCliquesGraph ns₁) (coneCliquesGraph ns₂) :=
    (Iso.areDistCospectral isoG.symm).trans (hcos.trans (Iso.areDistCospectral isoH))
  obtain ⟨iso⟩ := iso_of_areDistCospectral_coneCliquesGraph hk₁ hk₂ hns₁ hns₂ hcos'
  exact hni ⟨isoG.trans (iso.trans isoH.symm)⟩

end ShiftAndDetermination

end Papers.arxiv_1504_04225
