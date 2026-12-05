module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_02762.EulerLagrangeHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Triangular Block Structure of the Legendre Transform and Jacobi Jet Wronskians

Formalizes the linear differential-operator factorization of the Legendre transform `Leg(h)` on the
`(2k - 1)`-jet of `h`, together with jet-uniqueness and Wronskian invertibility for Jacobi
solutions in `arXiv:1510.02762v1` (§3.2, §4.2–4.3):
- `QuadraticLagrangian.legendreZCoeff`: explicit `C^∞` matrix coefficients of `z` in terms of
  `h, h', ..., h^(2k-1)` with sharp support `p ≤ m ≤ 2k - 1 - p` and anti-diagonal coefficient
  `(-1)^{k - 1 - p} M_{kk}(t)`;
- `QuadraticLagrangian.legendreB1`, `legendreB2`, `legendreMatrix`: block upper-triangular `B₁`,
  anti-upper-triangular `B₂`, invertibility `isUnit_legendreB2` and `isUnit_legendreMatrix`;
- `QuadraticLagrangian.hJet`, `jetFrameMatrix`, `legendreFrameMatrix`,
  `IsJacobiSolOn.eq_zero_of_jet_at`, and `linearIndependent_jetFrameMatrix_col_iff_on`: any
  linearly independent family of Jacobi solutions has linearly independent `(2k - 1)`-jet columns
  on `[L.a, L.b]`, and a `2kn`-element fundamental set yields an invertible Wronskian everywhere.

## Source correspondence (`main.tex`)

- §3.2 (Proposition 3.4, L490–499), §4.2 (Theorem 4.7, L835–846), §4.3 (Theorem 4.11, L901–945):
  `legendreB1`, `legendreB2`, `legendreMatrix`, `isUnit_legendreB2`, `isUnit_legendreMatrix`,
  `legendreFrameMatrix_eq_legendreMatrix_mul`, `linearIndependent_jetFrameMatrix_col_iff_on`,
  `isUnit_jetFrameMatrix_of_linearIndependent`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1510_02762

section Helpers

private noncomputable def evalMatCLM {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix p q ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma eq_sum_single {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A

private lemma contDiffOn_matrix_iff {p q : Type*} [Fintype p] [Fintype q]
    {m : ℕ∞ω} {A : ℝ → Matrix p q ℝ} {s : Set ℝ} :
    ContDiffOn ℝ m A s ↔ ∀ i j, ContDiffOn ℝ m (fun t ↦ A t i j) s := by
  classical
  refine ⟨fun h i j ↦ (evalMatCLM i j).contDiff.comp_contDiffOn h, fun h ↦ ?_⟩
  rw [show A = fun t ↦ ∑ i, ∑ j, A t i j • Matrix.single i j (1 : ℝ) from
    funext fun t ↦ eq_sum_single (A t)]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (h i j).smul contDiffOn_const

private lemma contDiffOn_matrix_transpose {p q : Type*} [Fintype p] [Fintype q]
    {m : ℕ∞ω} {A : ℝ → Matrix p q ℝ} {s : Set ℝ} (hA : ContDiffOn ℝ m A s) :
    ContDiffOn ℝ m (fun t ↦ (A t)ᵀ) s :=
  contDiffOn_matrix_iff.2 fun i j ↦ contDiffOn_matrix_iff.1 hA j i

private lemma hasDerivWithinAt_pi_iff {ι : Type*}
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt v v' s t ↔ ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (v' i) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ v' =
      ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' i)) := by
    ext; simp
  rw [hclm]; exact hasFDerivWithinAt_pi

private lemma hasDerivWithinAt_matrix_iff {p q : Type*} [Finite p] [Finite q]
    {X : ℝ → Matrix p q ℝ} {X' : Matrix p q ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' s t ↔ ∀ i j, HasDerivWithinAt (fun τ ↦ X τ i j) (X' i j) s t := by
  classical
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  refine ⟨fun h i j ↦ (evalMatCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [show (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ)) = X from
    funext fun τ ↦ (eq_sum_single (X τ)).symm, ← eq_sum_single X'] at hd

private lemma hasDerivWithinAt_matrix_mulVec {p q : Type*} [Finite p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} {A' : Matrix p q ℝ} {v : ℝ → q → ℝ} {v' : q → ℝ}
    {s : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ v τ) (A' *ᵥ v t + A t *ᵥ v') s t := by
  rw [hasDerivWithinAt_pi_iff]; intro i
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_matrix_iff.1 hA i j).fun_mul (hasDerivWithinAt_pi_iff.1 hv j)

private lemma iteratedDerivWithin_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m r : ℕ) (f : ℝ → E) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin r f s) s x = iteratedDerivWithin (m + r) f s x := by
  have h1 : iteratedDerivWithin r f s = (fun g : ℝ → E ↦ derivWithin g s)^[r] f :=
    funext fun y ↦ iteratedDerivWithin_eq_iterate
  rw [iteratedDerivWithin_eq_iterate, h1, ← Function.iterate_add_apply,
    ← iteratedDerivWithin_eq_iterate]

private lemma contDiffOn_iteratedDerivWithin_of_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m r : ℕ} {f : ℝ → E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ (m + r : ℕ) f s) : ContDiffOn ℝ m (iteratedDerivWithin r f s) s := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs] at hf ⊢
  have hiter : ∀ j, iteratedDerivWithin j (iteratedDerivWithin r f s) s =
      iteratedDerivWithin (j + r) f s := fun j ↦
    funext (iteratedDerivWithin_iteratedDerivWithin j r f s)
  exact ⟨fun j hj ↦ by simpa only [hiter j] using hf.1 (j + r) (by omega),
    fun j hj ↦ by simpa only [hiter j] using hf.2 (j + r) (by omega)⟩

private lemma hasDerivWithinAt_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {r : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin r f (Set.Icc a b))
      (iteratedDerivWithin (r + 1) f (Set.Icc a b) t) (Set.Icc a b) t := by
  have h1 : ContDiffOn ℝ (1 : ℕ) (iteratedDerivWithin r f (Set.Icc a b)) (Set.Icc a b) :=
    contDiffOn_iteratedDerivWithin_of_add (uniqueDiffOn_Icc hab)
      (by simpa only [Nat.add_comm 1 r] using hf)
  simpa only [iteratedDerivWithin_succ] using
    ((h1 t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

private lemma derivWithin_eq_zero_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : ∀ t ∈ Set.Icc a b, f t = 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : derivWithin f (Set.Icc a b) t = 0 := by
  rw [derivWithin_congr (fun τ hτ ↦ hf τ hτ) (hf t ht)]
  exact (hasDerivWithinAt_const t (Set.Icc a b) (0 : E)).derivWithin (uniqueDiffOn_Icc hab t ht)

private lemma isUnit_smul_of_ne_zero {p : Type*} [Fintype p] [DecidableEq p]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix p p ℝ} (hA : IsUnit A) : IsUnit (c • A) := by
  refine ⟨⟨c • A, c⁻¹ • (hA.unit.inv : Matrix p p ℝ), ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hA.unit.mul_inv
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact hA.unit.inv_mul

end Helpers

section DifferentialCoefficients

private noncomputable def diffCoeffOp (a b : ℝ) (k n : ℕ)
    (C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (m : Fin (2 * k)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  derivWithin (C m) (Set.Icc a b) t +
    if 0 < m.1 then C ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ t else 0

private lemma diffCoeffOp_contDiffOn {a b : ℝ} (hab : a < b) (k n : ℕ)
    {C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ m, ContDiffOn ℝ ∞ (C m) (Set.Icc a b)) (m : Fin (2 * k)) :
    ContDiffOn ℝ ∞ (diffCoeffOp a b k n C m) (Set.Icc a b) := by
  refine ((hC m).derivWithin (uniqueDiffOn_Icc hab) (by simp)).add ?_
  by_cases hpos : 0 < m.1
  · simp only [hpos, ↓reduceIte]; exact hC _
  · simp only [hpos, ↓reduceIte]; exact contDiffOn_const

private lemma diffCoeffOp_iter_contDiffOn {a b : ℝ} (hab : a < b) (k n d : ℕ)
    {C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ m, ContDiffOn ℝ ∞ (C m) (Set.Icc a b)) (m : Fin (2 * k)) :
    ContDiffOn ℝ ∞ ((diffCoeffOp a b k n)^[d] C m) (Set.Icc a b) := by
  induction d generalizing m with
  | zero => exact hC m
  | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact diffCoeffOp_contDiffOn hab k n ih m

private lemma diffCoeffOp_eq_zero_of_lt {a b : ℝ} (hab : a < b) (k n : ℕ) {lo : ℕ}
    {C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hlo : ∀ m : Fin (2 * k), m.1 < lo → ∀ t ∈ Set.Icc a b, C m t = 0)
    {m : Fin (2 * k)} (hm : m.1 < lo) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    diffCoeffOp a b k n C m t = 0 := by
  dsimp only [diffCoeffOp]
  have hdv : derivWithin (C m) (Set.Icc a b) t = 0 :=
    derivWithin_eq_zero_of_eqOn hab (hlo m hm) ht
  erw [hdv]
  rw [zero_add]
  by_cases hpos : 0 < m.1
  · simp only [hpos, ↓reduceIte]; exact hlo _ (by dsimp; omega) t ht
  · simp only [hpos, ↓reduceIte]

private lemma diffCoeffOp_iter_eq_zero_of_lt {a b : ℝ} (hab : a < b) (k n : ℕ) {lo d : ℕ}
    (C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hlo : ∀ m : Fin (2 * k), m.1 < lo → ∀ t ∈ Set.Icc a b, C m t = 0)
    {m : Fin (2 * k)} (hm : m.1 < lo) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (diffCoeffOp a b k n)^[d] C m t = 0 := by
  induction d generalizing m t with
  | zero => exact hlo m hm t ht
  | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact diffCoeffOp_eq_zero_of_lt hab k n (fun m' hm' τ hτ ↦ ih hm' hτ) hm ht

private lemma diffCoeffOp_eq_zero_of_gt {a b : ℝ} (hab : a < b) (k n : ℕ) {hi : ℕ}
    {C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hhi : ∀ m : Fin (2 * k), hi < m.1 → ∀ t ∈ Set.Icc a b, C m t = 0)
    {m : Fin (2 * k)} (hm : hi + 1 < m.1) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    diffCoeffOp a b k n C m t = 0 := by
  dsimp only [diffCoeffOp]
  have hdv : derivWithin (C m) (Set.Icc a b) t = 0 :=
    derivWithin_eq_zero_of_eqOn hab (hhi m (by omega)) ht
  erw [hdv]
  rw [zero_add]
  by_cases hpos : 0 < m.1
  · simp only [hpos, ↓reduceIte]; exact hhi _ (by dsimp; omega) t ht
  · omega

private lemma diffCoeffOp_iter_eq_zero_of_gt {a b : ℝ} (hab : a < b) (k n : ℕ) {hi d : ℕ}
    (C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hhi : ∀ m : Fin (2 * k), hi < m.1 → ∀ t ∈ Set.Icc a b, C m t = 0)
    {m : Fin (2 * k)} (hm : hi + d < m.1) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (diffCoeffOp a b k n)^[d] C m t = 0 := by
  induction d generalizing m t with
  | zero => exact hhi m (by simpa using hm) t ht
  | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact diffCoeffOp_eq_zero_of_gt hab k n (fun m' hm' τ hτ ↦ ih hm' hτ) (by omega) ht

private lemma diffCoeffOp_top {a b : ℝ} (hab : a < b) (k n : ℕ) {hi : ℕ}
    (hhi1 : hi + 1 < 2 * k) {C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hhi : ∀ m : Fin (2 * k), hi < m.1 → ∀ t ∈ Set.Icc a b, C m t = 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    diffCoeffOp a b k n C ⟨hi + 1, hhi1⟩ t = C ⟨hi, by omega⟩ t := by
  dsimp only [diffCoeffOp]
  have hdv : derivWithin (C ⟨hi + 1, hhi1⟩) (Set.Icc a b) t = 0 :=
    derivWithin_eq_zero_of_eqOn hab (hhi ⟨hi + 1, hhi1⟩ (by simp)) ht
  erw [hdv]
  simp

private lemma diffCoeffOp_iter_top {a b : ℝ} (hab : a < b) (k n : ℕ) {hi d : ℕ}
    (hbound : hi + d < 2 * k) (C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hhi : ∀ m : Fin (2 * k), hi < m.1 → ∀ t ∈ Set.Icc a b, C m t = 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (diffCoeffOp a b k n)^[d] C ⟨hi + d, hbound⟩ t = C ⟨hi, by omega⟩ t := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply']
      have htop := diffCoeffOp_top hab k n (hi := hi + d) hbound
        (fun m' hm' τ hτ ↦ diffCoeffOp_iter_eq_zero_of_gt hab k n C hhi hm' hτ) ht
      rw [show (⟨hi + (d + 1), hbound⟩ : Fin (2 * k)) = ⟨hi + d + 1, hbound⟩ from rfl]
      rw [htop, ih (by omega)]

private lemma hasDerivWithinAt_sum_mulVec {a b : ℝ} (hab : a < b) {k n : ℕ} (hk : 1 ≤ k)
    {C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ m, ContDiffOn ℝ ∞ (C m) (Set.Icc a b))
    (hlast : ∀ t ∈ Set.Icc a b, C ⟨2 * k - 1, by omega⟩ t = 0)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) h (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt
      (fun τ ↦ ∑ m : Fin (2 * k), C m τ *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) τ)
      (∑ m : Fin (2 * k),
        diffCoeffOp a b k n C m t *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) t)
      (Set.Icc a b) t := by
  have hd_each : ∀ m : Fin (2 * k),
      HasDerivWithinAt (fun τ ↦ C m τ *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) τ)
        (derivWithin (C m) (Set.Icc a b) t *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) t +
          C m t *ᵥ iteratedDerivWithin (m.1 + 1) h (Set.Icc a b) t)
        (Set.Icc a b) t := fun m ↦ by
    have hm := m.2
    have hCm : HasDerivWithinAt (C m) (derivWithin (C m) (Set.Icc a b) t) (Set.Icc a b) t :=
      (((hC m) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hhm := hasDerivWithinAt_iteratedDerivWithin hab (r := m.1)
      (hh.of_le (Nat.cast_le.mpr (by omega))) ht
    exact hasDerivWithinAt_matrix_mulVec hCm hhm
  refine (HasDerivWithinAt.fun_sum fun m _ ↦ hd_each m).congr_deriv ?_
  simp only [Finset.sum_add_distrib, diffCoeffOp, Matrix.add_mulVec]
  congr 1
  let e : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
  have h1 : (∑ m : Fin (2 * k), C m t *ᵥ iteratedDerivWithin (m.1 + 1) h (Set.Icc a b) t) =
      ∑ r : Fin (2 * k - 1),
        C ⟨r.1, by have := r.2; omega⟩ t *ᵥ iteratedDerivWithin (r.1 + 1) h (Set.Icc a b) t := by
    rw [← Fintype.sum_equiv e (fun i ↦ C (e i) t *ᵥ
      iteratedDerivWithin ((e i).1 + 1) h (Set.Icc a b) t)
      (fun m ↦ C m t *ᵥ iteratedDerivWithin (m.1 + 1) h (Set.Icc a b) t) (fun _ ↦ rfl)]
    rw [Fin.sum_univ_castSucc]
    have h0 : C (e (Fin.last (2 * k - 1))) t *ᵥ
        iteratedDerivWithin ((e (Fin.last (2 * k - 1))).1 + 1) h (Set.Icc a b) t = 0 := by
      have he : e (Fin.last (2 * k - 1)) = ⟨2 * k - 1, by omega⟩ := Fin.ext rfl
      rw [he, hlast t ht, Matrix.zero_mulVec]
    rw [h0, add_zero]
    rfl
  have h2 : (∑ m : Fin (2 * k),
        (if 0 < m.1 then C ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ t else 0) *ᵥ
          iteratedDerivWithin m.1 h (Set.Icc a b) t) =
      ∑ r : Fin (2 * k - 1),
        C ⟨r.1, by have := r.2; omega⟩ t *ᵥ iteratedDerivWithin (r.1 + 1) h (Set.Icc a b) t := by
    rw [← Fintype.sum_equiv e (fun i ↦ (if 0 < (e i).1 then
        C ⟨(e i).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (e i).2⟩ t else 0) *ᵥ
        iteratedDerivWithin (e i).1 h (Set.Icc a b) t)
      (fun m ↦ (if 0 < m.1 then
        C ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ t else 0) *ᵥ
        iteratedDerivWithin m.1 h (Set.Icc a b) t) (fun _ ↦ rfl)]
    rw [Fin.sum_univ_succ]
    have h0 : (if 0 < (e 0).1 then
        C ⟨(e 0).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (e 0).2⟩ t else 0) *ᵥ
        iteratedDerivWithin (e 0).1 h (Set.Icc a b) t = 0 := by
      simp [e, Matrix.zero_mulVec]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpos : 0 < (e r.succ).1 := by simp [e]
    simp only [hpos, ↓reduceIte]
    rfl
  exact h1.trans h2.symm

private lemma iteratedDerivWithin_sum_mulVec {a b : ℝ} (hab : a < b) {k n hi d : ℕ} (hk : 1 ≤ k)
    (hbound : hi + d < 2 * k) (C : Fin (2 * k) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ m, ContDiffOn ℝ ∞ (C m) (Set.Icc a b))
    (hhi : ∀ m : Fin (2 * k), hi < m.1 → ∀ t ∈ Set.Icc a b, C m t = 0)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) h (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin d
        (fun τ ↦ ∑ m : Fin (2 * k), C m τ *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) τ)
        (Set.Icc a b) t =
      ∑ m : Fin (2 * k),
        (diffCoeffOp a b k n)^[d] C m t *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) t := by
  induction d generalizing t with
  | zero => simp [iteratedDerivWithin_zero]
  | succ d ih =>
      rw [iteratedDerivWithin_succ]
      have heq : Set.EqOn
          (iteratedDerivWithin d (fun τ ↦
            ∑ m : Fin (2 * k), C m τ *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) τ)
            (Set.Icc a b))
          (fun τ ↦ ∑ m : Fin (2 * k),
            (diffCoeffOp a b k n)^[d] C m τ *ᵥ iteratedDerivWithin m.1 h (Set.Icc a b) τ)
          (Set.Icc a b) := fun τ hτ ↦ ih (by omega) hτ
      rw [derivWithin_congr heq (heq ht)]
      have hlast : ∀ τ ∈ Set.Icc a b,
          (diffCoeffOp a b k n)^[d] C ⟨2 * k - 1, by omega⟩ τ = 0 :=
        fun τ hτ ↦ diffCoeffOp_iter_eq_zero_of_gt hab k n C hhi (by dsimp; omega) hτ
      have hd := hasDerivWithinAt_sum_mulVec hab hk
        (diffCoeffOp_iter_contDiffOn hab k n d hC) hlast hh ht
      rw [hd.derivWithin (uniqueDiffOn_Icc hab t ht), Function.iterate_succ_apply']

end DifferentialCoefficients

section LegendreCoefficients

variable {k n : ℕ}

/-- Matrix coefficient of `h^(m)(t)` in `L.partialQ h j t`. -/
noncomputable def QuadraticLagrangian.partialQCoeff (L : QuadraticLagrangian k n)
    (j : Fin (k + 1)) (m : Fin (2 * k)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (if m.1 = j.1 then L.diagCoeff j t else 0) +
  (if hpos : 0 < j.1 ∧ m.1 + 1 = j.1 then (L.offCoeff ⟨j.1 - 1, by omega⟩ t)ᵀ else 0) +
  (if hlt : j.1 < k ∧ m.1 = j.1 + 1 then L.offCoeff ⟨j.1, hlt.1⟩ t else 0)

private lemma partialQCoeff_contDiffOn (L : QuadraticLagrangian k n)
    (j : Fin (k + 1)) (m : Fin (2 * k)) :
    ContDiffOn ℝ ∞ (L.partialQCoeff j m) (Set.Icc L.a L.b) := by
  change ContDiffOn ℝ ∞ (fun t ↦
    (if m.1 = j.1 then L.diagCoeff j t else 0) +
    (if hpos : 0 < j.1 ∧ m.1 + 1 = j.1 then (L.offCoeff ⟨j.1 - 1, by omega⟩ t)ᵀ else 0) +
    (if hlt : j.1 < k ∧ m.1 = j.1 + 1 then L.offCoeff ⟨j.1, hlt.1⟩ t else 0)) (Set.Icc L.a L.b)
  refine (ContDiffOn.add ?_ ?_).add ?_
  · split_ifs
    · exact L.diagCoeff_smooth j
    · exact contDiffOn_const
  · split_ifs
    · exact contDiffOn_matrix_transpose (L.offCoeff_smooth _)
    · exact contDiffOn_const
  · split_ifs
    · exact L.offCoeff_smooth _
    · exact contDiffOn_const

private lemma partialQCoeff_eq_zero_of_lt (L : QuadraticLagrangian k n)
    (j : Fin (k + 1)) {m : Fin (2 * k)} (hm : m.1 + 1 < j.1) (t : ℝ) :
    L.partialQCoeff j m t = 0 := by
  dsimp only [QuadraticLagrangian.partialQCoeff]
  split_ifs <;> try omega
  simp

private lemma partialQCoeff_eq_zero_of_gt_last (L : QuadraticLagrangian k n)
    {m : Fin (2 * k)} (hm : k < m.1) (t : ℝ) :
    L.partialQCoeff ⟨k, Nat.lt_succ_self k⟩ m t = 0 := by
  dsimp only [QuadraticLagrangian.partialQCoeff]
  split_ifs <;> try omega
  simp

private lemma partialQCoeff_eq_zero_of_gt_lt (L : QuadraticLagrangian k n)
    {j : Fin (k + 1)} {m : Fin (2 * k)} (hm : j.1 + 1 < m.1) (t : ℝ) :
    L.partialQCoeff j m t = 0 := by
  dsimp only [QuadraticLagrangian.partialQCoeff]
  split_ifs <;> try omega
  simp

private lemma partialQCoeff_last (L : QuadraticLagrangian k n) (t : ℝ) :
    L.partialQCoeff ⟨k, Nat.lt_succ_self k⟩ ⟨k, by have := L.hk; omega⟩ t =
      L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t := by
  dsimp only [QuadraticLagrangian.partialQCoeff]
  split_ifs <;> try omega
  simp

private lemma partialQ_eq_sum_partialQCoeff (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (j : Fin (k + 1)) (t : ℝ) :
    L.partialQ h j t = ∑ m : Fin (2 * k), L.partialQCoeff j m t *ᵥ
      iteratedDerivWithin m.1 h (Set.Icc L.a L.b) t := by
  have hk := L.hk
  have hj := j.2
  simp only [QuadraticLagrangian.partialQCoeff, Matrix.add_mulVec, Finset.sum_add_distrib]
  have s1 : (∑ m : Fin (2 * k), (if m.1 = j.1 then L.diagCoeff j t else 0) *ᵥ
        iteratedDerivWithin m.1 h (Set.Icc L.a L.b) t) =
      L.diagCoeff j t *ᵥ iteratedDerivWithin j.1 h (Set.Icc L.a L.b) t := by
    rw [Finset.sum_eq_single ⟨j.1, by omega⟩ (fun m _ hm ↦ by
      have hne : m.1 ≠ j.1 := fun e ↦ hm (Fin.ext e)
      simp [hne, Matrix.zero_mulVec]) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    simp
  have s2 : (∑ m : Fin (2 * k), (if hpos : 0 < j.1 ∧ m.1 + 1 = j.1 then
        (L.offCoeff ⟨j.1 - 1, by omega⟩ t)ᵀ else 0) *ᵥ
        iteratedDerivWithin m.1 h (Set.Icc L.a L.b) t) =
      if hpos : 0 < j.1 then (L.offCoeff ⟨j.1 - 1, by omega⟩ t)ᵀ *ᵥ
        iteratedDerivWithin (j.1 - 1) h (Set.Icc L.a L.b) t else 0 := by
    by_cases hpos : 0 < j.1
    · simp only [hpos, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩ (fun m _ hm ↦ by
        split_ifs with hcond
        · exfalso; exact hm (Fin.ext (by dsimp; omega))
        · simp [Matrix.zero_mulVec]) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
      split_ifs with hcond
      · rfl
      · exfalso; simp_all; omega
    · simp only [hpos, false_and, ↓reduceDIte, Matrix.zero_mulVec, Finset.sum_const_zero]
  have s3 : (∑ m : Fin (2 * k), (if hlt : j.1 < k ∧ m.1 = j.1 + 1 then
        L.offCoeff ⟨j.1, hlt.1⟩ t else 0) *ᵥ
        iteratedDerivWithin m.1 h (Set.Icc L.a L.b) t) =
      if hlt : j.1 < k then L.offCoeff ⟨j.1, hlt⟩ t *ᵥ
        iteratedDerivWithin (j.1 + 1) h (Set.Icc L.a L.b) t else 0 := by
    by_cases hlt : j.1 < k
    · simp only [hlt, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1 + 1, by omega⟩ (fun m _ hm ↦ by
        split_ifs with hcond
        · exfalso; exact hm (Fin.ext (by dsimp; omega))
        · simp [Matrix.zero_mulVec]) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
      split_ifs with hcond
      · rfl
      · exfalso; simp_all
    · simp only [hlt, false_and, ↓reduceDIte, Matrix.zero_mulVec, Finset.sum_const_zero]
  rw [s1, s2, s3, QuadraticLagrangian.partialQ_def]

/-- Linear matrix coefficient of `h^(m)(t)` in `L.legendreZ h t (p, _)`. -/
noncomputable def QuadraticLagrangian.legendreZCoeff (L : QuadraticLagrangian k n)
    (p : Fin k) (m : Fin (2 * k)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin (k + 1), if p.1 + 1 ≤ j.1 then
    (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
      (diffCoeffOp L.a L.b k n)^[j.1 - (p.1 + 1)] (L.partialQCoeff j) m t
  else 0

/-- Smoothness (`C^∞`) of `L.legendreZCoeff p m` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_legendreZCoeff (L : QuadraticLagrangian k n)
    (p : Fin k) (m : Fin (2 * k)) :
    ContDiffOn ℝ ∞ (L.legendreZCoeff p m) (Set.Icc L.a L.b) := by
  refine ContDiffOn.sum fun j _ ↦ ?_
  split_ifs
  · exact (diffCoeffOp_iter_contDiffOn L.hab k n _ (partialQCoeff_contDiffOn L j) m).const_smul _
  · exact contDiffOn_const

/-- Lower-triangular vanishing: `L.legendreZCoeff p m t = 0` for `m < p`. -/
lemma QuadraticLagrangian.legendreZCoeff_eq_zero_of_lt (L : QuadraticLagrangian k n)
    (p : Fin k) {m : Fin (2 * k)} (hm : m.1 < p.1) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreZCoeff p m t = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hle : p.1 + 1 ≤ j.1
  · simp only [hle, ↓reduceIte]
    have h0 := diffCoeffOp_iter_eq_zero_of_lt L.hab k n (lo := p.1) (d := j.1 - (p.1 + 1))
      (L.partialQCoeff j) (fun m' hm' _ _ ↦ partialQCoeff_eq_zero_of_lt L j (by omega) _)
      (m := m) hm ht
    rw [h0, smul_zero]
  · simp [hle]

/-- Anti-lower-triangular vanishing: `L.legendreZCoeff p m t = 0` for `m > 2k - 1 - p`. -/
lemma QuadraticLagrangian.legendreZCoeff_eq_zero_of_gt (L : QuadraticLagrangian k n)
    (p : Fin k) {m : Fin (2 * k)} (hm : 2 * k - 1 - p.1 < m.1)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreZCoeff p m t = 0 := by
  have hk := L.hk
  have hp := p.2
  have hm2 := m.2
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj2 := j.2
  by_cases hle : p.1 + 1 ≤ j.1
  · simp only [hle, ↓reduceIte]
    by_cases hjk : j.1 = k
    · have hjf : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have h0 := diffCoeffOp_iter_eq_zero_of_gt L.hab k n (hi := k) (d := j.1 - (p.1 + 1))
        (L.partialQCoeff j)
        (fun m' hm' _ _ ↦ by rw [hjf]; exact partialQCoeff_eq_zero_of_gt_last L hm' _)
        (m := m) (by omega) ht
      rw [h0, smul_zero]
    · have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) hjk
      have h0 := diffCoeffOp_iter_eq_zero_of_gt L.hab k n (hi := j.1 + 1) (d := j.1 - (p.1 + 1))
        (L.partialQCoeff j) (fun m' hm' _ _ ↦ partialQCoeff_eq_zero_of_gt_lt L hm' _)
        (m := m) (by omega) ht
      rw [h0, smul_zero]
  · simp [hle]

/-- Anti-diagonal formula: `L.legendreZCoeff p ⟨2k - 1 - p, _⟩ t = (-1)^{k - 1 - p} M_{kk}(t)`. -/
lemma QuadraticLagrangian.legendreZCoeff_antiDiag (L : QuadraticLagrangian k n)
    (p : Fin k) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreZCoeff p ⟨2 * k - 1 - p.1, by have := L.hk; have := p.2; omega⟩ t =
      (-1 : ℝ) ^ (k - 1 - p.1) • L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t := by
  have hk := L.hk
  have hp := p.2
  let jk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hlt : 2 * k - 1 - p.1 < 2 * k := by omega
  have hsum : ∀ j : Fin (k + 1), (if p.1 + 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
        (diffCoeffOp L.a L.b k n)^[j.1 - (p.1 + 1)] (L.partialQCoeff j)
          ⟨2 * k - 1 - p.1, hlt⟩ t else 0) =
      if j = jk then (-1 : ℝ) ^ (k - 1 - p.1) • L.diagCoeff jk t else 0 := fun j ↦ by
    have hj := j.2
    by_cases hjk : j = jk
    · subst hjk
      have hle : p.1 + 1 ≤ jk.1 := by dsimp [jk]; exact p.2
      simp only [hle, ↓reduceIte]
      have hbd : k + (jk.1 - (p.1 + 1)) < 2 * k := by dsimp [jk]; omega
      have htop := diffCoeffOp_iter_top L.hab k n (hi := k) (d := jk.1 - (p.1 + 1)) hbd
        (L.partialQCoeff jk) (fun m' hm' _ _ ↦ partialQCoeff_eq_zero_of_gt_last L hm' _) ht
      have heqm : (⟨2 * k - 1 - p.1, hlt⟩ : Fin (2 * k)) = ⟨k + (jk.1 - (p.1 + 1)), hbd⟩ := by
        ext; dsimp [jk]; omega
      rw [heqm, htop, partialQCoeff_last L]
      congr 1; congr 1; dsimp [jk]; omega
    · have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun e ↦ hjk (Fin.ext e)
      simp only [hjk, ↓reduceIte]
      by_cases hle : p.1 + 1 ≤ j.1
      · simp only [hle, ↓reduceIte]
        have h0 := diffCoeffOp_iter_eq_zero_of_gt L.hab k n (hi := j.1 + 1) (d := j.1 - (p.1 + 1))
          (L.partialQCoeff j) (fun m' hm' _ _ ↦ partialQCoeff_eq_zero_of_gt_lt L hm' _)
          (m := ⟨2 * k - 1 - p.1, hlt⟩) (by dsimp; omega) ht
        rw [h0, smul_zero]
      · simp [hle]
  rw [QuadraticLagrangian.legendreZCoeff, Finset.sum_congr rfl fun j _ ↦ hsum j]
  simp [jk]

/-- Linear representation of `L.legendreZ h t` in terms of the `(2k - 1)`-jet of `h`. -/
theorem QuadraticLagrangian.legendreZ_eq_sum_legendreZCoeff (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) h (Set.Icc L.a L.b))
    (p : Fin k) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (fun c ↦ L.legendreZ h t (p, c)) =
      ∑ m : Fin (2 * k),
        L.legendreZCoeff p m t *ᵥ iteratedDerivWithin m.1 h (Set.Icc L.a L.b) t := by
  have hterm : ∀ j : Fin (k + 1), (if p.1 + 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
        iteratedDerivWithin (j.1 - (p.1 + 1)) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) =
      ∑ m : Fin (2 * k), (if p.1 + 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
        (diffCoeffOp L.a L.b k n)^[j.1 - (p.1 + 1)] (L.partialQCoeff j) m t else 0) *ᵥ
        iteratedDerivWithin m.1 h (Set.Icc L.a L.b) t := fun j ↦ by
    by_cases hle : p.1 + 1 ≤ j.1
    · simp only [hle, ↓reduceIte, Matrix.smul_mulVec]
      rw [← Finset.smul_sum]
      congr 1
      rw [show L.partialQ h j = fun τ ↦ ∑ m : Fin (2 * k),
        L.partialQCoeff j m τ *ᵥ iteratedDerivWithin m.1 h (Set.Icc L.a L.b) τ from
          funext (partialQ_eq_sum_partialQCoeff L h j)]
      by_cases hjk : j.1 = k
      · have hjf : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
        have hbd : k + (j.1 - (p.1 + 1)) < 2 * k := by omega
        exact iteratedDerivWithin_sum_mulVec L.hab L.hk (hi := k) (d := j.1 - (p.1 + 1)) hbd
          (L.partialQCoeff j) (partialQCoeff_contDiffOn L j)
          (fun m' hm' _ _ ↦ by rw [hjf]; exact partialQCoeff_eq_zero_of_gt_last L hm' _) hh ht
      · have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) hjk
        have hbd : (j.1 + 1) + (j.1 - (p.1 + 1)) < 2 * k := by omega
        exact iteratedDerivWithin_sum_mulVec L.hab L.hk (hi := j.1 + 1) (d := j.1 - (p.1 + 1)) hbd
          (L.partialQCoeff j) (partialQCoeff_contDiffOn L j)
          (fun m' hm' _ _ ↦ partialQCoeff_eq_zero_of_gt_lt L hm' _) hh ht
    · simp [hle, Matrix.zero_mulVec]
  ext c
  rw [QuadraticLagrangian.legendreZ_def]
  dsimp only
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
  simp_rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_apply, ← Matrix.sum_mulVec]; rfl

end LegendreCoefficients

section BlockMatrixAndJetFrame

variable {k n : ℕ}

/-- Upper-triangular `kn × kn` block `B₁(t)` relating `z` to `(h, ..., h^(k-1))`. -/
noncomputable def QuadraticLagrangian.legendreB1 (L : QuadraticLagrangian k n) (t : ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  Matrix.of fun (p, r) (q, c) ↦ L.legendreZCoeff p ⟨q.1, by have := q.2; omega⟩ t r c

/-- Anti-upper-triangular `kn × kn` block `B₂(t)` relating `z` to `(h^(k), ..., h^(2k-1))`. -/
noncomputable def QuadraticLagrangian.legendreB2 (L : QuadraticLagrangian k n) (t : ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  Matrix.of fun (p, r) (q, c) ↦
    L.legendreZCoeff p ⟨k + q.1, by have := q.2; omega⟩ t r c

/-- Full `2kn × 2kn` Legendre-to-jet matrix `[[I, 0], [B₁(t), B₂(t)]]`. -/
noncomputable def QuadraticLagrangian.legendreMatrix (L : QuadraticLagrangian k n) (t : ℝ) :
    Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ℝ :=
  Matrix.fromBlocks 1 0 (L.legendreB1 t) (L.legendreB2 t)

/-- `C^∞` smoothness of `L.legendreB1` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_legendreB1 (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ L.legendreB1 (Set.Icc L.a L.b) := by
  rw [contDiffOn_matrix_iff]; rintro ⟨p, r⟩ ⟨q, c⟩
  exact contDiffOn_matrix_iff.1 (L.contDiffOn_legendreZCoeff p ⟨q.1, by have := q.2; omega⟩) r c

/-- `C^∞` smoothness of `L.legendreB2` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_legendreB2 (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ L.legendreB2 (Set.Icc L.a L.b) := by
  rw [contDiffOn_matrix_iff]; rintro ⟨p, r⟩ ⟨q, c⟩
  exact contDiffOn_matrix_iff.1 (L.contDiffOn_legendreZCoeff p ⟨k + q.1, by have := q.2; omega⟩) r c

/-- `C^∞` smoothness of `L.legendreMatrix` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_legendreMatrix (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ L.legendreMatrix (Set.Icc L.a L.b) := by
  rw [contDiffOn_matrix_iff]; rintro (i | i) (j | j)
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_matrix_iff.1 L.contDiffOn_legendreB1 i j
  · exact contDiffOn_matrix_iff.1 L.contDiffOn_legendreB2 i j

/-- `L.legendreB1 t` vanishes strictly below the block diagonal (`q < p`). -/
lemma QuadraticLagrangian.legendreB1_block_eq_zero (L : QuadraticLagrangian k n)
    {p q : Fin k} (hpq : q.1 < p.1) (r c : Fin n) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreB1 t (p, r) (q, c) = 0 := by
  dsimp only [QuadraticLagrangian.legendreB1, Matrix.of_apply]
  rw [L.legendreZCoeff_eq_zero_of_lt p hpq ht]; rfl

/-- `L.legendreB2 t` vanishes strictly below the block anti-diagonal (`p + q > k - 1`). -/
lemma QuadraticLagrangian.legendreB2_block_eq_zero (L : QuadraticLagrangian k n)
    {p q : Fin k} (hpq : k - 1 < p.1 + q.1) (r c : Fin n) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreB2 t (p, r) (q, c) = 0 := by
  dsimp only [QuadraticLagrangian.legendreB2, Matrix.of_apply]
  rw [L.legendreZCoeff_eq_zero_of_gt p (by dsimp; omega) ht]; rfl

/-- Anti-diagonal block of `L.legendreB2 t` is `(-1)^{k - 1 - p} M_{kk}(t)`. -/
lemma QuadraticLagrangian.legendreB2_antiDiag (L : QuadraticLagrangian k n)
    {p q : Fin k} (hpq : p.1 + q.1 = k - 1) (r c : Fin n) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreB2 t (p, r) (q, c) =
      ((-1 : ℝ) ^ (k - 1 - p.1) • L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) r c := by
  dsimp only [QuadraticLagrangian.legendreB2, Matrix.of_apply]
  have heq : (⟨k + q.1, by have := q.2; omega⟩ : Fin (2 * k)) =
      ⟨2 * k - 1 - p.1, by have := L.hk; have := p.2; omega⟩ := by
    ext; dsimp; have := L.hk; omega
  rw [heq, L.legendreZCoeff_antiDiag p ht]

/-- Invertibility of `L.legendreB2 t` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.isUnit_legendreB2 (L : QuadraticLagrangian k n)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) : IsUnit (L.legendreB2 t) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hmv
  let v := v₁ - v₂
  have hv0 : L.legendreB2 t *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, hmv, sub_self]
  have hver : ∀ r : ℕ, ∀ (hr : r < k), ∀ c : Fin n, v (⟨r, hr⟩, c) = 0 := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
        intro hr
        let p : Fin k := ⟨k - 1 - r, by omega⟩
        let q₀ : Fin k := ⟨r, hr⟩
        have hpq₀ : p.1 + q₀.1 = k - 1 := by dsimp [p, q₀]; omega
        have hrow : ∀ c : Fin n, (((-1 : ℝ) ^ (k - 1 - p.1) •
            L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) *ᵥ (fun d ↦ v (q₀, d))) c = 0 := fun c ↦ by
          have h0 := congrFun hv0 (p, c)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at h0 ⊢
          have hsum : ∑ q : Fin k, ∑ d : Fin n, L.legendreB2 t (p, c) (q, d) * v (q, d) =
              ∑ d : Fin n, L.legendreB2 t (p, c) (q₀, d) * v (q₀, d) := by
            refine Finset.sum_eq_single q₀ (fun q _ hne ↦ Finset.sum_eq_zero fun d _ ↦ ?_)
              (by simp)
            by_cases hlt : q.1 < r
            · rw [ih q.1 hlt q.2 d, mul_zero]
            · have hgt : r < q.1 := Nat.lt_of_le_of_ne (Nat.not_lt.1 hlt)
                fun e ↦ hne (Fin.ext e.symm)
              rw [L.legendreB2_block_eq_zero (by dsimp [p]; omega) c d ht, zero_mul]
          rw [hsum] at h0
          simpa [Matrix.mulVec, dotProduct, L.legendreB2_antiDiag hpq₀ c _ ht] using h0
        have hu : IsUnit ((-1 : ℝ) ^ (k - 1 - p.1) • L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) :=
          isUnit_smul_of_ne_zero (pow_ne_zero _ (by norm_num)) (L.top_isUnit ht)
        have hrow' : (((-1 : ℝ) ^ (k - 1 - p.1) • L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) *ᵥ
            (fun d ↦ v (q₀, d))) =
            ((-1 : ℝ) ^ (k - 1 - p.1) • L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) *ᵥ 0 := by
          ext c; rw [hrow c, Matrix.mulVec_zero]; rfl
        exact fun c ↦ congrFun (Matrix.mulVec_injective_of_isUnit hu hrow') c
  have : v = 0 := by ext ⟨⟨r, hr⟩, c⟩; exact hver r hr c
  exact sub_eq_zero.1 this

/-- Invertibility of the full Legendre-to-jet matrix `L.legendreMatrix t` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.isUnit_legendreMatrix (L : QuadraticLagrangian k n)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) : IsUnit (L.legendreMatrix t) := by
  have hu := L.isUnit_legendreB2 ht
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  let M := L.legendreMatrix t
  let N := Matrix.fromBlocks (1 : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ) 0
    (-(L.legendreB2 t)⁻¹ * L.legendreB1 t) (L.legendreB2 t)⁻¹
  have hMN : M * N = 1 := by
    simp only [M, N, QuadraticLagrangian.legendreMatrix, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ hdet, ← Matrix.fromBlocks_one]
    congr 1
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, add_neg_cancel]
  have hNM : N * M = 1 := by
    simp only [M, N, QuadraticLagrangian.legendreMatrix, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.nonsing_inv_mul _ hdet, ← Matrix.fromBlocks_one]
    congr 1
    rw [Matrix.neg_mul, neg_add_cancel]
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-- The `(2k - 1)`-jet column vector `(h(t), ..., h^(2k-1)(t))` split into lower `0..k-1` and upper
`k..2k-1` blocks. -/
noncomputable def QuadraticLagrangian.hJet (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ :=
  Sum.elim (fun (p, c) ↦ iteratedDerivWithin p.1 h (Set.Icc L.a L.b) t c)
    (fun (r, c) ↦ iteratedDerivWithin (k + r.1) h (Set.Icc L.a L.b) t c)

/-- Unfolded definition of `QuadraticLagrangian.hJet`. -/
lemma QuadraticLagrangian.hJet_def (L : QuadraticLagrangian k n) (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.hJet h t = Sum.elim (fun (p, c) ↦ iteratedDerivWithin p.1 h (Set.Icc L.a L.b) t c)
      (fun (r, c) ↦ iteratedDerivWithin (k + r.1) h (Set.Icc L.a L.b) t c) := by rfl

/-- Factorization `Sum.elim (L.legendreY h t) (L.legendreZ h t) = L.legendreMatrix t *ᵥ L.hJet h t`
for every `C^{2k}` curve `h` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.legendreTransform_eq_legendreMatrix_mulVec
    (L : QuadraticLagrangian k n) {h : ℝ → Fin n → ℝ}
    (hh : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) h (Set.Icc L.a L.b))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    Sum.elim (L.legendreY h t) (L.legendreZ h t) = L.legendreMatrix t *ᵥ L.hJet h t := by
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
  ext (⟨p, r⟩ | ⟨p, r⟩)
  · simp [QuadraticLagrangian.legendreMatrix, Matrix.fromBlocks_mulVec, hJet_def,
      Matrix.one_mulVec, QuadraticLagrangian.legendreY_apply]
  · simp only [Sum.elim_inr, QuadraticLagrangian.legendreMatrix, Matrix.fromBlocks_mulVec]
    change L.legendreZ h t (p, r) = (L.legendreB1 t *ᵥ fun (q, c) ↦
        iteratedDerivWithin q.1 h (Set.Icc L.a L.b) t c) (p, r) +
      (L.legendreB2 t *ᵥ fun (q, c) ↦
        iteratedDerivWithin (k + q.1) h (Set.Icc L.a L.b) t c) (p, r)
    rw [congrFun (L.legendreZ_eq_sum_legendreZCoeff hh p ht) r]
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
    rw [← Fintype.sum_equiv e (fun i ↦ ∑ c : Fin n,
      L.legendreZCoeff p (e i) t r c * iteratedDerivWithin (e i).1 h (Set.Icc L.a L.b) t c)
      (fun m ↦ ∑ c : Fin n,
        L.legendreZCoeff p m t r c * iteratedDerivWithin m.1 h (Set.Icc L.a L.b) t c)
      (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl

/-- Jet-uniqueness for Jacobi solutions: if `h` solves `L.IsJacobiSolOn h` and its
`(2k - 1)`-jet vanishes at a single point `t₀ ∈ [L.a, L.b]`, then `h ≡ 0` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.IsJacobiSolOn.eq_zero_of_jet_at (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hsol : L.IsJacobiSolOn h) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc L.a L.b)
    (hjet : ∀ m < 2 * k, iteratedDerivWithin m h (Set.Icc L.a L.b) t₀ = 0)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) : h t = 0 := by
  have hk := L.hk
  have hj0 : L.hJet h t₀ = 0 := by
    ext (⟨p, c⟩ | ⟨r, c⟩)
    · have hp := p.2
      simp [hJet_def, hjet p.1 (by omega)]
    · have hr := r.2
      simp [hJet_def, hjet (k + r.1) (by omega)]
  have h2k : ((2 * k : ℕ) : ℕ∞ω) = 2 * k := by push_cast; rfl
  have hsm : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) h (Set.Icc L.a L.b) :=
    h2k ▸ ((L.isJacobiSolOn_iff h).1 hsol).1
  have hleg0 := L.legendreTransform_eq_legendreMatrix_mulVec hsm ht₀
  rw [hj0, Matrix.mulVec_zero] at hleg0
  have hy0 : L.legendreY h t₀ = 0 := funext fun p ↦ congrFun hleg0 (Sum.inl p)
  have hz0 : L.legendreZ h t₀ = 0 := funext fun p ↦ congrFun hleg0 (Sum.inr p)
  have hY0 := ((hsol.isHamiltonianSolOn L).eq_zero_of_at L ht₀ hy0 hz0 ht).1
  ext c
  have h0 := congrFun hY0 (⟨0, L.hk⟩, c)
  rwa [L.legendreY_apply, iteratedDerivWithin_zero] at h0

/-- The `(2k - 1)`-jet matrix `(A(t) | A'(t) | ... | A^{(2k-1)}(t))` of a family `h` of
`ℝⁿ`-valued curves, stacked vertically by derivative order `0..2k-1`. -/
noncomputable def QuadraticLagrangian.jetFrameMatrix (L : QuadraticLagrangian k n) {ι : Type*}
    (h : ι → ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ι ℝ :=
  Matrix.of fun i q ↦ L.hJet (h q) t i

/-- Unfolded formula for `QuadraticLagrangian.jetFrameMatrix`. -/
lemma QuadraticLagrangian.jetFrameMatrix_def (L : QuadraticLagrangian k n) {ι : Type*}
    (h : ι → ℝ → Fin n → ℝ) (t : ℝ) :
    L.jetFrameMatrix h t = Matrix.of fun i q ↦ L.hJet (h q) t i := by rfl

/-- `C^∞` smoothness of `L.jetFrameMatrix h` on `[L.a, L.b]` when each `h q` is `C^∞`. -/
lemma QuadraticLagrangian.contDiffOn_jetFrameMatrix (L : QuadraticLagrangian k n) {ι : Type*}
    [Fintype ι] (h : ι → ℝ → Fin n → ℝ) (hh : ∀ q, ContDiffOn ℝ ∞ (h q) (Set.Icc L.a L.b)) :
    ContDiffOn ℝ ∞ (L.jetFrameMatrix h) (Set.Icc L.a L.b) := by
  have hiter : ∀ q r, ContDiffOn ℝ ∞ (iteratedDerivWithin r (h q) (Set.Icc L.a L.b))
      (Set.Icc L.a L.b) := fun q r ↦ by
    rw [contDiffOn_infty]; intro m
    exact contDiffOn_iteratedDerivWithin_of_add L.uniqueDiffOn
      ((hh q).of_le (by exact_mod_cast (le_top : (m + r : ℕ∞) ≤ ⊤)))
  rw [contDiffOn_matrix_iff]; rintro (⟨p, c⟩ | ⟨r, c⟩) q
  · exact contDiffOn_pi.1 (hiter q p.1) c
  · exact contDiffOn_pi.1 (hiter q (k + r.1)) c

/-- The `2kn × |ι|` Legendre transform matrix of a family `h` of curves. -/
noncomputable def QuadraticLagrangian.legendreFrameMatrix (L : QuadraticLagrangian k n)
    {ι : Type*} (h : ι → ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ι ℝ :=
  Matrix.of fun i q ↦ Sum.elim (L.legendreY (h q) t) (L.legendreZ (h q) t) i

/-- Matrix factorization `L.legendreFrameMatrix h t = L.legendreMatrix t * L.jetFrameMatrix h t`. -/
theorem QuadraticLagrangian.legendreFrameMatrix_eq_legendreMatrix_mul
    (L : QuadraticLagrangian k n) {ι : Type*} (h : ι → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreFrameMatrix h t = L.legendreMatrix t * L.jetFrameMatrix h t := by
  ext i q
  have hcol := congrFun (L.legendreTransform_eq_legendreMatrix_mulVec (hh q) ht) i
  simpa [QuadraticLagrangian.legendreFrameMatrix, QuadraticLagrangian.jetFrameMatrix,
    Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol

/-- Propagator evolution `L.legendreFrameMatrix h t = L.hamPropagator t t₀ * ...` for any family
`h` of Jacobi solutions on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.legendreFrameMatrix_eq_hamPropagator_mul
    (L : QuadraticLagrangian k n) {ι : Type*} (h : ι → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q)) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc L.a L.b) (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreFrameMatrix h t = L.hamPropagator t t₀ * L.legendreFrameMatrix h t₀ := by
  ext i q
  have hev := (hsol q).isHamiltonianSolOn L |>.eq_hamPropagator_mulVec L ht₀ ht
  simpa [QuadraticLagrangian.legendreFrameMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    using congrFun hev i

/-- Any linearly independent family `h` of Jacobi solutions on `[L.a, L.b]` has linearly independent
columns in its `(2k - 1)`-jet matrix `L.jetFrameMatrix h t` at every `t ∈ [L.a, L.b]`, and
conversely. -/
theorem QuadraticLagrangian.linearIndependent_jetFrameMatrix_col_iff_on
    (L : QuadraticLagrangian k n) {ι : Type*} [Finite ι] (h : ι → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q)) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    LinearIndependent ℝ (L.jetFrameMatrix h t).col ↔
      LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1) := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hcol c hc ↦ hcol c ?_, fun hlin c hc ↦ hlin c ?_⟩
  · have heq : Set.EqOn (fun τ ↦ ∑ q : ι, c q • h q τ) 0 (Set.Icc L.a L.b) := fun τ hτ ↦ by
      simpa [Finset.sum_apply] using congrFun hc ⟨τ, hτ⟩
    ext (⟨p, r⟩ | ⟨p, r⟩)
    · have hp := p.2
      have h0 : iteratedDerivWithin p.1 (fun τ ↦ ∑ q : ι, c q • h q τ) (Set.Icc L.a L.b) t r =
          0 := by
        rw [iteratedDerivWithin_congr heq ht]; simp
      have hh : ∀ q, ContDiffOn ℝ p.1 (h q) (Set.Icc L.a L.b) := fun q ↦
        ((L.isJacobiSolOn_iff (h q)).1 (hsol q)).1.of_le (by norm_cast; omega)
      have hl : iteratedDerivWithin p.1 (fun τ ↦ ∑ q : ι, c q • h q τ) (Set.Icc L.a L.b) t =
          ∑ q : ι, c q • iteratedDerivWithin p.1 (h q) (Set.Icc L.a L.b) t := by
        rw [iteratedDerivWithin_fun_sum ht L.uniqueDiffOn fun q _ ↦
          ((hh q).const_smul (c q)).contDiffWithinAt ht]
        exact Finset.sum_congr rfl fun q _ ↦
          iteratedDerivWithin_const_smul ht L.uniqueDiffOn (c q) ((hh q) t ht)
      rw [hl, Finset.sum_apply] at h0
      simpa [QuadraticLagrangian.jetFrameMatrix, hJet_def, Function.swap] using h0
    · have hp := p.2
      have h0 : iteratedDerivWithin (k + p.1) (fun τ ↦ ∑ q : ι, c q • h q τ)
          (Set.Icc L.a L.b) t r = 0 := by
        rw [iteratedDerivWithin_congr heq ht]; simp
      have hh : ∀ q, ContDiffOn ℝ (k + p.1) (h q) (Set.Icc L.a L.b) := fun q ↦
        ((L.isJacobiSolOn_iff (h q)).1 (hsol q)).1.of_le (by norm_cast; omega)
      have hl : iteratedDerivWithin (k + p.1) (fun τ ↦ ∑ q : ι, c q • h q τ)
          (Set.Icc L.a L.b) t =
          ∑ q : ι, c q • iteratedDerivWithin (k + p.1) (h q) (Set.Icc L.a L.b) t := by
        rw [iteratedDerivWithin_fun_sum ht L.uniqueDiffOn fun q _ ↦
          ((hh q).const_smul (c q)).contDiffWithinAt ht]
        exact Finset.sum_congr rfl fun q _ ↦
          iteratedDerivWithin_const_smul ht L.uniqueDiffOn (c q) ((hh q) t ht)
      rw [hl, Finset.sum_apply] at h0
      simpa [QuadraticLagrangian.jetFrameMatrix, hJet_def, Function.swap] using h0
  · have hsum_sol : ∀ s : Finset ι, L.IsJacobiSolOn (∑ q ∈ s, c q • h q) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using L.isJacobiSolOn_zero
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact ((hsol a).smul L (c a)).add L ih
    let g : ℝ → Fin n → ℝ := ∑ q : ι, c q • h q
    have hg_sol : L.IsJacobiSolOn g := hsum_sol Finset.univ
    have hjet : ∀ m < 2 * k, iteratedDerivWithin m g (Set.Icc L.a L.b) t = 0 := fun m hm ↦ by
      have hh : ∀ q, ContDiffOn ℝ m (h q) (Set.Icc L.a L.b) := fun q ↦
        ((L.isJacobiSolOn_iff (h q)).1 (hsol q)).1.of_le (by norm_cast; omega)
      have hl : iteratedDerivWithin m g (Set.Icc L.a L.b) t =
          ∑ q : ι, c q • iteratedDerivWithin m (h q) (Set.Icc L.a L.b) t := by
        have hg_eq : g = fun τ ↦ ∑ q : ι, c q • h q τ :=
          funext fun τ ↦ Finset.sum_apply τ Finset.univ (fun q ↦ c q • h q)
        rw [hg_eq, iteratedDerivWithin_fun_sum ht L.uniqueDiffOn fun q _ ↦
          ((hh q).const_smul (c q)).contDiffWithinAt ht]
        exact Finset.sum_congr rfl fun q _ ↦
          iteratedDerivWithin_const_smul ht L.uniqueDiffOn (c q) ((hh q) t ht)
      rw [hl]; ext r
      rw [Finset.sum_apply]
      by_cases hmk : m < k
      · have h0 := congrFun hc (Sum.inl (⟨m, hmk⟩, r))
        simpa [QuadraticLagrangian.jetFrameMatrix, hJet_def, Function.swap] using h0
      · have h0 := congrFun hc (Sum.inr (⟨m - k, by omega⟩, r))
        have hadd : k + (m - k) = m := by omega
        simpa [QuadraticLagrangian.jetFrameMatrix, hJet_def, hadd, Function.swap] using h0
    ext ⟨τ, hτ⟩ r
    have hg0 := congrFun (hg_sol.eq_zero_of_jet_at L ht hjet hτ) r
    simpa [g, Finset.sum_apply] using hg0

/-- A linearly independent `2kn`-element family `h` of Jacobi solutions has an invertible
`(2k - 1)`-jet Wronskian matrix at every point `t ∈ [L.a, L.b]`. -/
theorem QuadraticLagrangian.isUnit_jetFrameMatrix_of_linearIndependent
    (L : QuadraticLagrangian k n) {ι : Type*} [Finite ι]
    (e : (Fin k × Fin n) ⊕ (Fin k × Fin n) ≃ ι)
    (h : ι → ℝ → Fin n → ℝ) (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    IsUnit ((L.jetFrameMatrix h t).reindex (Equiv.refl _) e.symm) := by
  classical
  have := Fintype.ofFinite ι
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hcol := (L.linearIndependent_jetFrameMatrix_col_iff_on h hsol ht).2 hlin
  have hcol' : LinearIndependent ℝ
      ((L.jetFrameMatrix h t).reindex (Equiv.refl _) e.symm).col := by
    convert hcol.comp e e.injective using 1
    ext j i
    simp
  rw [Fintype.linearIndependent_iff] at hcol'
  intro v₁ v₂ hv
  have hsub : ((L.jetFrameMatrix h t).reindex (Equiv.refl _) e.symm) *ᵥ (v₁ - v₂) = 0 := by
    simp only [Matrix.mulVec_sub, hv, sub_self]
  have hv0 : ∑ j, (v₁ - v₂) j • ((L.jetFrameMatrix h t).reindex (Equiv.refl _) e.symm).col j =
      0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hsub i
  exact sub_eq_zero.1 (funext (hcol' (v₁ - v₂) hv0))

end BlockMatrixAndJetFrame

end Papers.arxiv_1510_02762
