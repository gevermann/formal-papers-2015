module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Papers.arxiv_1510_02762.HamiltonianSystem

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Legendre Equivalence, Hamiltonian Propagator, and Symplectic Fundamental Solutions

Formalizes the dynamical equivalence and fundamental solution theory for `arXiv:1510.02762v1`
(§4.0–4.3):
- Legendre equivalence `IsJacobiSolOn.isHamiltonianSolOn` and
  `IsHamiltonianSolOn.isJacobiSolOn_and_legendreTransform_eq`, together with `C^∞` regularity
  bootstrapping `IsJacobiSolOn.contDiffOn_infty`;
- Symplectic Hamiltonian propagator `QuadraticLagrangian.hamPropagator` built from
  `TauCeti.linearPropagator (TauCeti.extendIcc L.a L.b L.hab.le L.matHam)`, belonging to
  `Matrix.symplecticGroup (Fin k × Fin n) ℝ`;
- Uniqueness of Hamiltonian solutions, invariance of the canonical symplectic pairing along pairs
  of Hamiltonian solutions (`symplectic_pairing_const`), existence of Jacobi solutions for arbitrary
  initial `(y₀, z₀)`, and existence of a symplectic fundamental system `Φ(a) = Matrix.J` whose
  first `kn` columns vanish up to order `k - 1` at `L.a`.

## Source correspondence (`main.tex`)

- Eqs. (4.1)–(4.2) (L570–657):
  `QuadraticLagrangian.IsJacobiSolOn.isHamiltonianSolOn`,
  `QuadraticLagrangian.IsHamiltonianSolOn.isJacobiSolOn_and_legendreTransform_eq`,
  `QuadraticLagrangian.IsJacobiSolOn.contDiffOn_infty`.
- §4.1–4.3 (L715–766, L831, L946–956): `QuadraticLagrangian.hamPropagator`,
  `QuadraticLagrangian.hamPropagator_mem_symplecticGroup`,
  `QuadraticLagrangian.IsHamiltonianSolOn.eq_hamPropagator_mulVec`,
  `QuadraticLagrangian.IsHamiltonianSolOn.symplectic_pairing_const`,
  `QuadraticLagrangian.exists_jacobiSolOn_of_initial`,
  `QuadraticLagrangian.exists_symplectic_fundamental_jacobi`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1510_02762

section Helpers

private lemma hasDerivWithinAt_pi_iff {ι : Type*}
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt v v' s t ↔ ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (v' i) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ v' =
      ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' i)) := by
    ext; simp
  rw [hclm]; exact hasFDerivWithinAt_pi

private noncomputable def evalMatCLM {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix p q ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma eq_sum_single {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A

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

private lemma hasDerivWithinAt_dotProduct {p : Type*} [Fintype p]
    {u v : ℝ → p → ℝ} {u' v' : p → ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') s t := by
  simpa only [dotProduct, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_pi_iff.1 hu i).fun_mul (hasDerivWithinAt_pi_iff.1 hv i)

private lemma isConst_on_Icc_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : f t = f a := by
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun x hx ↦ (hf x (hsub hx)).continuousWithinAt.mono hsub)
    (fun x hx ↦ ((hf x (hsub (Set.mem_Icc_of_Ioo hx))).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint; exact sub_eq_zero.1 hint.symm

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

private lemma dotProduct_mulVec_transpose_eq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : p → ℝ) (v : q → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

end Helpers

section LegendreEquivalence

variable {k n : ℕ}

private lemma hasDerivWithinAt_legendreZ_block (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ (2 * k) h (Set.Icc L.a L.b))
    (p : Fin k) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    HasDerivWithinAt (fun τ c ↦ L.legendreZ h τ (p, c))
      (∑ j : Fin (k + 1), if p.1 + 1 ≤ j.1 then
        (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
          iteratedDerivWithin (j.1 - p.1) (L.partialQ h j) (Set.Icc L.a L.b) t else 0)
      (Set.Icc L.a L.b) t := by
  have h2k : ((k + k : ℕ) : ℕ∞ω) = 2 * k := by norm_cast; omega
  have hp_sm : ∀ j : Fin (k + 1), ContDiffOn ℝ k (L.partialQ h j) (Set.Icc L.a L.b) :=
    fun j ↦ L.partialQ_contDiffOn (h2k ▸ hh) j
  have hfun : (fun τ c ↦ L.legendreZ h τ (p, c)) = fun τ ↦ ∑ j : Fin (k + 1),
      if p.1 + 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
        iteratedDerivWithin (j.1 - (p.1 + 1)) (L.partialQ h j) (Set.Icc L.a L.b) τ else 0 := by
    ext τ c; simp only [QuadraticLagrangian.legendreZ_def, Finset.sum_apply]
  rw [hfun]; refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
  by_cases hle : p.1 + 1 ≤ j.1
  · simp only [hle, ↓reduceIte]
    have hsub : j.1 - (p.1 + 1) + 1 ≤ k := by have := j.2; omega
    have hd := hasDerivWithinAt_iteratedDerivWithin L.hab (r := j.1 - (p.1 + 1))
      ((hp_sm j).of_le (Nat.cast_le.mpr hsub)) ht
    rw [show j.1 - (p.1 + 1) + 1 = j.1 - p.1 by omega] at hd
    exact hd.const_smul ((-1 : ℝ) ^ (j.1 - (p.1 + 1)))
  · simp only [hle, ↓reduceIte]; exact hasDerivWithinAt_const t _ 0

private lemma legendreZ_deriv_eq (L : QuadraticLagrangian k n) (h : ℝ → Fin n → ℝ)
    (p : Fin k) (t : ℝ) :
    (∑ j : Fin (k + 1), if p.1 + 1 ≤ j.1 then
      (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
        iteratedDerivWithin (j.1 - p.1) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) =
      if hpos : 0 < p.1 then
        L.partialQ h ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t -
          fun c ↦ L.legendreZ h t (⟨p.1 - 1, by omega⟩, c)
      else L.partialQ h ⟨0, Nat.zero_lt_succ k⟩ t - L.jacobiOp h t := by
  by_cases hpos : 0 < p.1
  · simp only [hpos, ↓reduceDIte, eq_sub_iff_add_eq]
    let j₀ : Fin (k + 1) := ⟨p.1, Nat.lt_succ_of_lt p.2⟩
    have h1 : ∀ j : Fin (k + 1), (if p.1 + 1 ≤ j.1 then
        (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
          iteratedDerivWithin (j.1 - p.1) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) +
        (if p.1 - 1 + 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - (p.1 - 1 + 1)) •
          iteratedDerivWithin (j.1 - (p.1 - 1 + 1)) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) =
        if j = j₀ then L.partialQ h j₀ t else 0 := fun j ↦ by
      rw [Nat.sub_add_cancel hpos]
      by_cases hj0 : j = j₀
      · subst hj0; simp [j₀]
      · by_cases hjle : p.1 + 1 ≤ j.1
        · have hjge : p.1 ≤ j.1 := by omega
          have hpow : (-1 : ℝ) ^ (j.1 - p.1) = -((-1 : ℝ) ^ (j.1 - (p.1 + 1))) := by
            nth_rw 1 [show j.1 - p.1 = (j.1 - (p.1 + 1)) + 1 by omega]; rw [pow_succ]; ring
          simp [hjle, hjge, hj0, hpow, neg_smul]
        · have hnge : ¬ p.1 ≤ j.1 := fun hge ↦
            if heq : j.1 = p.1 then hj0 (Fin.ext heq) else hjle (by omega)
          simp [hj0, hjle, hnge]
    have hsum : (∑ j : Fin (k + 1), if p.1 + 1 ≤ j.1 then
        (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
          iteratedDerivWithin (j.1 - p.1) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) +
        (∑ j : Fin (k + 1), if p.1 - 1 + 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - (p.1 - 1 + 1)) •
          iteratedDerivWithin (j.1 - (p.1 - 1 + 1)) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) =
        L.partialQ h j₀ t := by
      rw [← Finset.sum_add_distrib]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext c; have hc := congrFun hsum c
    simpa only [Pi.add_apply, QuadraticLagrangian.legendreZ_def, Finset.sum_apply] using hc
  · have hp0 : p.1 = 0 := by omega
    simp only [hpos, ↓reduceDIte]
    simp only [hp0, zero_add, tsub_zero, QuadraticLagrangian.jacobiOp_def]
    let j₀ : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    have hterm : ∀ j : Fin (k + 1), (-1 : ℝ) ^ j.1 •
        iteratedDerivWithin j.1 (L.partialQ h j) (Set.Icc L.a L.b) t =
        (if j = j₀ then L.partialQ h j₀ t else 0) -
        (if 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - 1) •
          iteratedDerivWithin j.1 (L.partialQ h j) (Set.Icc L.a L.b) t else 0) := fun j ↦ by
      by_cases hj0 : j = j₀
      · subst hj0; simp [j₀]
      · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
        have hpow : (-1 : ℝ) ^ j.1 = -((-1 : ℝ) ^ (j.1 - 1)) := by
          nth_rw 1 [show j.1 = (j.1 - 1) + 1 by omega]; rw [pow_succ]; ring
        simp [hj0, hj1, hpow, neg_smul]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sub_sub_cancel]

/-- Forward Legendre transform: every `C^{2k}` Jacobi solution `h` maps under `L.legendreTransform`
to a solution `(L.legendreY h, L.legendreZ h)` of `L.IsHamiltonianSolOn`. -/
theorem QuadraticLagrangian.IsJacobiSolOn.isHamiltonianSolOn (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hsol : L.IsJacobiSolOn h) :
    L.IsHamiltonianSolOn (L.legendreY h) (L.legendreZ h) := by
  rw [L.isJacobiSolOn_iff] at hsol
  rw [L.isHamiltonianSolOn_iff]; intro t ht
  refine ⟨L.hasDerivWithinAt_legendreY_of_eq_last (hsol.1.of_le (by norm_cast; omega)) ht
    (L.legendreZ_last h t), ?_⟩
  rw [hasDerivWithinAt_pi_iff]; rintro ⟨p, c⟩
  have hd : HasDerivWithinAt (fun τ ↦ L.legendreZ h τ (p, c))
      ((∑ j : Fin (k + 1), if p.1 + 1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - (p.1 + 1)) •
        iteratedDerivWithin (j.1 - p.1) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) c)
      (Set.Icc L.a L.b) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c).hasFDerivAt.comp_hasDerivWithinAt
      t (hasDerivWithinAt_legendreZ_block L hsol.1 p ht)
  refine hd.congr_deriv ?_
  rw [legendreZ_deriv_eq, hsol.2 t ht]
  have hC := congrFun (L.partialQ_vec_eq_matC_mulVec h ht) (p, c)
  have hAtc := congrFun (by rw [L.matA_transpose_mulVec_block ht (L.legendreZ h t) p,
    L.legendreZ_last] : (fun d ↦ ((L.matA t)ᵀ *ᵥ L.legendreZ h t) (p, d)) =
      (if hpos : 0 < p.1 then fun d ↦ L.legendreZ h t (⟨p.1 - 1, by omega⟩, d) else 0) +
      (if p.1 = k - 1 then
        -(L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
          (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹) *ᵥ L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t
      else 0)) c
  simp only [Pi.add_apply, QuadraticLagrangian.legendreY_def] at hC hAtc ⊢
  change _ = (L.matC t *ᵥ fun q ↦ iteratedDerivWithin q.1.1 h (Set.Icc L.a L.b) t q.2) (p, c) -
    ((L.matA t)ᵀ *ᵥ L.legendreZ h t) (p, c)
  by_cases hpos : 0 < p.1 <;> simp only [hpos, ↓reduceDIte, Pi.sub_apply] at hAtc ⊢
  · by_cases hlast : p.1 = k - 1 <;>
      simp only [hlast, ↓reduceIte, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply,
        add_zero] at hC hAtc ⊢ <;> linarith
  · have hp0 : (⟨p.1, Nat.lt_succ_of_lt p.2⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ :=
      Fin.ext (show p.1 = 0 by omega)
    rw [hp0] at hC
    by_cases hlast : p.1 = k - 1 <;>
      simp only [hlast, ↓reduceIte, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply,
        zero_add, add_zero, sub_zero] at hC hAtc ⊢ <;> linarith

/-- Converse Legendre transform: every solution `(y, z)` of `L.IsHamiltonianSolOn` comes from
`h(t) = y_0(t)` solving the Jacobi equation `L.IsJacobiSolOn h`, with
`L.legendreTransform h t = (y t, z t)` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.IsHamiltonianSolOn.isJacobiSolOn_and_legendreTransform_eq
    (L : QuadraticLagrangian k n) {y z : ℝ → Fin k × Fin n → ℝ}
    (hsol : L.IsHamiltonianSolOn y z) :
    let h : ℝ → Fin n → ℝ := fun t c ↦ y t (⟨0, L.hk⟩, c)
    L.IsJacobiSolOn h ∧ ∀ t ∈ Set.Icc L.a L.b, L.legendreTransform h t = (y t, z t) := by
  intro h
  have hsol' := (L.isHamiltonianSolOn_iff y z).1 hsol
  have ⟨hy_sm, _⟩ := hsol.contDiffOn_infty L
  have hh_sm : ContDiffOn ℝ ∞ h (Set.Icc L.a L.b) :=
    contDiffOn_pi.2 fun c ↦ contDiffOn_pi.1 hy_sm (⟨0, L.hk⟩, c)
  have hh_2k : ContDiffOn ℝ (2 * k) h (Set.Icc L.a L.b) :=
    hh_sm.of_le (WithTop.coe_le_coe.2 le_top)
  have hy_eq : ∀ p : ℕ, ∀ (hp : p < k), ∀ t ∈ Set.Icc L.a L.b,
      iteratedDerivWithin p h (Set.Icc L.a L.b) t = fun c ↦ y t (⟨p, hp⟩, c) := by
    intro p; induction p with
    | zero => intro hp t _; rw [iteratedDerivWithin_zero]
    | succ p ih =>
        intro hp1 t ht
        have hp : p < k := by omega
        have heq : Set.EqOn (iteratedDerivWithin p h (Set.Icc L.a L.b))
            (fun τ c ↦ y τ (⟨p, hp⟩, c)) (Set.Icc L.a L.b) := ih hp
        have hdy : HasDerivWithinAt (fun τ c ↦ y τ (⟨p, hp⟩, c))
            (fun c ↦ (L.matA t *ᵥ y t + L.matB t *ᵥ z t) (⟨p, hp⟩, c)) (Set.Icc L.a L.b) t :=
          hasDerivWithinAt_pi_iff.2 fun c ↦ hasDerivWithinAt_pi_iff.1 (hsol' t ht).1 (⟨p, hp⟩, c)
        have hblock : (fun c ↦ (L.matA t *ᵥ y t + L.matB t *ᵥ z t) (⟨p, hp⟩, c)) =
            fun c ↦ y t (⟨p + 1, hp1⟩, c) := by
          change (fun c ↦ (L.matA t *ᵥ y t) (⟨p, hp⟩, c)) +
            (fun c ↦ (L.matB t *ᵥ z t) (⟨p, hp⟩, c)) = _
          rw [L.matA_mulVec_block, L.matB_mulVec_block]; simp [hp1, show p ≠ k - 1 by omega]
        rw [hblock] at hdy; rw [iteratedDerivWithin_succ]
        exact (hdy.congr_of_eventuallyEq heq.eventuallyEq_nhdsWithin (heq ht)).derivWithin
          (L.uniqueDiffOn t ht)
  have hY_eq : ∀ t ∈ Set.Icc L.a L.b, L.legendreY h t = y t := fun t ht ↦ by
    ext ⟨p, c⟩; rw [L.legendreY_apply]; exact congrFun (hy_eq p.1 p.2 t ht) c
  have hk_deriv : ∀ t ∈ Set.Icc L.a L.b,
      L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
        fun c ↦ z t (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c) := fun t ht ↦ by
    have hk1 := Nat.sub_lt L.hk zero_lt_one
    have heq : Set.EqOn (iteratedDerivWithin (k - 1) h (Set.Icc L.a L.b))
        (fun τ c ↦ y τ (⟨k - 1, hk1⟩, c)) (Set.Icc L.a L.b) := hy_eq (k - 1) hk1
    have hdy : HasDerivWithinAt (fun τ c ↦ y τ (⟨k - 1, hk1⟩, c))
        (fun c ↦ (L.matA t *ᵥ y t + L.matB t *ᵥ z t) (⟨k - 1, hk1⟩, c)) (Set.Icc L.a L.b) t :=
      hasDerivWithinAt_pi_iff.2 fun c ↦ hasDerivWithinAt_pi_iff.1 (hsol' t ht).1 (⟨k - 1, hk1⟩, c)
    have hd_iter := (hdy.congr_of_eventuallyEq heq.eventuallyEq_nhdsWithin (heq ht)).derivWithin
      (L.uniqueDiffOn t ht)
    rw [← iteratedDerivWithin_succ, Nat.sub_add_cancel L.hk] at hd_iter
    have hblock : (fun c ↦ (L.matA t *ᵥ y t + L.matB t *ᵥ z t) (⟨k - 1, hk1⟩, c)) =
        -((L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ * (L.offCoeff ⟨k - 1, hk1⟩ t)ᵀ) *ᵥ
            iteratedDerivWithin (k - 1) h (Set.Icc L.a L.b) t +
          (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *ᵥ (fun c ↦ z t (⟨k - 1, hk1⟩, c)) := by
      change (fun c ↦ (L.matA t *ᵥ y t) (⟨k - 1, hk1⟩, c)) +
        (fun c ↦ (L.matB t *ᵥ z t) (⟨k - 1, hk1⟩, c)) = _
      rw [L.matA_mulVec_block, L.matB_mulVec_block]
      simp [show ¬ (k - 1) + 1 < k by omega, hy_eq (k - 1) hk1 t ht]
    rw [hblock] at hd_iter
    have hu : L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t *
        (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (L.top_isUnit ht))
    have hmul := congrArg (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t *ᵥ ·) hd_iter
    rw [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] at hmul
    rw [L.partialQ_last, hmul, add_comm (-_), add_assoc, neg_add_cancel, add_zero]
  have hz_step : ∀ (p : Fin k) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b),
      HasDerivWithinAt (fun τ c ↦ z τ (p, c))
        (L.partialQ h ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t -
          if hpos : 0 < p.1 then fun c ↦ z t (⟨p.1 - 1, by omega⟩, c) else 0)
        (Set.Icc L.a L.b) t := fun p t ht ↦ by
    have hdz : HasDerivWithinAt (fun τ c ↦ z τ (p, c))
        (fun c ↦ (L.matC t *ᵥ y t - (L.matA t)ᵀ *ᵥ z t) (p, c)) (Set.Icc L.a L.b) t :=
      hasDerivWithinAt_pi_iff.2 fun c ↦ hasDerivWithinAt_pi_iff.1 (hsol' t ht).2 (p, c)
    refine hdz.congr_deriv ?_
    have hC := L.partialQ_vec_eq_matC_mulVec h ht
    rw [hk_deriv t ht] at hC
    have hAt := L.matA_transpose_mulVec_block ht (z t) p
    rw [← hY_eq t ht]; ext c
    have hCc := congrFun hC (p, c); have hAtc := congrFun hAt c
    simp only [Pi.add_apply, Pi.sub_apply, QuadraticLagrangian.legendreY_def] at hCc hAtc ⊢
    change (L.matC t *ᵥ fun q ↦ iteratedDerivWithin q.1.1 h (Set.Icc L.a L.b) t q.2) (p, c) -
      ((L.matA t)ᵀ *ᵥ z t) (p, c) = _
    by_cases hpos : 0 < p.1 <;>
      simp only [hpos, ↓reduceDIte, Pi.zero_apply, sub_zero] at hAtc ⊢
    · by_cases hlast : p.1 = k - 1 <;>
        simp only [hlast, ↓reduceIte, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply,
          add_zero] at hCc hAtc ⊢ <;> linarith
    · by_cases hlast : p.1 = k - 1 <;>
        simp only [hlast, ↓reduceIte, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply,
          zero_add] at hCc hAtc ⊢ <;> linarith
  have hz_eq_rev : ∀ r : ℕ, ∀ (hr : r < k), ∀ t ∈ Set.Icc L.a L.b,
      (fun c ↦ z t (⟨k - 1 - r, by omega⟩, c)) =
        fun c ↦ L.legendreZ h t (⟨k - 1 - r, by omega⟩, c) := by
    intro r; induction r with
    | zero =>
        intro hr t ht; simp only [tsub_zero]
        rw [L.legendreZ_last, hk_deriv t ht]
    | succ r ih =>
        intro hr t ht
        let p₁ : Fin k := ⟨k - 1 - r, by omega⟩
        let p₀ : Fin k := ⟨k - 1 - (r + 1), by omega⟩
        have hp₁_pos : 0 < p₁.1 := by dsimp [p₁]; omega
        have hp_pred : (⟨p₁.1 - 1, by omega⟩ : Fin k) = p₀ := by ext; dsimp [p₁, p₀]; omega
        have hdz1 := hz_step p₁ ht; simp only [hp₁_pos, ↓reduceDIte, hp_pred] at hdz1
        have hdz_L := hasDerivWithinAt_legendreZ_block L hh_2k p₁ ht
        rw [legendreZ_deriv_eq] at hdz_L; simp only [hp₁_pos, ↓reduceDIte, hp_pred] at hdz_L
        have heq_p1 : Set.EqOn (fun τ c ↦ z τ (p₁, c))
            (fun τ c ↦ L.legendreZ h τ (p₁, c)) (Set.Icc L.a L.b) := ih (by omega)
        have hder_eq : (L.partialQ h ⟨p₁.1, Nat.lt_succ_of_lt p₁.2⟩ t - fun c ↦ z t (p₀, c)) =
            L.partialQ h ⟨p₁.1, Nat.lt_succ_of_lt p₁.2⟩ t -
              fun c ↦ L.legendreZ h t (p₀, c) := by
          rw [← hdz1.derivWithin (L.uniqueDiffOn t ht), ← hdz_L.derivWithin (L.uniqueDiffOn t ht)]
          exact derivWithin_congr heq_p1 (heq_p1 ht)
        exact sub_right_inj.1 hder_eq
  have hZ_eq : ∀ t ∈ Set.Icc L.a L.b, L.legendreZ h t = z t := fun t ht ↦ by
    ext ⟨p, c⟩; let r := k - 1 - p.1
    have hr : r < k := by have := p.2; omega
    have hp_eq : (⟨k - 1 - r, by omega⟩ : Fin k) = p := by ext; dsimp [r]; have := p.2; omega
    rw [← hp_eq]; exact (congrFun (hz_eq_rev r hr t ht) c).symm
  refine ⟨(L.isJacobiSolOn_iff h).2 ⟨hh_2k, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · let p₀ : Fin k := ⟨0, L.hk⟩
    have hnot : ¬ 0 < p₀.1 := by dsimp [p₀]; omega
    have hz0_step := hz_step p₀ ht; simp only [hnot, ↓reduceDIte, sub_zero] at hz0_step
    have hz0_L := hasDerivWithinAt_legendreZ_block L hh_2k p₀ ht
    rw [legendreZ_deriv_eq] at hz0_L; simp only [hnot, ↓reduceDIte] at hz0_L
    have heq0 : Set.EqOn (fun τ c ↦ z τ (p₀, c)) (fun τ c ↦ L.legendreZ h τ (p₀, c))
        (Set.Icc L.a L.b) := fun τ hτ ↦ by ext c; exact (congrFun (hZ_eq τ hτ) (p₀, c)).symm
    have hcalc : L.partialQ h ⟨0, Nat.zero_lt_succ k⟩ t =
        L.partialQ h ⟨0, Nat.zero_lt_succ k⟩ t - L.jacobiOp h t :=
      calc L.partialQ h ⟨0, Nat.zero_lt_succ k⟩ t
          = derivWithin (fun τ c ↦ z τ (p₀, c)) (Set.Icc L.a L.b) t :=
              (hz0_step.derivWithin (L.uniqueDiffOn t ht)).symm
        _ = derivWithin (fun τ c ↦ L.legendreZ h τ (p₀, c)) (Set.Icc L.a L.b) t :=
              derivWithin_congr heq0 (heq0 ht)
        _ = L.partialQ h ⟨0, Nat.zero_lt_succ k⟩ t - L.jacobiOp h t :=
              hz0_L.derivWithin (L.uniqueDiffOn t ht)
    have hdiff : L.partialQ h ⟨0, Nat.zero_lt_succ k⟩ t - L.jacobiOp h t =
        L.partialQ h ⟨0, Nat.zero_lt_succ k⟩ t - 0 := by rw [← hcalc, sub_zero]
    exact sub_right_inj.1 hdiff
  · rw [QuadraticLagrangian.legendreTransform_def, hY_eq t ht, hZ_eq t ht]

/-- `C^∞` regularity bootstrapping for Jacobi solutions on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.IsJacobiSolOn.contDiffOn_infty (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hsol : L.IsJacobiSolOn h) :
    ContDiffOn ℝ ∞ h (Set.Icc L.a L.b) := by
  have hy := ((hsol.isHamiltonianSolOn L).contDiffOn_infty L).1
  have hpi : ContDiffOn ℝ ∞ (fun t c ↦ L.legendreY h t (⟨0, L.hk⟩, c)) (Set.Icc L.a L.b) :=
    contDiffOn_pi.2 fun c ↦ contDiffOn_pi.1 hy (⟨0, L.hk⟩, c)
  refine hpi.congr fun t _ ↦ ?_; ext c; rw [QuadraticLagrangian.legendreY_apply]
  simp only [iteratedDerivWithin_zero]

end LegendreEquivalence

section HamiltonianPropagator

variable {k n : ℕ}

/-- Two-parameter symplectic state-transition matrix `Φ(t, s)` for the clamped Hamiltonian
system `L.matHam` on `[L.a, L.b]`. -/
noncomputable def QuadraticLagrangian.hamPropagator (L : QuadraticLagrangian k n) (t s : ℝ) :
    Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ℝ :=
  TauCeti.linearPropagator (TauCeti.extendIcc L.a L.b L.hab.le L.matHam) t s

/-- Unfolded definition of `QuadraticLagrangian.hamPropagator`. -/
lemma QuadraticLagrangian.hamPropagator_def (L : QuadraticLagrangian k n) (t s : ℝ) :
    L.hamPropagator t s =
      TauCeti.linearPropagator (TauCeti.extendIcc L.a L.b L.hab.le L.matHam) t s := by rfl

private lemma continuous_extendIcc_matHam (L : QuadraticLagrangian k n) :
    Continuous (TauCeti.extendIcc L.a L.b L.hab.le L.matHam) :=
  TauCeti.continuous_extendIcc_of_continuousOn L.hab.le L.contDiffOn_matHam.continuousOn

/-- Identity `L.hamPropagator t t = 1`. -/
@[simp]
lemma QuadraticLagrangian.hamPropagator_self (L : QuadraticLagrangian k n) (t : ℝ) :
    L.hamPropagator t t = 1 :=
  TauCeti.linearPropagator_self (continuous_extendIcc_matHam L) t

/-- Semigroup property `L.hamPropagator t u * L.hamPropagator u s = L.hamPropagator t s`. -/
lemma QuadraticLagrangian.hamPropagator_mul_hamPropagator (L : QuadraticLagrangian k n)
    (t u s : ℝ) : L.hamPropagator t u * L.hamPropagator u s = L.hamPropagator t s :=
  TauCeti.linearPropagator_mul_linearPropagator (continuous_extendIcc_matHam L) t u s

/-- Inverse relation `L.hamPropagator t s * L.hamPropagator s t = 1`. -/
lemma QuadraticLagrangian.hamPropagator_mul_swap (L : QuadraticLagrangian k n) (t s : ℝ) :
    L.hamPropagator t s * L.hamPropagator s t = 1 :=
  TauCeti.linearPropagator_mul_swap (continuous_extendIcc_matHam L) t s

/-- Invertibility of `L.hamPropagator t s`. -/
lemma QuadraticLagrangian.isUnit_hamPropagator (L : QuadraticLagrangian k n) (t s : ℝ) :
    IsUnit (L.hamPropagator t s) :=
  TauCeti.isUnit_linearPropagator (continuous_extendIcc_matHam L) t s

/-- Symplectic group membership `L.hamPropagator t s ∈ Sp(2kn, ℝ)`. -/
theorem QuadraticLagrangian.hamPropagator_mem_symplecticGroup (L : QuadraticLagrangian k n)
    (t s : ℝ) : L.hamPropagator t s ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ :=
  Matrix.linearPropagator_mem_symplecticGroup (continuous_extendIcc_matHam L)
    (fun τ ↦ by
      rw [TauCeti.extendIcc_apply]
      exact L.isHamiltonianGenerator_matHam (Set.projIcc L.a L.b L.hab.le τ).2) t s

/-- Forward within-`[L.a, L.b]` derivative of `t ↦ L.hamPropagator t s`. -/
theorem QuadraticLagrangian.hasDerivWithinAt_hamPropagator_left (L : QuadraticLagrangian k n)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) (s : ℝ) :
    HasDerivWithinAt (fun τ ↦ L.hamPropagator τ s) (L.matHam t * L.hamPropagator t s)
      (Set.Icc L.a L.b) t :=
  TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_left L.hab.le
    L.contDiffOn_matHam.continuousOn ht s

/-- Backward within-`[L.a, L.b]` derivative of `s ↦ L.hamPropagator t s`. -/
theorem QuadraticLagrangian.hasDerivWithinAt_hamPropagator_right (L : QuadraticLagrangian k n)
    (t : ℝ) {s : ℝ} (hs : s ∈ Set.Icc L.a L.b) :
    HasDerivWithinAt (fun σ ↦ L.hamPropagator t σ) (-(L.hamPropagator t s * L.matHam s))
      (Set.Icc L.a L.b) s :=
  TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_right L.hab.le
    L.contDiffOn_matHam.continuousOn t hs

/-- Uniqueness / state-transition representation for Hamiltonian solutions on `[L.a, L.b]`:
`Sum.elim (y t) (z t) = L.hamPropagator t t₀ *ᵥ Sum.elim (y t₀) (z t₀)` for
`t₀, t ∈ [L.a, L.b]`. -/
theorem QuadraticLagrangian.IsHamiltonianSolOn.eq_hamPropagator_mulVec
    (L : QuadraticLagrangian k n) {y z : ℝ → Fin k × Fin n → ℝ}
    (hsol : L.IsHamiltonianSolOn y z) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc L.a L.b) (ht : t ∈ Set.Icc L.a L.b) :
    Sum.elim (y t) (z t) = L.hamPropagator t t₀ *ᵥ Sum.elim (y t₀) (z t₀) := by
  have hsol' := (L.isHamiltonianSolOn_iff y z).1 hsol
  let w : ℝ → (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ := fun τ ↦ Sum.elim (y τ) (z τ)
  have hw_deriv : ∀ τ ∈ Set.Icc L.a L.b,
      HasDerivWithinAt w (L.matHam τ *ᵥ w τ) (Set.Icc L.a L.b) τ := fun τ hτ ↦ by
    rw [hasDerivWithinAt_pi_iff]; rintro (p | p)
    · have hd := hasDerivWithinAt_pi_iff.1 (hsol' τ hτ).1 p
      refine hd.congr_deriv ?_
      change _ = (L.matHam τ *ᵥ Sum.elim (y τ) (z τ)) (Sum.inl p)
      rw [QuadraticLagrangian.matHam_def, Matrix.fromBlocks_mulVec]; rfl
    · have hd := hasDerivWithinAt_pi_iff.1 (hsol' τ hτ).2 p
      refine hd.congr_deriv ?_
      change _ = (L.matHam τ *ᵥ Sum.elim (y τ) (z τ)) (Sum.inr p)
      rw [QuadraticLagrangian.matHam_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]; rfl
  let u : ℝ → (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ := fun τ ↦ L.hamPropagator t₀ τ *ᵥ w τ
  have hu_zero : ∀ τ ∈ Set.Icc L.a L.b, HasDerivWithinAt u 0 (Set.Icc L.a L.b) τ := fun τ hτ ↦ by
    have hd := hasDerivWithinAt_matrix_mulVec
      (L.hasDerivWithinAt_hamPropagator_right t₀ hτ) (hw_deriv τ hτ)
    refine hd.congr_deriv ?_
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have heq : u t = u t₀ :=
    (isConst_on_Icc_of_hasDerivWithinAt_zero hu_zero ht).trans
      (isConst_on_Icc_of_hasDerivWithinAt_zero hu_zero ht₀).symm
  have hmul := congrArg (L.hamPropagator t t₀ *ᵥ ·) heq
  dsimp only [u] at hmul
  rwa [Matrix.mulVec_mulVec, L.hamPropagator_mul_swap, Matrix.one_mulVec,
    L.hamPropagator_self, Matrix.one_mulVec] at hmul

/-- Any Hamiltonian solution vanishing at one point `t₀ ∈ [L.a, L.b]` vanishes identically on
`[L.a, L.b]`. -/
theorem QuadraticLagrangian.IsHamiltonianSolOn.eq_zero_of_at (L : QuadraticLagrangian k n)
    {y z : ℝ → Fin k × Fin n → ℝ} (hsol : L.IsHamiltonianSolOn y z) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc L.a L.b) (hy0 : y t₀ = 0) (hz0 : z t₀ = 0) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : y t = 0 ∧ z t = 0 := by
  have heq := hsol.eq_hamPropagator_mulVec L ht₀ ht
  rw [hy0, hz0, show Sum.elim (0 : Fin k × Fin n → ℝ) (0 : Fin k × Fin n → ℝ) = 0 from
    funext fun i ↦ by rcases i with i | i <;> rfl, Matrix.mulVec_zero] at heq
  exact ⟨funext fun p ↦ congrFun heq (Sum.inl p), funext fun p ↦ congrFun heq (Sum.inr p)⟩

/-- Conservation of the canonical symplectic pairing `y₁ ⬝ᵥ z₂ - z₁ ⬝ᵥ y₂` along any two
Hamiltonian solutions `(y₁, z₁)` and `(y₂, z₂)` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.IsHamiltonianSolOn.symplectic_pairing_const
    (L : QuadraticLagrangian k n) {y₁ z₁ y₂ z₂ : ℝ → Fin k × Fin n → ℝ}
    (hs₁ : L.IsHamiltonianSolOn y₁ z₁) (hs₂ : L.IsHamiltonianSolOn y₂ z₂)
    {t s : ℝ} (ht : t ∈ Set.Icc L.a L.b) (hs : s ∈ Set.Icc L.a L.b) :
    y₁ t ⬝ᵥ z₂ t - z₁ t ⬝ᵥ y₂ t = y₁ s ⬝ᵥ z₂ s - z₁ s ⬝ᵥ y₂ s := by
  have hs₁' := (L.isHamiltonianSolOn_iff y₁ z₁).1 hs₁
  have hs₂' := (L.isHamiltonianSolOn_iff y₂ z₂).1 hs₂
  let f : ℝ → ℝ := fun τ ↦ y₁ τ ⬝ᵥ z₂ τ - z₁ τ ⬝ᵥ y₂ τ
  have hf_zero : ∀ τ ∈ Set.Icc L.a L.b, HasDerivWithinAt f 0 (Set.Icc L.a L.b) τ := fun τ hτ ↦ by
    have hd1 := hasDerivWithinAt_dotProduct (hs₁' τ hτ).1 (hs₂' τ hτ).2
    have hd2 := hasDerivWithinAt_dotProduct (hs₁' τ hτ).2 (hs₂' τ hτ).1
    refine (hd1.sub hd2).congr_deriv ?_
    have hB : (L.matB τ *ᵥ z₁ τ) ⬝ᵥ z₂ τ = z₁ τ ⬝ᵥ (L.matB τ *ᵥ z₂ τ) := by
      rw [dotProduct_comm, dotProduct_mulVec_transpose_eq, (L.matB_isSymm hτ).eq]
    have hC : y₁ τ ⬝ᵥ (L.matC τ *ᵥ y₂ τ) = (L.matC τ *ᵥ y₁ τ) ⬝ᵥ y₂ τ := by
      rw [dotProduct_mulVec_transpose_eq, (L.matC_isSymm hτ).eq, dotProduct_comm]
    have hA1 : (L.matA τ *ᵥ y₁ τ) ⬝ᵥ z₂ τ = y₁ τ ⬝ᵥ ((L.matA τ)ᵀ *ᵥ z₂ τ) := by
      rw [dotProduct_comm _ (z₂ τ), dotProduct_mulVec_transpose_eq]
    have hA2 : ((L.matA τ)ᵀ *ᵥ z₁ τ) ⬝ᵥ y₂ τ = z₁ τ ⬝ᵥ (L.matA τ *ᵥ y₂ τ) := by
      rw [dotProduct_comm, dotProduct_mulVec_transpose_eq, Matrix.transpose_transpose]
    rw [add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_add, hB, hC, hA1, hA2]; ring
  exact (isConst_on_Icc_of_hasDerivWithinAt_zero hf_zero ht).trans
    (isConst_on_Icc_of_hasDerivWithinAt_zero hf_zero hs).symm

/-- Existence of a Jacobi solution `h` on `[L.a, L.b]` matching any prescribed Legendre transform
`(y₀, z₀)` at `t₀ ∈ [L.a, L.b]`, explicitly realized via `L.hamPropagator`. -/
theorem QuadraticLagrangian.exists_jacobiSolOn_of_initial (L : QuadraticLagrangian k n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc L.a L.b) (y₀ z₀ : Fin k × Fin n → ℝ) :
    ∃ h : ℝ → Fin n → ℝ, L.IsJacobiSolOn h ∧ ContDiffOn ℝ ∞ h (Set.Icc L.a L.b) ∧
      L.legendreTransform h t₀ = (y₀, z₀) ∧
      ∀ t ∈ Set.Icc L.a L.b,
        Sum.elim (L.legendreY h t) (L.legendreZ h t) = L.hamPropagator t t₀ *ᵥ Sum.elim y₀ z₀ := by
  let v₀ := Sum.elim y₀ z₀
  let y : ℝ → Fin k × Fin n → ℝ := fun t p ↦ (L.hamPropagator t t₀ *ᵥ v₀) (Sum.inl p)
  let z : ℝ → Fin k × Fin n → ℝ := fun t p ↦ (L.hamPropagator t t₀ *ᵥ v₀) (Sum.inr p)
  have hsol : L.IsHamiltonianSolOn y z := (L.isHamiltonianSolOn_iff y z).2 fun t ht ↦ by
    have hv : HasDerivWithinAt (fun τ ↦ L.hamPropagator τ t₀ *ᵥ v₀)
        ((L.matHam t * L.hamPropagator t t₀) *ᵥ v₀) (Set.Icc L.a L.b) t := by
      simpa only [Matrix.mulVec_zero, add_zero] using hasDerivWithinAt_matrix_mulVec
        (L.hasDerivWithinAt_hamPropagator_left ht t₀) (hasDerivWithinAt_const t _ v₀)
    rw [← Matrix.mulVec_mulVec] at hv
    refine ⟨hasDerivWithinAt_pi_iff.2 fun p ↦ ?_, hasDerivWithinAt_pi_iff.2 fun p ↦ ?_⟩
    · refine (hasDerivWithinAt_pi_iff.1 hv (Sum.inl p)).congr_deriv ?_
      rw [show L.hamPropagator t t₀ *ᵥ v₀ = Sum.elim (y t) (z t) from
        funext fun i ↦ by rcases i with q | q <;> rfl]
      rw [QuadraticLagrangian.matHam_def, Matrix.fromBlocks_mulVec]; rfl
    · refine (hasDerivWithinAt_pi_iff.1 hv (Sum.inr p)).congr_deriv ?_
      rw [show L.hamPropagator t t₀ *ᵥ v₀ = Sum.elim (y t) (z t) from
        funext fun i ↦ by rcases i with q | q <;> rfl]
      rw [QuadraticLagrangian.matHam_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
      simp [sub_eq_add_neg]
  obtain ⟨hJac, hleg⟩ := hsol.isJacobiSolOn_and_legendreTransform_eq L
  refine ⟨_, hJac, hJac.contDiffOn_infty L, ?_, fun t ht ↦ ?_⟩
  · rw [hleg t₀ ht₀]
    ext p <;> simp [y, z, v₀]
  · have heq := hleg t ht
    rw [QuadraticLagrangian.legendreTransform_def, Prod.mk.injEq] at heq
    rw [heq.1, heq.2]
    ext (p | p) <;> rfl

/-- Existence of a canonical symplectic fundamental system of `2kn` Jacobi solutions
`h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ` whose Legendre transform matrix
`Φ(t) = L.hamPropagator t L.a * Matrix.J (Fin k × Fin n) ℝ` satisfies `Φ(t) ∈ Sp(2kn, ℝ)`,
`Φ(a)ᵀ = Matrix.fromBlocks 0 1 (-1) 0` (matching Eq. (4.7)), and all first `kn`
solutions (`Sum.inl q`) vanish up to order `k - 1` at `t = L.a`. -/
theorem QuadraticLagrangian.exists_symplectic_fundamental_jacobi (L : QuadraticLagrangian k n) :
    ∃ (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
      (Φ : ℝ → Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ℝ),
      (∀ q, L.IsJacobiSolOn (h q)) ∧
      (∀ q, ContDiffOn ℝ ∞ (h q) (Set.Icc L.a L.b)) ∧
      (∀ t, Φ t = L.hamPropagator t L.a * Matrix.J (Fin k × Fin n) ℝ) ∧
      (∀ t, Φ t ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ) ∧
      ((Φ L.a)ᵀ = -Matrix.J (Fin k × Fin n) ℝ) ∧
      (∀ t ∈ Set.Icc L.a L.b, ∀ q,
        (fun i ↦ (Φ t) i q) = Sum.elim (L.legendreY (h q) t) (L.legendreZ (h q) t)) ∧
      (∀ q : Fin k × Fin n, ∀ j < k,
        iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0) := by
  let J := Matrix.J (Fin k × Fin n) ℝ
  have ha : L.a ∈ Set.Icc L.a L.b := Set.left_mem_Icc.mpr L.hab.le
  have hcol : ∀ q : (Fin k × Fin n) ⊕ (Fin k × Fin n),
      ∃ hq : ℝ → Fin n → ℝ, L.IsJacobiSolOn hq ∧ ContDiffOn ℝ ∞ hq (Set.Icc L.a L.b) ∧
        L.legendreTransform hq L.a = (fun p ↦ J (Sum.inl p) q, fun p ↦ J (Sum.inr p) q) ∧
        ∀ t ∈ Set.Icc L.a L.b,
          Sum.elim (L.legendreY hq t) (L.legendreZ hq t) =
            L.hamPropagator t L.a *ᵥ (fun i ↦ J i q) := fun q ↦ by
    have hJe : Sum.elim (fun p ↦ J (Sum.inl p) q) (fun p ↦ J (Sum.inr p) q) = fun i ↦ J i q :=
      funext fun i ↦ by rcases i with p | p <;> rfl
    simpa only [hJe] using
      L.exists_jacobiSolOn_of_initial ha (fun p ↦ J (Sum.inl p) q) (fun p ↦ J (Sum.inr p) q)
  choose h hJac hSm hInit hProp using hcol
  let Φ : ℝ → Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n))
      ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ℝ :=
    fun t ↦ L.hamPropagator t L.a * J
  refine ⟨h, Φ, hJac, hSm, fun _ ↦ rfl, fun t ↦ ?_, ?_, fun t ht q ↦ ?_, fun q j hj ↦ ?_⟩
  · exact (Matrix.symplecticGroup (Fin k × Fin n) ℝ).mul_mem
      (L.hamPropagator_mem_symplecticGroup t L.a) (SymplecticGroup.J_mem _ _)
  · rw [show Φ L.a = L.hamPropagator L.a L.a * J from rfl, L.hamPropagator_self, Matrix.one_mul]
    exact Matrix.J_transpose _ _
  · rw [hProp q t ht]; ext i
    simp [Φ, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · ext c
    have hinit := hInit (Sum.inl q)
    rw [QuadraticLagrangian.legendreTransform_def, Prod.mk.injEq] at hinit
    have hyl := congrFun hinit.1 (⟨j, hj⟩, c)
    rw [QuadraticLagrangian.legendreY_apply] at hyl
    simpa [J, Matrix.J] using hyl

end HamiltonianPropagator

end Papers.arxiv_1510_02762
