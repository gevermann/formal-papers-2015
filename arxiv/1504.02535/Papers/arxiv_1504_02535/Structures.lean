module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Indranil Roy, Haradhan
   Kundu, "On super generalized recurrent manifolds", arXiv:1504.02535 (v1),
   https://arxiv.org/abs/1504.02535. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_02535.Defs

/-!
# Endomorphism Derivations, Higher-Order Products, and Curvature-Restricted Structures

Endomorphism derivations `L · T`, `D · T`, and `Q(A, T)`, higher-order `A ∧ T` and `X ∧_T Y`
operators, and Definitions 2.1–2.6 of curvature-restricted geometric structures on smooth
semi-Riemannian manifolds under standard Lean axioms, formalizing Section 2 (`lines 98–210`) of
Absos Ali Shaikh, Indranil Roy, and Haradhan Kundu, *On super generalized recurrent manifolds*,
`arXiv:1504.02535v1`.

## Source correspondence

`main.tex` (`arXiv:1504.02535v1`), Section 2 (lines 98–210):
- Endomorphism derivations (`lines 98–120`): `endoAct`,
  `tensor04Endo`, `tensor04Act`, `tachibanaTensor`.
- Higher-order `A ∧ T` and `X ∧_T Y` (`lines 121–127`): `kulkarniNomizuHigher`,
  `wedgeHigherField`.
- Definitions 2.1–2.6 (`lines 138–210`): `IsTensorRecurrentWith`, `IsTensorQGKWith`,
  `IsTensorQGKLikeWith`, `IsTensorHGKWith`, `IsTensorWGKWith`, `IsTensorSGKWith`,
  `IsTensorGeneralizedRecurrentWith`, `IsTensorSemisymmetric`, `IsTensorPseudosymmetricWith`,
  `IsRoterTypeWith`, `IsProperRoterTypeWith`, `IsEinsteinManifold`, `IsEin2With`,
  `IsProperEin2With`, `IsProperEin2`, `IsQuasiEinsteinWith`, together with their open-locus
  counterparts (`tensorRecurrentLocus`, `IsTensorRecurrentOnLocusWith`, `tensorNonRecurrentLocus`,
  `tensorSGKLocus`, `IsTensorSGKOnLocusWith`, `tachibanaLocus`).
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Slotwise Linearity and Multilinear Packaging -/

theorem evalCovTensor0_update_add {k : ℕ} {x : M} (T : CovTensor0 I M k x)
    (v : Fin k → TangentSpace I x) (i : Fin k) (a b : TangentSpace I x) :
    evalCovTensor0 T (Function.update v i (a + b)) =
      evalCovTensor0 T (Function.update v i a) + evalCovTensor0 T (Function.update v i b) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases i
      rw [evalCovTensor0_one, evalCovTensor0_one, evalCovTensor0_one]
      simp only [Fin.zero_eta, Fin.isValue, Function.update_self]
      exact map_add (covTensor0OneCLM T) a b
    | succ n =>
      refine Fin.lastCases ?_ (fun q ↦ ?_) i
      · rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
        simp only [Function.update_self]
        have hinit : ∀ z, Fin.init (Function.update v (Fin.last (n + 1)) z) = Fin.init v :=
          fun z ↦ by ext p; simp [Fin.init]
        rw [hinit, hinit, hinit, map_add, evalCovTensor0_add]
      · rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
        simp only [Function.update_of_ne (Fin.castSucc_ne_last q).symm]
        have hinit : ∀ z, Fin.init (Function.update v q.castSucc z) =
            Function.update (Fin.init v) q z := fun z ↦ by
          ext p
          by_cases hp : p = q
          · subst hp; simp [Fin.init]
          · simp [Fin.init, Function.update_of_ne hp,
              Function.update_of_ne (Fin.castSucc_inj.not.mpr hp)]
        rw [hinit, hinit, hinit]
        exact ih (covTensor0SuccSuccCLM T (v (Fin.last (n + 1)))) (Fin.init v) q

theorem evalCovTensor0_update_smul {k : ℕ} {x : M} (T : CovTensor0 I M k x)
    (v : Fin k → TangentSpace I x) (i : Fin k) (c : ℝ) (a : TangentSpace I x) :
    evalCovTensor0 T (Function.update v i (c • a)) =
      c * evalCovTensor0 T (Function.update v i a) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases i
      rw [evalCovTensor0_one, evalCovTensor0_one]
      simp only [Fin.zero_eta, Fin.isValue, Function.update_self]
      exact map_smul (covTensor0OneCLM T) c a
    | succ n =>
      refine Fin.lastCases ?_ (fun q ↦ ?_) i
      · rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
        simp only [Function.update_self]
        have hinit : ∀ z, Fin.init (Function.update v (Fin.last (n + 1)) z) = Fin.init v :=
          fun z ↦ by ext p; simp [Fin.init]
        rw [hinit, hinit, map_smul, evalCovTensor0_smul]
      · rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
        simp only [Function.update_of_ne (Fin.castSucc_ne_last q).symm]
        have hinit : ∀ z, Fin.init (Function.update v q.castSucc z) =
            Function.update (Fin.init v) q z := fun z ↦ by
          ext p
          by_cases hp : p = q
          · subst hp; simp [Fin.init]
          · simp [Fin.init, Function.update_of_ne hp,
              Function.update_of_ne (Fin.castSucc_inj.not.mpr hp)]
        rw [hinit, hinit]
        exact ih (covTensor0SuccSuccCLM T (v (Fin.last (n + 1)))) (Fin.init v) q

/-- View a `(0, k)`-tensor at `x` as a `MultilinearMap` on `T_x M`. -/
def covTensor0ToMultilinear {k : ℕ} {x : M} (T : CovTensor0 I M k x) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ where
  toFun := evalCovTensor0 T
  map_update_add' := fun {_} v i a b ↦ by
    convert evalCovTensor0_update_add T v i a b
  map_update_smul' := fun {_} v i c a ↦ by
    change evalCovTensor0 T (@Function.update _ _ _ v i (c • a)) =
      c * evalCovTensor0 T (@Function.update _ _ _ v i a)
    convert evalCovTensor0_update_smul T v i c a

@[simp]
theorem covTensor0ToMultilinear_apply {k : ℕ} {x : M} (T : CovTensor0 I M k x)
    (v : Fin k → TangentSpace I x) :
    covTensor0ToMultilinear T v = evalCovTensor0 T v := by
  unfold covTensor0ToMultilinear
  rfl

/-- Construct a `(0, k)`-tensor at `x` from a slotwise linear map `(Fin k → T_x M) → ℝ`. -/
def mkCovTensor0OfSlotwiseLinear [FiniteDimensional ℝ E] {k : ℕ} {x : M}
    (f : (Fin k → TangentSpace I x) → ℝ)
    (hadd : ∀ (v : Fin k → TangentSpace I x) (i : Fin k) (a b : TangentSpace I x),
      f (Function.update v i (a + b)) = f (Function.update v i a) + f (Function.update v i b))
    (hsmul : ∀ (v : Fin k → TangentSpace I x) (i : Fin k) (c : ℝ) (a : TangentSpace I x),
      f (Function.update v i (c • a)) = c * f (Function.update v i a)) :
    CovTensor0 I M k x :=
  mkCovTensor0
    { toFun := f
      map_update_add' := fun {_} v i a b ↦ by convert hadd v i a b
      map_update_smul' := fun {_} v i c a ↦ by
        change f (@Function.update _ _ _ v i (c • a)) = c * f (@Function.update _ _ _ v i a)
        convert hsmul v i c a }

@[simp]
theorem evalCovTensor0_mkCovTensor0OfSlotwiseLinear [FiniteDimensional ℝ E] {k : ℕ} {x : M}
    (f : (Fin k → TangentSpace I x) → ℝ) (hadd) (hsmul) (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (mkCovTensor0OfSlotwiseLinear f hadd hsmul) v = f v := by
  simp [mkCovTensor0OfSlotwiseLinear]

/-! ### 2. Endomorphism Derivations `L · T`, `D · T`, `Q(A, T)` and Higher-Order Products -/

section DerivationsAndHigher

variable [FiniteDimensional ℝ E]

/-- Action `(mathscr{L} T)(X₁, ..., X_k) = - ∑_i T(X₁, ..., mathscr{L} X_i, ..., X_k)` of a
fiberwise linear endomorphism `L` on a `(0, k)`-tensor field `T` (`main.tex:104`). -/
def endoAct (L : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) {k : ℕ}
    (T : TensorField0 I M k) : TensorField0 I M k :=
  fun x ↦ mkCovTensor0OfSlotwiseLinear
    (fun v ↦ - ∑ i : Fin k, evalCovTensor0 (T x) (Function.update v i (L x (v i))))
    (fun v j a b ↦ by
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, Function.update_idem, map_add, evalCovTensor0_update_add]
      · simp only [Function.update_of_ne hij]
        rw [Function.update_comm (Ne.symm hij), Function.update_comm (Ne.symm hij),
          Function.update_comm (Ne.symm hij), evalCovTensor0_update_add])
    (fun v j c a ↦ by
      simp only [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, Function.update_idem, map_smul, evalCovTensor0_update_smul]
      · simp only [Function.update_of_ne hij]
        rw [Function.update_comm (Ne.symm hij), Function.update_comm (Ne.symm hij),
          evalCovTensor0_update_smul])

@[simp]
theorem evalCovTensor0_endoAct (L : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) {k : ℕ}
    (T : TensorField0 I M k) (x : M) (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (endoAct L T x) v =
      - ∑ i : Fin k, evalCovTensor0 (T x) (Function.update v i (L x (v i))) := by
  simp [endoAct]

private theorem castAdd_ne_natAdd {k : ℕ} (q : Fin k) (s : Fin 2) :
    Fin.castAdd 2 q ≠ Fin.natAdd k s := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private def bilinEndoAct {k : ℕ} {x : M}
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] TangentSpace I x))
    (T : CovTensor0 I M k x) : CovTensor0 I M (k + 2) x :=
  mkCovTensor0OfSlotwiseLinear
    (fun v ↦ - ∑ i : Fin k, evalCovTensor0 T
      (Function.update (fun j : Fin k ↦ v (Fin.castAdd 2 j)) i
        (B (v (Fin.natAdd k 0)) (v (Fin.natAdd k 1)) (v (Fin.castAdd 2 i)))))
    (fun v r a b ↦ by
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Fin.addCases (m := k) (n := 2)
        (motive := fun r ↦ (∃ q, r = Fin.castAdd 2 q) ∨ (∃ s, r = Fin.natAdd k s))
        (fun q ↦ Or.inl ⟨q, rfl⟩) (fun s ↦ Or.inr ⟨s, rfl⟩) r with ⟨q, rfl⟩ | ⟨s, rfl⟩
      · have h0 : ∀ z, Function.update v (Fin.castAdd 2 q) z (Fin.natAdd k 0) =
            v (Fin.natAdd k 0) := fun z ↦ by
          simp [Function.update_of_ne (castAdd_ne_natAdd q 0).symm]
        have h1 : ∀ z, Function.update v (Fin.castAdd 2 q) z (Fin.natAdd k 1) =
            v (Fin.natAdd k 1) := fun z ↦ by
          simp [Function.update_of_ne (castAdd_ne_natAdd q 1).symm]
        have hbase : ∀ z, (fun j : Fin k ↦ Function.update v (Fin.castAdd 2 q) z
            (Fin.castAdd 2 j)) = Function.update (fun j : Fin k ↦ v (Fin.castAdd 2 j)) q z :=
          fun z ↦ by
            ext j
            by_cases hj : j = q
            · subst hj; simp
            · simp [Function.update_of_ne hj,
                Function.update_of_ne ((Fin.castAdd_inj (n := 2)).not.mpr hj)]
        by_cases hiq : i = q
        · subst hiq
          simp only [h0, h1, hbase, Function.update_self, Function.update_idem, map_add,
            evalCovTensor0_update_add]
        · have hiq2 : Fin.castAdd 2 i ≠ Fin.castAdd 2 q :=
            (Fin.castAdd_inj (n := 2)).not.mpr hiq
          simp only [h0, h1, hbase, Function.update_of_ne hiq2]
          rw [Function.update_comm (Ne.symm hiq), Function.update_comm (Ne.symm hiq),
            Function.update_comm (Ne.symm hiq), evalCovTensor0_update_add]
      · fin_cases s
        · have h0 : ∀ z, Function.update v (Fin.natAdd k 0) z (Fin.natAdd k 0) = z :=
            fun z ↦ by simp
          have h1 : ∀ z, Function.update v (Fin.natAdd k 0) z (Fin.natAdd k 1) =
              v (Fin.natAdd k 1) := fun z ↦ by simp
          have hpt : ∀ z (j : Fin k), Function.update v (Fin.natAdd k 0) z (Fin.castAdd 2 j) =
              v (Fin.castAdd 2 j) := fun z j ↦ by
            simp [Function.update_of_ne (castAdd_ne_natAdd j 0)]
          simp only [Fin.zero_eta, Fin.isValue, h0, h1, hpt, map_add, LinearMap.add_apply,
            evalCovTensor0_update_add]
        · have h0 : ∀ z, Function.update v (Fin.natAdd k 1) z (Fin.natAdd k 0) =
              v (Fin.natAdd k 0) := fun z ↦ by simp
          have h1 : ∀ z, Function.update v (Fin.natAdd k 1) z (Fin.natAdd k 1) = z :=
            fun z ↦ by simp
          have hpt : ∀ z (j : Fin k), Function.update v (Fin.natAdd k 1) z (Fin.castAdd 2 j) =
              v (Fin.castAdd 2 j) := fun z j ↦ by
            simp [Function.update_of_ne (castAdd_ne_natAdd j 1)]
          simp only [Fin.mk_one, Fin.isValue, h0, h1, hpt, map_add, LinearMap.add_apply,
            evalCovTensor0_update_add])
    (fun v r c a ↦ by
      simp only [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Fin.addCases (m := k) (n := 2)
        (motive := fun r ↦ (∃ q, r = Fin.castAdd 2 q) ∨ (∃ s, r = Fin.natAdd k s))
        (fun q ↦ Or.inl ⟨q, rfl⟩) (fun s ↦ Or.inr ⟨s, rfl⟩) r with ⟨q, rfl⟩ | ⟨s, rfl⟩
      · have h0 : ∀ z, Function.update v (Fin.castAdd 2 q) z (Fin.natAdd k 0) =
            v (Fin.natAdd k 0) := fun z ↦ by
          simp [Function.update_of_ne (castAdd_ne_natAdd q 0).symm]
        have h1 : ∀ z, Function.update v (Fin.castAdd 2 q) z (Fin.natAdd k 1) =
            v (Fin.natAdd k 1) := fun z ↦ by
          simp [Function.update_of_ne (castAdd_ne_natAdd q 1).symm]
        have hbase : ∀ z, (fun j : Fin k ↦ Function.update v (Fin.castAdd 2 q) z
            (Fin.castAdd 2 j)) = Function.update (fun j : Fin k ↦ v (Fin.castAdd 2 j)) q z :=
          fun z ↦ by
            ext j
            by_cases hj : j = q
            · subst hj; simp
            · simp [Function.update_of_ne hj,
                Function.update_of_ne ((Fin.castAdd_inj (n := 2)).not.mpr hj)]
        by_cases hiq : i = q
        · subst hiq
          simp only [h0, h1, hbase, Function.update_self, Function.update_idem, map_smul,
            evalCovTensor0_update_smul]
        · have hiq2 : Fin.castAdd 2 i ≠ Fin.castAdd 2 q :=
            (Fin.castAdd_inj (n := 2)).not.mpr hiq
          simp only [h0, h1, hbase, Function.update_of_ne hiq2]
          rw [Function.update_comm (Ne.symm hiq), Function.update_comm (Ne.symm hiq),
            evalCovTensor0_update_smul]
      · fin_cases s
        · have h0 : ∀ z, Function.update v (Fin.natAdd k 0) z (Fin.natAdd k 0) = z :=
            fun z ↦ by simp
          have h1 : ∀ z, Function.update v (Fin.natAdd k 0) z (Fin.natAdd k 1) =
              v (Fin.natAdd k 1) := fun z ↦ by simp
          have hpt : ∀ z (j : Fin k), Function.update v (Fin.natAdd k 0) z (Fin.castAdd 2 j) =
              v (Fin.castAdd 2 j) := fun z j ↦ by
            simp [Function.update_of_ne (castAdd_ne_natAdd j 0)]
          simp only [Fin.zero_eta, Fin.isValue, h0, h1, hpt, map_smul, LinearMap.smul_apply,
            evalCovTensor0_update_smul]
        · have h0 : ∀ z, Function.update v (Fin.natAdd k 1) z (Fin.natAdd k 0) =
              v (Fin.natAdd k 0) := fun z ↦ by simp
          have h1 : ∀ z, Function.update v (Fin.natAdd k 1) z (Fin.natAdd k 1) = z :=
            fun z ↦ by simp
          have hpt : ∀ z (j : Fin k), Function.update v (Fin.natAdd k 1) z (Fin.castAdd 2 j) =
              v (Fin.castAdd 2 j) := fun z j ↦ by
            simp [Function.update_of_ne (castAdd_ne_natAdd j 1)]
          simp only [Fin.mk_one, Fin.isValue, h0, h1, hpt, map_smul, LinearMap.smul_apply,
            evalCovTensor0_update_smul])

/-- Endomorphism operator `mathscr{D}(X, Y)` associated to `D ∈ T^0_4(M)` by
`g(mathscr{D}(X, Y) X₃, X₄) = D(X, Y, X₃, X₄)` (`main.tex:99–100`). -/
def tensor04Endo (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (x : M) (X Y : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun X₃ := (g x).toBilinForm.metricSharp (g.nondegenerate x)
    { toFun := fun X₄ ↦ evalCovTensor0 (D x) ![X, Y, X₃, X₄]
      map_add' := fun a b ↦ by
        have hupd : ∀ z, Function.update ![X, Y, X₃, (0 : TangentSpace I x)] 3 z =
            ![X, Y, X₃, z] := fun z ↦ by ext i; fin_cases i <;> rfl
        simpa only [hupd] using evalCovTensor0_update_add (D x) ![X, Y, X₃, 0] 3 a b
      map_smul' := fun c a ↦ by
        have hupd : ∀ z, Function.update ![X, Y, X₃, (0 : TangentSpace I x)] 3 z =
            ![X, Y, X₃, z] := fun z ↦ by ext i; fin_cases i <;> rfl
        simpa only [hupd, RingHom.id_apply, smul_eq_mul] using
          evalCovTensor0_update_smul (D x) ![X, Y, X₃, 0] 3 c a }
  map_add' X₃ X₃' := by
    rw [← map_add]
    congr 1
    ext X₄
    have hupd : ∀ z, Function.update ![X, Y, (0 : TangentSpace I x), X₄] 2 z =
        ![X, Y, z, X₄] := fun z ↦ by ext i; fin_cases i <;> rfl
    simpa only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, hupd] using
      evalCovTensor0_update_add (D x) ![X, Y, 0, X₄] 2 X₃ X₃'
  map_smul' c X₃ := by
    rw [← map_smul, RingHom.id_apply]
    congr 1
    ext X₄
    have hupd : ∀ z, Function.update ![X, Y, (0 : TangentSpace I x), X₄] 2 z =
        ![X, Y, z, X₄] := fun z ↦ by ext i; fin_cases i <;> rfl
    simpa only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, hupd] using
      evalCovTensor0_update_smul (D x) ![X, Y, 0, X₄] 2 c X₃

@[simp]
theorem apply_tensor04Endo_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (x : M) (X Y X₃ X₄ : TangentSpace I x) :
    g x (tensor04Endo g D x X Y X₃) X₄ = evalCovTensor0 (D x) ![X, Y, X₃, X₄] :=
  (g x).toBilinForm.apply_metricSharp_apply (g.nondegenerate x) _ X₄

@[simp]
theorem tensor04Endo_riemannField [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    tensor04Endo g (riemannField g) x X Y = g.leviCivitaConnection.curvatureTensor x X Y := by
  ext X₃
  exact metric_ext_left g fun X₄ ↦ by simp

private def tensor04EndoBilin (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] TangentSpace I x) :=
  LinearMap.mk₂ ℝ (tensor04Endo g D x)
    (fun X₁ X₂ Y ↦ LinearMap.ext fun Z ↦ metric_ext_left g fun W ↦ by
      have hupd : ∀ z, Function.update ![(0 : TangentSpace I x), Y, Z, W] 0 z =
          ![z, Y, Z, W] := fun z ↦ by ext i; fin_cases i <;> rfl
      rw [LinearMap.add_apply, map_add, _root_.add_apply, apply_tensor04Endo_apply,
        apply_tensor04Endo_apply, apply_tensor04Endo_apply]
      simpa only [hupd] using evalCovTensor0_update_add (D x) ![0, Y, Z, W] 0 X₁ X₂)
    (fun c X Y ↦ LinearMap.ext fun Z ↦ metric_ext_left g fun W ↦ by
      have hupd : ∀ z, Function.update ![(0 : TangentSpace I x), Y, Z, W] 0 z =
          ![z, Y, Z, W] := fun z ↦ by ext i; fin_cases i <;> rfl
      rw [LinearMap.smul_apply, map_smul, _root_.smul_apply, apply_tensor04Endo_apply,
        apply_tensor04Endo_apply, smul_eq_mul]
      simpa only [hupd] using evalCovTensor0_update_smul (D x) ![0, Y, Z, W] 0 c X)
    (fun X Y₁ Y₂ ↦ LinearMap.ext fun Z ↦ metric_ext_left g fun W ↦ by
      have hupd : ∀ z, Function.update ![X, (0 : TangentSpace I x), Z, W] 1 z =
          ![X, z, Z, W] := fun z ↦ by ext i; fin_cases i <;> rfl
      rw [LinearMap.add_apply, map_add, _root_.add_apply, apply_tensor04Endo_apply,
        apply_tensor04Endo_apply, apply_tensor04Endo_apply]
      simpa only [hupd] using evalCovTensor0_update_add (D x) ![X, 0, Z, W] 1 Y₁ Y₂)
    (fun c X Y ↦ LinearMap.ext fun Z ↦ metric_ext_left g fun W ↦ by
      have hupd : ∀ z, Function.update ![X, (0 : TangentSpace I x), Z, W] 1 z =
          ![X, z, Z, W] := fun z ↦ by ext i; fin_cases i <;> rfl
      rw [LinearMap.smul_apply, map_smul, _root_.smul_apply, apply_tensor04Endo_apply,
        apply_tensor04Endo_apply, smul_eq_mul]
      simpa only [hupd] using evalCovTensor0_update_smul (D x) ![X, 0, Z, W] 1 c Y)

private def wedgeEndoBilin (A : TensorField0 I M 2) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] TangentSpace I x) :=
  LinearMap.mk₂ ℝ (wedgeEndo A x)
    (fun X₁ X₂ Y ↦ LinearMap.ext fun Z ↦ by
      have hA := (bilinFormOfTensor02 (A x)).map_add₂ X₁ X₂ Z
      simp only [bilinFormOfTensor02_apply] at hA
      simp only [LinearMap.add_apply, wedgeEndo_apply, smul_add, hA, add_smul]
      abel)
    (fun c X Y ↦ LinearMap.ext fun Z ↦ by
      have hA := (bilinFormOfTensor02 (A x)).map_smul₂ c X Z
      simp only [bilinFormOfTensor02_apply, smul_eq_mul] at hA
      simp only [LinearMap.smul_apply, wedgeEndo_apply, smul_sub, hA, mul_smul]
      rw [smul_comm c (evalCovTensor0 (A x) ![Y, Z]) X])
    (fun X Y₁ Y₂ ↦ LinearMap.ext fun Z ↦ by
      have hA := (bilinFormOfTensor02 (A x)).map_add₂ Y₁ Y₂ Z
      simp only [bilinFormOfTensor02_apply] at hA
      simp only [LinearMap.add_apply, wedgeEndo_apply, smul_add, hA, add_smul]
      abel)
    (fun c X Y ↦ LinearMap.ext fun Z ↦ by
      have hA := (bilinFormOfTensor02 (A x)).map_smul₂ c Y Z
      simp only [bilinFormOfTensor02_apply, smul_eq_mul] at hA
      simp only [LinearMap.smul_apply, wedgeEndo_apply, smul_sub, hA, mul_smul]
      rw [smul_comm (evalCovTensor0 (A x) ![X, Z]) c Y])

/-- Derivation `(D · T)(X₁, ..., X_k, X, Y) = (mathscr{D}(X, Y) T)(X₁, ..., X_k)` producing a
`(0, k + 2)`-tensor field (`main.tex:108–119`). -/
def tensor04Act (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) {k : ℕ} (T : TensorField0 I M k) : TensorField0 I M (k + 2) :=
  fun x ↦ bilinEndoAct (tensor04EndoBilin g D x) (T x)

@[simp]
theorem evalCovTensor0_tensor04Act (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) {k : ℕ} (T : TensorField0 I M k) (x : M)
    (v : Fin (k + 2) → TangentSpace I x) :
    evalCovTensor0 (tensor04Act g D T x) v =
      - ∑ i : Fin k, evalCovTensor0 (T x)
        (Function.update (fun j : Fin k ↦ v (Fin.castAdd 2 j)) i
          (tensor04Endo g D x (v (Fin.natAdd k 0)) (v (Fin.natAdd k 1))
            (v (Fin.castAdd 2 i)))) := by
  simp [tensor04Act, bilinEndoAct, tensor04EndoBilin]

/-- Tachibana tensor `Q(A, T)(X₁, ..., X_k, X, Y) = ((X ∧_A Y) T)(X₁, ..., X_k)`
(`main.tex:114–119`). -/
def tachibanaTensor (A : TensorField0 I M 2) {k : ℕ}
    (T : TensorField0 I M k) : TensorField0 I M (k + 2) :=
  fun x ↦ bilinEndoAct (wedgeEndoBilin A x) (T x)

@[simp]
theorem evalCovTensor0_tachibanaTensor (A : TensorField0 I M 2) {k : ℕ}
    (T : TensorField0 I M k) (x : M) (v : Fin (k + 2) → TangentSpace I x) :
    evalCovTensor0 (tachibanaTensor A T x) v =
      ∑ i : Fin k,
        (evalCovTensor0 (A x) ![v (Fin.natAdd k 0), v (Fin.castAdd 2 i)] *
            evalCovTensor0 (T x)
              (Function.update (fun j : Fin k ↦ v (Fin.castAdd 2 j)) i (v (Fin.natAdd k 1))) -
          evalCovTensor0 (A x) ![v (Fin.natAdd k 1), v (Fin.castAdd 2 i)] *
            evalCovTensor0 (T x)
              (Function.update (fun j : Fin k ↦ v (Fin.castAdd 2 j)) i (v (Fin.natAdd k 0)))) := by
  simp only [tachibanaTensor, bilinEndoAct, wedgeEndoBilin, LinearMap.mk₂_apply,
    evalCovTensor0_mkCovTensor0OfSlotwiseLinear, wedgeEndo_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let c₁ := evalCovTensor0 (A x) ![v (Fin.natAdd k 1), v (Fin.castAdd 2 i)]
  let c₀ := evalCovTensor0 (A x) ![v (Fin.natAdd k 0), v (Fin.castAdd 2 i)]
  have hsub : c₁ • v (Fin.natAdd k 0) - c₀ • v (Fin.natAdd k 1) =
      c₁ • v (Fin.natAdd k 0) + (-c₀) • v (Fin.natAdd k 1) := by
    rw [neg_smul, sub_eq_add_neg]
  rw [hsub, evalCovTensor0_update_add, evalCovTensor0_update_smul, evalCovTensor0_update_smul]
  ring

private def higherBilinTerm {x : M} (m : ℕ)
    (A : CovTensor0 I M 2 x) (T : CovTensor0 I M (m + 2) x)
    (r s p q : Fin 4)
    (hcov4 : ∀ u : Fin 4, u = r ∨ u = s ∨ u = p ∨ u = q)
    (hne : r ≠ s ∧ p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q) :
    CovTensor0 I M (m + 4) x :=
  let V := TangentSpace I x
  let pairIdx : Fin 2 → Fin (m + 4) := ![⟨r.1, by omega⟩, ⟨s.1, by omega⟩]
  let highIdx : Fin (m + 2) → Fin (m + 4) :=
    Fin.cons ⟨p.1, by omega⟩ (Fin.cons ⟨q.1, by omega⟩ fun j : Fin m ↦ ⟨j.1 + 4, by omega⟩)
  have hval_r : (pairIdx 0).1 = r.1 := rfl
  have hval_s : (pairIdx 1).1 = s.1 := rfl
  have hval_p : (highIdx 0).1 = p.1 := rfl
  have hval_q : (highIdx 1).1 = q.1 := rfl
  have hval_ss : ∀ w : Fin m, (highIdx w.succ.succ).1 = w.1 + 4 := fun w ↦ by
    simp [highIdx]
  have hss_ne_one : ∀ w : Fin m, (w.succ.succ : Fin (m + 2)) ≠ 1 := fun w h ↦
    Fin.succ_ne_zero w (Fin.succ_inj.mp h)
  have hsplit : ∀ i : Fin (m + 4),
      (∃ a : Fin 2,
        (∀ (v : Fin (m + 4) → V) (z : V),
          Function.update v i z ∘ pairIdx = Function.update (v ∘ pairIdx) a z) ∧
        (∀ (v : Fin (m + 4) → V) (z : V),
          Function.update v i z ∘ highIdx = v ∘ highIdx)) ∨
      (∃ b : Fin (m + 2),
        (∀ (v : Fin (m + 4) → V) (z : V),
          Function.update v i z ∘ pairIdx = v ∘ pairIdx) ∧
        (∀ (v : Fin (m + 4) → V) (z : V),
          Function.update v i z ∘ highIdx = Function.update (v ∘ highIdx) b z)) := by
    intro i
    by_cases hi : i.1 < 4
    · rcases hcov4 ⟨i.1, hi⟩ with h | h | h | h
      · refine Or.inl ⟨0, fun v z ↦ ?_, fun v z ↦ ?_⟩
        · have hi0 : i = pairIdx 0 := by ext; simpa [pairIdx] using congrArg Fin.val h
          rw [hi0]; ext u; fin_cases u
          · simp
          · have h10 : pairIdx 1 ≠ pairIdx 0 := by
              intro he; exact hne.1 (by ext; simpa [pairIdx] using congrArg Fin.val he.symm)
            simp [Function.update_of_ne h10]
        · have hi0 : i = pairIdx 0 := by ext; simpa [pairIdx] using congrArg Fin.val h
          rw [hi0]; ext u
          refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ ?_) u₁) u
          · have hd : highIdx 0 ≠ pairIdx 0 := by
              intro he
              exact hne.2.2.1 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he.symm)
            simp [Function.update_of_ne hd]
          · have hd : highIdx 1 ≠ pairIdx 0 := by
              intro he
              exact hne.2.2.2.1 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he.symm)
            simp [Function.update_of_ne hd]
          · have hd : highIdx u₂.succ.succ ≠ pairIdx 0 := by
              intro he; have := congrArg Fin.val he; rw [hval_ss, hval_r] at this; omega
            simp [Function.update_of_ne hd]
      · refine Or.inl ⟨1, fun v z ↦ ?_, fun v z ↦ ?_⟩
        · have hi1 : i = pairIdx 1 := by ext; simpa [pairIdx] using congrArg Fin.val h
          rw [hi1]; ext u; fin_cases u
          · have h01 : pairIdx 0 ≠ pairIdx 1 := by
              intro he; exact hne.1 (by ext; simpa [pairIdx] using congrArg Fin.val he)
            simp [Function.update_of_ne h01]
          · simp
        · have hi1 : i = pairIdx 1 := by ext; simpa [pairIdx] using congrArg Fin.val h
          rw [hi1]; ext u
          refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ ?_) u₁) u
          · have hd : highIdx 0 ≠ pairIdx 1 := by
              intro he
              exact hne.2.2.2.2.1 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he.symm)
            simp [Function.update_of_ne hd]
          · have hd : highIdx 1 ≠ pairIdx 1 := by
              intro he
              exact hne.2.2.2.2.2 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he.symm)
            simp [Function.update_of_ne hd]
          · have hd : highIdx u₂.succ.succ ≠ pairIdx 1 := by
              intro he; have := congrArg Fin.val he; rw [hval_ss, hval_s] at this; omega
            simp [Function.update_of_ne hd]
      · refine Or.inr ⟨0, fun v z ↦ ?_, fun v z ↦ ?_⟩
        · have hip : i = highIdx 0 := by ext; simpa [highIdx] using congrArg Fin.val h
          rw [hip]; ext u; fin_cases u
          · have hd : pairIdx 0 ≠ highIdx 0 := by
              intro he; exact hne.2.2.1 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he)
            simp [Function.update_of_ne hd]
          · have hd : pairIdx 1 ≠ highIdx 0 := by
              intro he
              exact hne.2.2.2.2.1 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he)
            simp [Function.update_of_ne hd]
        · have hip : i = highIdx 0 := by ext; simpa [highIdx] using congrArg Fin.val h
          rw [hip]; ext u
          refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ ?_) u₁) u
          · simp
          · have hd : highIdx 1 ≠ highIdx 0 := by
              intro he; exact hne.2.1 (by ext; simpa [highIdx] using congrArg Fin.val he.symm)
            simp [Function.update_of_ne hd]
          · have hd : highIdx u₂.succ.succ ≠ highIdx 0 := by
              intro he; have := congrArg Fin.val he; rw [hval_ss, hval_p] at this; omega
            simp [Function.update_of_ne hd]
      · refine Or.inr ⟨1, fun v z ↦ ?_, fun v z ↦ ?_⟩
        · have hiq : i = highIdx 1 := by ext; simpa [highIdx] using congrArg Fin.val h
          rw [hiq]; ext u; fin_cases u
          · have hd : pairIdx 0 ≠ highIdx 1 := by
              intro he
              exact hne.2.2.2.1 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he)
            simp [Function.update_of_ne hd]
          · have hd : pairIdx 1 ≠ highIdx 1 := by
              intro he
              exact hne.2.2.2.2.2 (by ext; simpa [pairIdx, highIdx] using congrArg Fin.val he)
            simp [Function.update_of_ne hd]
        · have hiq : i = highIdx 1 := by ext; simpa [highIdx] using congrArg Fin.val h
          rw [hiq]; ext u
          refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ ?_) u₁) u
          · have hd : highIdx 0 ≠ highIdx 1 := by
              intro he; exact hne.2.1 (by ext; simpa [highIdx] using congrArg Fin.val he)
            simp [Function.update_of_ne hd]
          · simp
          · have hd : highIdx u₂.succ.succ ≠ highIdx 1 := by
              intro he; have := congrArg Fin.val he; rw [hval_ss, hval_q] at this; omega
            simp [Function.update_of_ne hd, Function.update_of_ne (hss_ne_one u₂)]
    · let j0 : Fin m := ⟨i.1 - 4, by omega⟩
      have hij : i = highIdx j0.succ.succ := by
        ext; rw [hval_ss]; dsimp [j0]; omega
      refine Or.inr ⟨j0.succ.succ, fun v z ↦ ?_, fun v z ↦ ?_⟩
      · rw [hij]; ext u; fin_cases u
        · have hd : pairIdx 0 ≠ highIdx j0.succ.succ := by
            intro he; have := congrArg Fin.val he; rw [hval_r, hval_ss] at this; omega
          simp [Function.update_of_ne hd]
        · have hd : pairIdx 1 ≠ highIdx j0.succ.succ := by
            intro he; have := congrArg Fin.val he; rw [hval_s, hval_ss] at this; omega
          simp [Function.update_of_ne hd]
      · rw [hij]; ext u
        refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ ?_) u₁) u
        · have hd : highIdx 0 ≠ highIdx j0.succ.succ := by
            intro he; have := congrArg Fin.val he; rw [hval_p, hval_ss] at this; omega
          simp [Function.update_of_ne hd, Function.update_of_ne (Fin.succ_ne_zero _).symm]
        · have hd : highIdx 1 ≠ highIdx j0.succ.succ := by
            intro he; have := congrArg Fin.val he; rw [hval_q, hval_ss] at this; omega
          simp [Function.update_of_ne hd, Function.update_of_ne (hss_ne_one j0).symm]
        · by_cases hu : u₂ = j0
          · subst hu; simp
          · have hne1 : highIdx u₂.succ.succ ≠ highIdx j0.succ.succ := by
              intro he; apply hu; ext; have := congrArg Fin.val he; rw [hval_ss, hval_ss] at this
              omega
            have hne2 : u₂.succ.succ ≠ j0.succ.succ := by simpa using hu
            simp [Function.update_of_ne hne1, Function.update_of_ne hne2]
  mkCovTensor0OfSlotwiseLinear
    (fun v ↦ evalCovTensor0 A (v ∘ pairIdx) * evalCovTensor0 T (v ∘ highIdx))
    (fun v i a b ↦ by
      rcases hsplit i with ⟨u, hA, hT⟩ | ⟨u, hA, hT⟩
      · rw [hA, hA, hA, hT, hT, hT, evalCovTensor0_update_add]; ring
      · rw [hA, hA, hA, hT, hT, hT, evalCovTensor0_update_add]; ring)
    (fun v i c a ↦ by
      rcases hsplit i with ⟨u, hA, hT⟩ | ⟨u, hA, hT⟩
      · rw [hA, hA, hT, hT, evalCovTensor0_update_smul]; ring
      · rw [hA, hA, hT, hT, evalCovTensor0_update_smul]; ring)

private theorem evalCovTensor0_higherBilinTerm {x : M} (m : ℕ)
    (A : CovTensor0 I M 2 x) (T : CovTensor0 I M (m + 2) x)
    (r s p q : Fin 4) (hcov4) (hne) (v : Fin (m + 4) → TangentSpace I x) :
    evalCovTensor0 (higherBilinTerm m A T r s p q hcov4 hne) v =
      evalCovTensor0 A ![v ⟨r.1, by omega⟩, v ⟨s.1, by omega⟩] *
        evalCovTensor0 T
          (Fin.cons (v ⟨p.1, by omega⟩) (Fin.cons (v ⟨q.1, by omega⟩)
            fun j ↦ v ⟨j.1 + 4, by omega⟩)) := by
  rw [higherBilinTerm, evalCovTensor0_mkCovTensor0OfSlotwiseLinear]
  congr 2
  · ext u; fin_cases u <;> rfl
  · ext u
    refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ ?_) u₁) u <;> rfl

/-- Higher-order Kulkarni-Nomizu product `A ∧ T` of `A ∈ T^0_2(M)` and `T ∈ T^0_{m+2}(M)`
producing a `(0, m + 4)`-tensor field (`main.tex:123–124`). -/
def kulkarniNomizuHigher (A : TensorField0 I M 2) {m : ℕ}
    (T : TensorField0 I M (m + 2)) : TensorField0 I M (m + 4) :=
  fun x ↦
    higherBilinTerm m (A x) (T x) 0 3 1 2 (fun u ↦ by fin_cases u <;> decide) (by decide) +
      higherBilinTerm m (A x) (T x) 1 2 0 3 (fun u ↦ by fin_cases u <;> decide) (by decide) -
      higherBilinTerm m (A x) (T x) 0 2 1 3 (fun u ↦ by fin_cases u <;> decide) (by decide) -
      higherBilinTerm m (A x) (T x) 1 3 0 2 (fun u ↦ by fin_cases u <;> decide) (by decide)

@[simp]
theorem evalCovTensor0_kulkarniNomizuHigher (A : TensorField0 I M 2) {m : ℕ}
    (T : TensorField0 I M (m + 2)) (x : M) (v : Fin (m + 4) → TangentSpace I x) :
    evalCovTensor0 (kulkarniNomizuHigher A T x) v =
      evalCovTensor0 (A x) ![v 0, v 3] *
          evalCovTensor0 (T x) (Fin.cons (v 1) (Fin.cons (v 2) fun j ↦ v ⟨j.1 + 4, by omega⟩)) +
        evalCovTensor0 (A x) ![v 1, v 2] *
          evalCovTensor0 (T x) (Fin.cons (v 0) (Fin.cons (v 3) fun j ↦ v ⟨j.1 + 4, by omega⟩)) -
        evalCovTensor0 (A x) ![v 0, v 2] *
          evalCovTensor0 (T x) (Fin.cons (v 1) (Fin.cons (v 3) fun j ↦ v ⟨j.1 + 4, by omega⟩)) -
        evalCovTensor0 (A x) ![v 1, v 3] *
          evalCovTensor0 (T x) (Fin.cons (v 0) (Fin.cons (v 2) fun j ↦ v ⟨j.1 + 4, by omega⟩)) := by
  have h2 : (⟨2, by omega⟩ : Fin (m + 4)) = 2 := by
    ext; change 2 = 2 % (m + 4); rw [Nat.mod_eq_of_lt (by omega)]
  have h3 : (⟨3, by omega⟩ : Fin (m + 4)) = 3 := by
    ext; change 3 = 3 % (m + 4); rw [Nat.mod_eq_of_lt (by omega)]
  simp [kulkarniNomizuHigher, evalCovTensor0_higherBilinTerm, h2, h3]

/-- Higher-order `∧_T` operator `(X ∧_T Y)(X₁, X₂, ..., X_{m+2}) =
T(Y, X₁, X₃, ..., X_{m+2}) g(X, X₂) - T(X, X₁, X₃, ..., X_{m+2}) g(Y, X₂)` packaged as a
`(0, m + 4)`-tensor field `(∧_T)(X, Y, X₁, X₂, X₃, ..., X_{m+2})` (`main.tex:126`). -/
def wedgeHigherField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ}
    (T : TensorField0 I M (m + 2)) : TensorField0 I M (m + 4) :=
  fun x ↦
    higherBilinTerm m (metricField g x) (T x) 0 3 1 2
        (fun u ↦ by fin_cases u <;> decide) (by decide) -
      higherBilinTerm m (metricField g x) (T x) 1 3 0 2
        (fun u ↦ by fin_cases u <;> decide) (by decide)

@[simp]
theorem evalCovTensor0_wedgeHigherField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {m : ℕ} (T : TensorField0 I M (m + 2)) (x : M) (v : Fin (m + 4) → TangentSpace I x) :
    evalCovTensor0 (wedgeHigherField g T x) v =
      evalCovTensor0 (T x) (Fin.cons (v 1) (Fin.cons (v 2) fun j ↦ v ⟨j.1 + 4, by omega⟩)) *
          g x (v 0) (v 3) -
        evalCovTensor0 (T x) (Fin.cons (v 0) (Fin.cons (v 2) fun j ↦ v ⟨j.1 + 4, by omega⟩)) *
          g x (v 1) (v 3) := by
  have h2 : (⟨2, by omega⟩ : Fin (m + 4)) = 2 := by
    ext; change 2 = 2 % (m + 4); rw [Nat.mod_eq_of_lt (by omega)]
  have h3 : (⟨3, by omega⟩ : Fin (m + 4)) = 3 := by
    ext; change 3 = 3 % (m + 4); rw [Nat.mod_eq_of_lt (by omega)]
  simp [wedgeHigherField, evalCovTensor0_higherBilinTerm, h2, h3, mul_comm]

end DerivationsAndHigher

/-! ### 3. Curvature-Restricted Geometric Structures (Definitions 2.1–2.6) -/

section GeometricStructures

variable [FiniteDimensional ℝ E]

/-- Global `T`-recurrency `∇T = Π ⊗ T` (Eq. `(2.2)`, `main.tex:140–144`). -/
def IsTensorRecurrentWith (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (π₁ : SmoothForm I M ℝ 1) : Prop :=
  covDerivField g T = oneFormTensorProd π₁ T

theorem isTensorRecurrentWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (π₁ : SmoothForm I M ℝ 1) :
    IsTensorRecurrentWith g T π₁ ↔ covDerivField g T = oneFormTensorProd π₁ T := by
  rfl

/-- Open locus `{x ∈ M : (∇T)_x ≠ 0}` of Definition 2.1 (`main.tex:143`). -/
def tensorRecurrentLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) : Set M :=
  {x : M | covDerivField g T x ≠ 0}

@[simp]
theorem mem_tensorRecurrentLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (x : M) :
    x ∈ tensorRecurrentLocus g T ↔ covDerivField g T x ≠ 0 := by
  rfl

/-- Locus-restricted `T`-recurrency on `{x ∈ M : (∇T)_x ≠ 0}` (`main.tex:139–144`). -/
def IsTensorRecurrentOnLocusWith (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (π₁ : SmoothForm I M ℝ 1) : Prop :=
  ∀ x ∈ tensorRecurrentLocus g T, covDerivField g T x = oneFormTensorProd π₁ T x

theorem isTensorRecurrentOnLocusWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {k : ℕ} (T : TensorField0 I M k) (π₁ : SmoothForm I M ℝ 1) :
    IsTensorRecurrentOnLocusWith g T π₁ ↔
      ∀ x ∈ tensorRecurrentLocus g T, covDerivField g T x = oneFormTensorProd π₁ T x := by
  rfl

/-- Non-recurrent locus `{x ∈ M : ∀ ξ ∈ χ*(M), (∇T)_x ≠ (ξ ⊗ T)_x}` of Definition 2.2
(`main.tex:157`). -/
def tensorNonRecurrentLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) : Set M :=
  {x : M | ∀ ξ : SmoothForm I M ℝ 1, covDerivField g T x ≠ oneFormTensorProd ξ T x}

@[simp]
theorem mem_tensorNonRecurrentLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (x : M) :
    x ∈ tensorNonRecurrentLocus g T ↔
      ∀ ξ : SmoothForm I M ℝ 1, covDerivField g T x ≠ oneFormTensorProd ξ T x := by
  rfl

/-- Global `T`-quasi generalized recurrency `∇T = Π ⊗ T + Ψ ⊗ [g ∧ (g + η ⊗ η)]`
(Eq. `(2.3)`, `main.tex:149`). -/
def IsTensorQGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Ψ₁ η : SmoothForm I M ℝ 1) : Prop :=
  covDerivField g T = oneFormTensorProd π₁ T +
    oneFormTensorProd Ψ₁
      (kulkarniNomizuTensor0 (metricField g) (metricField g + oneFormTensorBilin η η))

theorem isTensorQGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Ψ₁ η : SmoothForm I M ℝ 1) :
    IsTensorQGKWith g T π₁ Ψ₁ η ↔
      covDerivField g T = oneFormTensorProd π₁ T +
        oneFormTensorProd Ψ₁
          (kulkarniNomizuTensor0 (metricField g) (metricField g + oneFormTensorBilin η η)) := by
  rfl

/-- Global `T`-quasi generalized recurrent like condition
`∇T = Π ⊗ T + Φ ⊗ (g ∧ g) + Ψ ⊗ [g ∧ (η ⊗ η)]` (`main.tex:172–173`). -/
def IsTensorQGKLikeWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Φ₁ Ψ₁ η : SmoothForm I M ℝ 1) : Prop :=
  covDerivField g T = oneFormTensorProd π₁ T +
    oneFormTensorProd Φ₁ (kulkarniNomizuTensor0 (metricField g) (metricField g)) +
    oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField g) (oneFormTensorBilin η η))

theorem isTensorQGKLikeWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Φ₁ Ψ₁ η : SmoothForm I M ℝ 1) :
    IsTensorQGKLikeWith g T π₁ Φ₁ Ψ₁ η ↔
      covDerivField g T = oneFormTensorProd π₁ T +
        oneFormTensorProd Φ₁ (kulkarniNomizuTensor0 (metricField g) (metricField g)) +
        oneFormTensorProd Ψ₁
          (kulkarniNomizuTensor0 (metricField g) (oneFormTensorBilin η η)) := by
  rfl

/-- Global `Z`-generalized recurrency `∇Z = Π ⊗ Z + Φ ⊗ g` for `Z ∈ T^0_2(M)` (`Z-GK_n`,
Eq. `(2.7)`, `main.tex:178–183`). -/
def IsTensorGeneralizedRecurrentWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Z : TensorField0 I M 2) (π₁ Φ₁ : SmoothForm I M ℝ 1) : Prop :=
  covDerivField g Z = oneFormTensorProd π₁ Z + oneFormTensorProd Φ₁ (metricField g)

theorem isTensorGeneralizedRecurrentWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Z : TensorField0 I M 2) (π₁ Φ₁ : SmoothForm I M ℝ 1) :
    IsTensorGeneralizedRecurrentWith g Z π₁ Φ₁ ↔
      covDerivField g Z = oneFormTensorProd π₁ Z + oneFormTensorProd Φ₁ (metricField g) := by
  rfl

/-- Locus `{x ∈ M : Q(g, T)_x ≠ 0}` for Deszcz `T`-pseudosymmetry (`main.tex:191`). -/
def tachibanaLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) : Set M :=
  {x : M | tachibanaTensor (metricField g) T x ≠ 0}

@[simp]
theorem mem_tachibanaLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (x : M) :
    x ∈ tachibanaLocus g T ↔ tachibanaTensor (metricField g) T x ≠ 0 := by
  rfl

section CurvatureStructures

variable [T2Space M]

/-- Recurrent manifold (`K_n`, i.e., `R-K_n`) with associated `1`-form `Π` (`main.tex:169`). -/
def IsRecurrentWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ : SmoothForm I M ℝ 1) : Prop :=
  IsTensorRecurrentWith g (riemannField g) π₁

theorem isRecurrentWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ : SmoothForm I M ℝ 1) :
    IsRecurrentWith g π₁ ↔ IsTensorRecurrentWith g (riemannField g) π₁ := by
  rfl

/-- Ricci recurrent manifold (`S-K_n`) with associated `1`-form `Π` (`main.tex:169`). -/
def IsRicciRecurrentWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ : SmoothForm I M ℝ 1) : Prop :=
  IsTensorRecurrentWith g (ricciField g) π₁

theorem isRicciRecurrentWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ : SmoothForm I M ℝ 1) :
    IsRicciRecurrentWith g π₁ ↔ IsTensorRecurrentWith g (ricciField g) π₁ := by
  rfl

/-- Quasi generalized recurrent manifold (`QGK_n`) with `(Π, Ψ, η)` (`main.tex:169`). -/
def IsQGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Ψ₁ η : SmoothForm I M ℝ 1) : Prop :=
  IsTensorQGKWith g (riemannField g) π₁ Ψ₁ η

theorem isQGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Ψ₁ η : SmoothForm I M ℝ 1) :
    IsQGKWith g π₁ Ψ₁ η ↔ IsTensorQGKWith g (riemannField g) π₁ Ψ₁ η := by
  rfl

/-- Quasi generalized recurrent like manifold (`QGK_n`-like) with `(Π, Φ, Ψ, η)`
(`main.tex:172–173`). -/
def IsQGKLikeWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Φ₁ Ψ₁ η : SmoothForm I M ℝ 1) : Prop :=
  IsTensorQGKLikeWith g (riemannField g) π₁ Φ₁ Ψ₁ η

theorem isQGKLikeWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Φ₁ Ψ₁ η : SmoothForm I M ℝ 1) :
    IsQGKLikeWith g π₁ Φ₁ Ψ₁ η ↔ IsTensorQGKLikeWith g (riemannField g) π₁ Φ₁ Ψ₁ η := by
  rfl

/-- Global `T`-hyper generalized recurrency `∇T = Π ⊗ T + Ψ ⊗ (g ∧ S)`
(Eq. `(2.4)`, `main.tex:152`). -/
def IsTensorHGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Ψ₁ : SmoothForm I M ℝ 1) : Prop :=
  covDerivField g T = oneFormTensorProd π₁ T +
    oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField g) (ricciField g))

theorem isTensorHGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Ψ₁ : SmoothForm I M ℝ 1) :
    IsTensorHGKWith g T π₁ Ψ₁ ↔
      covDerivField g T = oneFormTensorProd π₁ T +
        oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) := by
  rfl

/-- Hyper generalized recurrent manifold (`HGK_n`) with `(Π, Ψ)` (`main.tex:169`). -/
def IsHGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Ψ₁ : SmoothForm I M ℝ 1) : Prop :=
  IsTensorHGKWith g (riemannField g) π₁ Ψ₁

theorem isHGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Ψ₁ : SmoothForm I M ℝ 1) :
    IsHGKWith g π₁ Ψ₁ ↔ IsTensorHGKWith g (riemannField g) π₁ Ψ₁ := by
  rfl

/-- Global `T`-weakly generalized recurrency `∇T = Π ⊗ T + Ψ ⊗ (S ∧ S)`
(Eq. `(2.5)`, `main.tex:155`). -/
def IsTensorWGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Ψ₁ : SmoothForm I M ℝ 1) : Prop :=
  covDerivField g T = oneFormTensorProd π₁ T +
    oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (ricciField g) (ricciField g))

theorem isTensorWGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Ψ₁ : SmoothForm I M ℝ 1) :
    IsTensorWGKWith g T π₁ Ψ₁ ↔
      covDerivField g T = oneFormTensorProd π₁ T +
        oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) := by
  rfl

/-- Weakly generalized recurrent manifold (`WGK_n`) with `(Π, Ψ)` (`main.tex:169`). -/
def IsWGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Ψ₁ : SmoothForm I M ℝ 1) : Prop :=
  IsTensorWGKWith g (riemannField g) π₁ Ψ₁

theorem isWGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Ψ₁ : SmoothForm I M ℝ 1) :
    IsWGKWith g π₁ Ψ₁ ↔ IsTensorWGKWith g (riemannField g) π₁ Ψ₁ := by
  rfl

/-- Global `T`-super generalized recurrency (`T-SGK_n`) with associated `1`-forms `(Π, Φ, Ψ, Θ)`:
`∇T = Π ⊗ T + Φ ⊗ (S ∧ S) + Ψ ⊗ (g ∧ S) + Θ ⊗ (g ∧ g)` (Eqs. `(2.6)` and `(3.1)`,
`main.tex:163–166, 218–220`). -/
def IsTensorSGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1) : Prop :=
  covDerivField g T = oneFormTensorProd π₁ T +
    oneFormTensorProd Φ₁ (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) +
    oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) +
    oneFormTensorProd Θ₁ (kulkarniNomizuTensor0 (metricField g) (metricField g))

theorem isTensorSGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1) :
    IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁ ↔
      covDerivField g T = oneFormTensorProd π₁ T +
        oneFormTensorProd Φ₁ (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) +
        oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) +
        oneFormTensorProd Θ₁ (kulkarniNomizuTensor0 (metricField g) (metricField g)) := by
  rfl

/-- Super generalized recurrent manifold (`SGK_n`, i.e., `R-SGK_n`) with associated `1`-forms
`(Π, Φ, Ψ, Θ)` (`main.tex:169, 218–220`). -/
def IsSGKWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1) : Prop :=
  IsTensorSGKWith g (riemannField g) π₁ Φ₁ Ψ₁ Θ₁

theorem isSGKWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1) :
    IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁ ↔ IsTensorSGKWith g (riemannField g) π₁ Φ₁ Ψ₁ Θ₁ := by
  rfl

/-- Properness locus of Definition 2.3 (`main.tex:166`): points where `(∇T)_x` does not lie in
the `1`-form span of `{T_x, (S ∧ S)_x, (g ∧ S)_x}`. -/
def tensorSGKLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) : Set M :=
  {x : M | ∀ ξ ζ θ : SmoothForm I M ℝ 1,
    covDerivField g T x - oneFormTensorProd ξ T x -
      oneFormTensorProd ζ (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) x -
      oneFormTensorProd θ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) x ≠ 0}

@[simp]
theorem mem_tensorSGKLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (x : M) :
    x ∈ tensorSGKLocus g T ↔
      ∀ ξ ζ θ : SmoothForm I M ℝ 1,
        covDerivField g T x - oneFormTensorProd ξ T x -
          oneFormTensorProd ζ (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) x -
          oneFormTensorProd θ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) x ≠ 0 := by
  rfl

/-- Locus-restricted `T-SGK_n` condition on `tensorSGKLocus g T` (`main.tex:162–167`). -/
def IsTensorSGKOnLocusWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1) : Prop :=
  ∀ x ∈ tensorSGKLocus g T,
    covDerivField g T x = oneFormTensorProd π₁ T x +
      oneFormTensorProd Φ₁ (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) x +
      oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) x +
      oneFormTensorProd Θ₁ (kulkarniNomizuTensor0 (metricField g) (metricField g)) x

theorem isTensorSGKOnLocusWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TensorField0 I M 4) (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1) :
    IsTensorSGKOnLocusWith g T π₁ Φ₁ Ψ₁ Θ₁ ↔
      ∀ x ∈ tensorSGKLocus g T,
        covDerivField g T x = oneFormTensorProd π₁ T x +
          oneFormTensorProd Φ₁ (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) x +
          oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) x +
          oneFormTensorProd Θ₁ (kulkarniNomizuTensor0 (metricField g) (metricField g)) x := by
  rfl

/-- Ricci generalized recurrent manifold (`S-GK_n`) with `(Π, Φ)` (`main.tex:184`). -/
def IsRicciGeneralizedRecurrentWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Φ₁ : SmoothForm I M ℝ 1) : Prop :=
  IsTensorGeneralizedRecurrentWith g (ricciField g) π₁ Φ₁

theorem isRicciGeneralizedRecurrentWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ Φ₁ : SmoothForm I M ℝ 1) :
    IsRicciGeneralizedRecurrentWith g π₁ Φ₁ ↔
      IsTensorGeneralizedRecurrentWith g (ricciField g) π₁ Φ₁ := by
  rfl

/-- `T`-semisymmetric manifold (`T-SS_n`): `R · T = 0` (`main.tex:187–188`). -/
def IsTensorSemisymmetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) : Prop :=
  tensor04Act g (riemannField g) T = 0

theorem isTensorSemisymmetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) :
    IsTensorSemisymmetric g T ↔ tensor04Act g (riemannField g) T = 0 := by
  rfl

/-- Semisymmetric manifold (`SS_n`, i.e., `R-SS_n`): `R · R = 0` (`main.tex:193`). -/
def IsSemisymmetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  IsTensorSemisymmetric g (riemannField g)

theorem isSemisymmetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSemisymmetric g ↔ IsTensorSemisymmetric g (riemannField g) := by
  rfl

/-- `T`-pseudosymmetric manifold in the sense of Deszcz (`T-PS_n`): `R · T = L_T Q(g, T)` on
`{x ∈ M : Q(g, T)_x ≠ 0}` (`main.tex:189–192`). -/
def IsTensorPseudosymmetricWith (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (L_T : M → ℝ) : Prop :=
  ∀ x ∈ tachibanaLocus g T,
    tensor04Act g (riemannField g) T x = L_T x • tachibanaTensor (metricField g) T x

theorem isTensorPseudosymmetricWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {k : ℕ} (T : TensorField0 I M k) (L_T : M → ℝ) :
    IsTensorPseudosymmetricWith g T L_T ↔
      ∀ x ∈ tachibanaLocus g T,
        tensor04Act g (riemannField g) T x = L_T x • tachibanaTensor (metricField g) T x := by
  rfl

/-- Pseudosymmetric manifold (`PS_n`, i.e., `R-PS_n`) with factor `L_R` (`main.tex:193`). -/
def IsPseudosymmetricWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (L_R : M → ℝ) : Prop :=
  IsTensorPseudosymmetricWith g (riemannField g) L_R

theorem isPseudosymmetricWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (L_R : M → ℝ) :
    IsPseudosymmetricWith g L_R ↔ IsTensorPseudosymmetricWith g (riemannField g) L_R := by
  rfl

/-- Roter type manifold (`RT_n`): `R = N₁ (g ∧ g) + N₂ (g ∧ S) + N₃ (S ∧ S)` for smooth scalar
functions `N₁, N₂, N₃ ∈ C^∞(M)` (`main.tex:196–198`). -/
def IsRoterTypeWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (N₁ N₂ N₃ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ N₁ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ N₂ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ N₃ ∧
    riemannField g =
      N₁ • kulkarniNomizuTensor0 (metricField g) (metricField g) +
        N₂ • kulkarniNomizuTensor0 (metricField g) (ricciField g) +
        N₃ • kulkarniNomizuTensor0 (ricciField g) (ricciField g)

theorem isRoterTypeWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (N₁ N₂ N₃ : M → ℝ) :
    IsRoterTypeWith g N₁ N₂ N₃ ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ N₁ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ N₂ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ N₃ ∧
        riemannField g =
          N₁ • kulkarniNomizuTensor0 (metricField g) (metricField g) +
            N₂ • kulkarniNomizuTensor0 (metricField g) (ricciField g) +
            N₃ • kulkarniNomizuTensor0 (ricciField g) (ricciField g) := by
  rfl

/-- Proper Roter type manifold: Roter type with nowhere-vanishing `N₃` (`main.tex:198, 440`). -/
def IsProperRoterTypeWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (N₁ N₂ N₃ : M → ℝ) : Prop :=
  IsRoterTypeWith g N₁ N₂ N₃ ∧ ∀ x : M, N₃ x ≠ 0

theorem isProperRoterTypeWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (N₁ N₂ N₃ : M → ℝ) :
    IsProperRoterTypeWith g N₁ N₂ N₃ ↔ IsRoterTypeWith g N₁ N₂ N₃ ∧ ∀ x : M, N₃ x ≠ 0 := by
  rfl

/-- Einstein semi-Riemannian manifold: `S = (κ / n) g` (`main.tex:202`). -/
def IsEinsteinManifold (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ricciField g = (fun x ↦ scalarCurv g x / (Module.finrank ℝ E : ℝ)) • metricField g

theorem isEinsteinManifold_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinsteinManifold g ↔
      ricciField g = (fun x ↦ scalarCurv g x / (Module.finrank ℝ E : ℝ)) • metricField g := by
  rfl

/-- `Ein(2)` condition `a₁ S² + a₂ S + a₃ g = 0` for smooth functions `a₁, a₂, a₃ ∈ C^∞(M)`
(`main.tex:202–203`). -/
def IsEin2With (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (a₁ a₂ a₃ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ a₁ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ a₂ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ a₃ ∧
    a₁ • ricciSqField g + a₂ • ricciField g + a₃ • metricField g = 0

theorem isEin2With_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (a₁ a₂ a₃ : M → ℝ) :
    IsEin2With g a₁ a₂ a₃ ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ a₁ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ a₂ ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ a₃ ∧
        a₁ • ricciSqField g + a₂ • ricciField g + a₃ • metricField g = 0 := by
  rfl

/-- Proper `Ein(2)` condition with nowhere-vanishing `S²`-coefficient `a₁`
(`main.tex:202, 316`). -/
def IsProperEin2With (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (a₁ a₂ a₃ : M → ℝ) : Prop :=
  IsEin2With g a₁ a₂ a₃ ∧ ∀ x : M, a₁ x ≠ 0

theorem isProperEin2With_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (a₁ a₂ a₃ : M → ℝ) :
    IsProperEin2With g a₁ a₂ a₃ ↔ IsEin2With g a₁ a₂ a₃ ∧ ∀ x : M, a₁ x ≠ 0 := by
  rfl

/-- Existence of a proper `Ein(2)` relation on `(M, g)`. -/
def IsProperEin2 (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ a₁ a₂ a₃ : M → ℝ, IsProperEin2With g a₁ a₂ a₃

theorem isProperEin2_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsProperEin2 g ↔ ∃ a₁ a₂ a₃ : M → ℝ, IsProperEin2With g a₁ a₂ a₃ := by
  rfl

/-- Quasi-Einstein manifold: `S = α g + β (η ⊗ η)` for smooth `α, β ∈ C^∞(M)` and smooth `1`-form
`η ∈ χ*(M)` (Eq. `(2.8)`, `main.tex:206–209`). -/
def IsQuasiEinsteinWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α β : M → ℝ) (η : SmoothForm I M ℝ 1) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ α ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ β ∧
    ricciField g = α • metricField g + β • oneFormTensorBilin η η

theorem isQuasiEinsteinWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α β : M → ℝ) (η : SmoothForm I M ℝ 1) :
    IsQuasiEinsteinWith g α β η ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ α ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ β ∧
        ricciField g = α • metricField g + β • oneFormTensorBilin η η := by
  rfl

end CurvatureStructures

end GeometricStructures

end

end Papers.arxiv_1504_02535
