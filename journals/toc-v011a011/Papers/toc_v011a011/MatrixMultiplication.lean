module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Landsberg and Giorgio Ottaviani,
   "New Lower Bounds for the Border Rank of Matrix Multiplication", toc-v011a011, DOI:
   https://doi.org/10.4086/toc.2015.v011a011. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v011a011.KoszulFlattening
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Border rank lower bounds for matrix multiplication: Theorem 1.1 and Corollary 1.2

This module formalizes Section 3 and the headline results of Section 1 of
J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the Border Rank of Matrix
Multiplication* (Theory of Computing, 2015, `doi:10.4086/toc.2015.v011a011`).

## Main definitions

* `Papers.toc_v011a011.polyMulProj`: the surjective polynomial multiplication map
  $\pi : (\mathrm{Fin}\, m \times \mathrm{Fin}\, n \to \mathbb{C}) \to
  (\mathrm{Fin}\, (m + n - 1) \to \mathbb{C})$ realizing the projection $M \otimes U \to A'$.
* `Papers.toc_v011a011.psiMap`: the reduced Koszul map
  $\psi_p : \Lambda^p(M \otimes U) \otimes U \to M^* \otimes \Lambda^{p+1}(M \otimes U)$ (eq. 3.2).
* `Papers.toc_v011a011.psiProjMap`: the restricted map
  $\psi'_p : U \otimes \Lambda^p A' \to M^* \otimes \Lambda^{p+1} A'$ (eq. 3.6).

## Main results

* `Papers.toc_v011a011.psiProjMap_injective`: injectivity of $\psi'_{n-1}$ for $1 \le n \le m$.
* `Papers.toc_v011a011.koszulFlattening_restrictedMM_injective`: injectivity of
  $(T')_{A'}^{\wedge (n-1)}$ where $T' = \tilde{\pi}(M_{\langle m, n, l \rangle})$.
* `Papers.toc_v011a011.theorem_1_1_mul` and `Papers.toc_v011a011.theorem_1_1`:
  **Theorem 1.1**, $\underline{\mathbf{R}}(M_{\langle m, n, l \rangle}) \ge
  \frac{nl(n + m - 1)}{m}$ for $n \le m$, $1 \le m$, $1 \le l$.
* `Papers.toc_v011a011.theorem_1_1_cslib_isDegen`: direct corollary for algebraic degenerations
  `Cslib.Tensor.IsDegen h (Cslib.Tensor.mm m n l) (Cslib.Tensor.unit r)` over `ℂ`.
* `Papers.toc_v011a011.corollary_1_2_rect` and `Papers.toc_v011a011.corollary_1_2_square`:
  **Corollary 1.2**, $\underline{\mathbf{R}}(M_{\langle n, n, l \rangle}) \ge 2nl - l$ and
  $\underline{\mathbf{R}}(M_{\langle n, n, n \rangle}) \ge 2n^2 - n$.
* `Papers.toc_v011a011.borderRank_mm_3_3_3`:
  $15 \le \underline{\mathbf{R}}(M_{\langle 3, 3, 3 \rangle})$.
* `Papers.toc_v011a011.beats_lickteig_bound`: $2n^2 - n > \frac{3}{2} n^2 + \frac{1}{2} n - 1$
  for all $n \ge 3$.
-/

public section

open scoped TensorProduct

namespace Papers.toc_v011a011

section PolynomialEvaluation

/-- Point evaluation functional on coefficient vectors of polynomials of degree `< d`. -/
noncomputable def polyEvalDual (d : ℕ) (x : ℂ) : Module.Dual ℂ (Fin d → ℂ) where
  toFun v := ∑ r : Fin d, v r * x ^ r.val
  map_add' v₁ v₂ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring

@[simp]
theorem polyEvalDual_single (d : ℕ) (x : ℂ) (r : Fin d) :
    polyEvalDual d x (Pi.single r 1) = x ^ r.val := by
  classical
  simp [polyEvalDual, Pi.single_apply, ite_mul]

/-- Any `d` distinct evaluation points yield a basis (in particular, a spanning set) of the dual
space `Module.Dual ℂ (Fin d → ℂ)`. -/
theorem polyEvalDual_linearIndependent {d : ℕ} {x : Fin d → ℂ} (hx : Function.Injective x) :
    LinearIndependent ℂ (fun i : Fin d ↦ polyEvalDual d (x i)) := by
  -- Dual of a finite-dimensional space has dimension `d`; equivalently, the evaluation map
  -- `(Fin d → ℂ) → (Fin d → ℂ)` sending `v ↦ (i ↦ polyEvalDual d (x i) v)` is injective.
  have hinj : Function.Injective
      (fun v : Fin d → ℂ ↦ fun i : Fin d ↦ polyEvalDual d (x i) v) := by
    intro v₁ v₂ hv
    have hdiff : ∀ i : Fin d, polyEvalDual d (x i) (v₁ - v₂) = 0 := fun i ↦ by
      rw [map_sub, sub_eq_zero]; exact congrFun hv i
    let P : Polynomial ℂ := ∑ r : Fin d, Polynomial.monomial r.val ((v₁ - v₂) r)
    have hP_eval : ∀ z : ℂ, P.eval z = polyEvalDual d z (v₁ - v₂) := fun z ↦ by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [polyEvalDual, Polynomial.eval_monomial, sub_mul, Finset.sum_sub_distrib]
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg : P.natDegree < d := by
        have hle : P.degree ≤ ↑(d - 1) := by
          refine Polynomial.degree_sum_le _ _ |>.trans (Finset.sup_le fun r _ ↦ ?_)
          exact (Polynomial.degree_monomial_le r.val _).trans
            (WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt r.isLt))
        have hnd : P.natDegree ≤ d - 1 := Polynomial.natDegree_le_of_degree_le hle
        rcases d with _ | d'
        · exact (hne (by simp [P])).elim
        · omega
      have hsub : Finset.univ.image x ⊆ P.roots.toFinset := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, hP_eval]
        exact hdiff i
      have hcard : d ≤ P.roots.card := by
        calc d = (Finset.univ : Finset (Fin d)).card := (Finset.card_fin d).symm
          _ = (Finset.univ.image x).card := (Finset.card_image_of_injective _ hx).symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
      have hroots := Polynomial.card_roots' P
      omega
    ext r
    have hcoeff : P.coeff r.val = 0 := by rw [hP0]; simp
    have hcoeff' : P.coeff r.val = (v₁ - v₂) r := by
      change Polynomial.lcoeff ℂ r.val P = (v₁ - v₂) r
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single r _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · simp
      · intro s _ hs; simp [Fin.val_ne_of_ne hs]
    exact sub_eq_zero.mp (hcoeff'.symm.trans hcoeff)
  -- The linear map `v ↦ (i ↦ polyEvalDual d (x i) v)` is bijective, hence its transpose is
  -- injective, giving linear independence of `polyEvalDual d (x i)`.
  let E : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun v i ↦ polyEvalDual d (x i) v
      map_add' := fun v₁ v₂ ↦ by funext i; simp
      map_smul' := fun c v ↦ by funext i; simp }
  have hsurj : Function.Surjective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨v, hv⟩ := hsurj (Pi.single i₀ (1 : ℂ))
  have h0 : (∑ i : Fin d, c i • polyEvalDual d (x i)) v = 0 := by rw [hc]; rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
  have hEv : ∀ i, polyEvalDual d (x i) v = (Pi.single i₀ (1 : ℂ) : Fin d → ℂ) i := fun i ↦
    by simpa [E] using congrFun hv i
  simp only [hEv, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h0
  exact hi₀ h0

/-- Any `d` distinct points yield a spanning family `polyEvalDual d (x i)` of
`Module.Dual ℂ (Fin d → ℂ)`. -/
theorem span_polyEvalDual_eq_top {d : ℕ} {x : Fin d → ℂ} (hx : Function.Injective x) :
    Submodule.span ℂ (Set.range (fun i : Fin d ↦ polyEvalDual d (x i))) = ⊤ := by
  have hli := polyEvalDual_linearIndependent hx
  have hcard : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun i : Fin d ↦ polyEvalDual d (x i)))) =
      Module.finrank ℂ (Module.Dual ℂ (Fin d → ℂ)) := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun]
  exact Submodule.eq_top_of_finrank_eq hcard

end PolynomialEvaluation

section PairingLaplace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Laplace expansion of `exteriorPower.pairingDual` on `wedgeRight p ω v`:
expanding along the last slot gives a signed sum over `a : Fin (p + 1)`. -/
theorem pairingDual_ιMulti_wedgeRight (p : ℕ) (φ : Fin (p + 1) → Module.Dual ℂ V)
    (ω : ⋀[ℂ]^p V) (v : V) :
    exteriorPower.pairingDual ℂ V (p + 1) (exteriorPower.ιMulti ℂ (p + 1) φ)
        (wedgeRight p ω v) =
      ∑ a : Fin (p + 1),
        (-1 : ℂ) ^ (a.val + p) * φ a v *
          exteriorPower.pairingDual ℂ V p
            (exteriorPower.ιMulti ℂ p (φ ∘ a.succAbove)) ω := by
  -- Both sides are `ℂ`-linear in `ω : ⋀^p V`, so check on spanning pure wedges `ιMulti w`.
  let lhs : ⋀[ℂ]^p V →ₗ[ℂ] ℂ :=
    (exteriorPower.pairingDual ℂ V (p + 1) (exteriorPower.ιMulti ℂ (p + 1) φ)).comp
      ((wedgeRight p).flip v)
  let rhs : ⋀[ℂ]^p V →ₗ[ℂ] ℂ :=
    ∑ a : Fin (p + 1), ((-1 : ℂ) ^ (a.val + p) * φ a v) •
      exteriorPower.pairingDual ℂ V p (exteriorPower.ιMulti ℂ p (φ ∘ a.succAbove))
  suffices h : lhs = rhs by
    simpa [lhs, rhs, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
      LinearMap.congr_fun h ω
  refine LinearMap.ext_on (exteriorPower.ιMulti_span ℂ p V) ?_
  rintro _ ⟨w, rfl⟩
  simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, wedgeRight_ιMulti]
  -- Evaluate `pairingDual` via `Matrix.det` and apply `Matrix.det_succ_column` at `Fin.last p`.
  have hp_eval : ∀ (k : ℕ) (ψ : Fin k → Module.Dual ℂ V) (u : Fin k → V),
      exteriorPower.pairingDual ℂ V k (exteriorPower.ιMulti ℂ k ψ)
        (exteriorPower.ιMulti ℂ k u) = (Matrix.of fun i j ↦ ψ i (u j)).det := by
    intro k ψ u
    rw [exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
    rfl
  rw [hp_eval]
  have hdet := Matrix.det_succ_column
    (Matrix.of fun i j : Fin (p + 1) ↦ φ i (Fin.snoc (α := fun _ ↦ V) w v j)) (Fin.last p)
  rw [hdet]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hp_eval]
  have hsub :
      (Matrix.of fun i j : Fin (p + 1) ↦ φ i (Fin.snoc (α := fun _ ↦ V) w v j)).submatrix
        a.succAbove (Fin.last p).succAbove =
      Matrix.of fun i j : Fin p ↦ φ (a.succAbove i) (w j) := by
    ext i j
    simp [Fin.succAbove_last, Fin.snoc]
  rw [hsub]
  simp only [Matrix.of_apply, Fin.snoc_last, Fin.val_last, Function.comp_apply]

end PairingLaplace

section RestrictedMatrixMultiplication

/-- Surjective polynomial multiplication map
$\pi : (\mathrm{Fin}\, m \times \mathrm{Fin}\, n \to \mathbb{C}) \to
(\mathrm{Fin}\, (m + n - 1) \to \mathbb{C})$ realizing the projection $M \otimes U \to A'$. -/
noncomputable def polyMulProj (m n : ℕ) :
    (Fin m × Fin n → ℂ) →ₗ[ℂ] (Fin (m + n - 1) → ℂ) where
  toFun v r := ∑ p : Fin m × Fin n, if p.1.val + p.2.val = r.val then v p else 0
  map_add' v₁ v₂ := by
    funext r
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  map_smul' c v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring

/-- Value of `polyMulProj m n` on a standard basis vector `Pi.single (i, j) 1`. -/
theorem polyMulProj_single {m n : ℕ} (i : Fin m) (j : Fin n) :
    polyMulProj m n (Pi.single (i, j) 1) =
      Pi.single ⟨i.val + j.val, by omega⟩ (1 : ℂ) := by
  classical
  funext r
  simp only [polyMulProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [Finset.sum_eq_single (i, j) _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · simp only [ite_true, Fin.ext_iff]
    by_cases h : i.val + j.val = r.val
    · simp [h]
    · simp [h, Ne.symm h]
  · intro p _ hp
    simp [hp]

/-- For `1 ≤ m` and `1 ≤ n`, `polyMulProj m n` is surjective. -/
theorem polyMulProj_surjective {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Surjective (polyMulProj m n) := by
  classical
  intro w
  -- Every `r < m + n - 1` can be written as `i + j` with `i < m` and `j < n`.
  let sec : Fin (m + n - 1) → Fin m × Fin n := fun r ↦
    (⟨min r.val (m - 1), by omega⟩, ⟨r.val - min r.val (m - 1), by omega⟩)
  refine ⟨∑ r : Fin (m + n - 1), w r • Pi.single (sec r) 1, ?_⟩
  rw [map_sum]
  have hsum : ∀ r : Fin (m + n - 1),
      polyMulProj m n (w r • Pi.single (sec r) 1) = w r • Pi.single r 1 := fun r ↦ by
    rw [map_smul, polyMulProj_single]
    congr 2
    ext
    dsimp only [sec]
    omega
  simp_rw [hsum]
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

/-- The restricted matrix multiplication tensor $T' = \tilde{\pi}(M_{\langle m, n, l \rangle})$
in $A' \otimes B \otimes C$ with $A' = \mathrm{Fin}\, (m + n - 1) \to \mathbb{C}$. -/
noncomputable def restrictedMM (m n l : ℕ) :
    (Fin (m + n - 1) → ℂ) ⊗[ℂ] (Fin n × Fin l → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ) :=
  mapA (polyMulProj m n) (matrixMulTensor m n l)

/-- Explicit sum expansion of `restrictedMM m n l`. -/
theorem restrictedMM_eq_sum (m n l : ℕ) :
    restrictedMM m n l =
      ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin l,
        pureTensor (Pi.single ⟨i.val + j.val, by omega⟩ (1 : ℂ))
          (Pi.single (j, k) 1) (Pi.single (i, k) 1) := by
  rw [restrictedMM, matrixMulTensor_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mapA_pureTensor, polyMulProj_single]

/-- **Core injectivity theorem (Section 3, eq. 3.6)**: for $1 \le n \le m$, the Koszul flattening
$(T')_{A'}^{\wedge (n - 1)} : B^* \otimes \Lambda^{n-1} A' \to \Lambda^n A' \otimes C$ of the
restricted matrix multiplication tensor $T' = \tilde{\pi}(M_{\langle m, n, l \rangle})$ is
injective. -/
theorem koszulFlattening_restrictedMM_injective {m n l : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Function.Injective (koszulFlattening (n - 1) (restrictedMM m n l)) := by
  classical
  -- Show every `u ∈ ker (koszulFlattening (n - 1) (restrictedMM m n l))` is annihilated by a
  -- spanning set of dual functionals on `B* ⊗ ⋀^(n - 1) A'`.
  set d := m + n - 1
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hn1 : (n - 1) + 1 = n := by omega
  -- Helper: evaluate a test functional `Φ_{P, k₀, x}` on `koszulFlattening (n - 1) (restrictedMM)`
  -- where `P : Polynomial ℂ` has degree `< m`, `k₀ : Fin l`, and `x : Fin n → ℂ`.
  have hvanish : ∀ (P : Polynomial ℂ), P.natDegree < m → ∀ (k₀ : Fin l)
      (x : Fin ((n - 1) + 1) → ℂ),
      (∑ a : Fin ((n - 1) + 1),
        (-1 : ℂ) ^ (a.val + (n - 1)) * P.eval (x a) *
          TensorProduct.dualDistrib ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ)) (⋀[ℂ]^(n - 1) (Fin d → ℂ))
            ((LinearMap.applyₗ (R := ℂ) (∑ j : Fin n, (x a) ^ j.val • Pi.single (j, k₀) (1 : ℂ)))
              ⊗ₜ[ℂ]
              exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
                (exteriorPower.ιMulti ℂ (n - 1) (fun t ↦ polyEvalDual d (x (a.succAbove t)))))
            u) = 0 := by
    intro P hPdeg k₀ x
    -- Define the functional `ψC : (Fin m × Fin l → ℂ) →ₗ[ℂ] ℂ` pairing `c` with `P` at `k₀`.
    let ψC : Module.Dual ℂ (Fin m × Fin l → ℂ) :=
      { toFun := fun c ↦ ∑ i : Fin m, P.coeff i.val * c (i, k₀)
        map_add' := fun c₁ c₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun z c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    let ψA : Module.Dual ℂ (⋀[ℂ]^((n - 1) + 1) (Fin d → ℂ)) :=
      exteriorPower.pairingDual ℂ (Fin d → ℂ) ((n - 1) + 1)
        (exteriorPower.ιMulti ℂ ((n - 1) + 1) (fun a ↦ polyEvalDual d (x a)))
    let Φ : Module.Dual ℂ (⋀[ℂ]^((n - 1) + 1) (Fin d → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)) :=
      TensorProduct.dualDistrib ℂ _ _ (ψA ⊗ₜ[ℂ] ψC)
    -- `Φ (koszulFlattening (n - 1) (restrictedMM m n l) u) = 0`.
    have hΦ0 : Φ (koszulFlattening (n - 1) (restrictedMM m n l) u) = 0 := by
      rw [hu, map_zero]
    -- Identify `Φ ∘ koszulFlattening (n - 1) (restrictedMM m n l)` on pure tensors `β ⊗ₜ ω`.
    let rhsMap : Module.Dual ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^(n - 1) (Fin d → ℂ)) :=
      ∑ a : Fin ((n - 1) + 1), ((-1 : ℂ) ^ (a.val + (n - 1)) * P.eval (x a)) •
        TensorProduct.dualDistrib ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ)) (⋀[ℂ]^(n - 1) (Fin d → ℂ))
          ((LinearMap.applyₗ (R := ℂ) (∑ j : Fin n, (x a) ^ j.val • Pi.single (j, k₀) (1 : ℂ)))
            ⊗ₜ[ℂ]
            exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
              (exteriorPower.ιMulti ℂ (n - 1) (fun t ↦ polyEvalDual d (x (a.succAbove t)))))
    have heq : Φ.comp (koszulFlattening (n - 1) (restrictedMM m n l)) = rhsMap := by
      apply TensorProduct.ext'
      intro β ω
      simp only [LinearMap.comp_apply, rhsMap, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, TensorProduct.dualDistrib_apply, LinearMap.applyₗ_apply_apply, map_sum,
        map_smul]
      rw [restrictedMM_eq_sum]
      simp only [map_sum, LinearMap.sum_apply, koszulFlattening_pureTensor, map_smul, Φ,
        TensorProduct.dualDistrib_apply, ψC, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        Prod.mk.injEq]
      -- Collapse the `k`-sum to `k = k₀` and the inner `i'`-sum to `i' = i`.
      have hsum_inner : ∀ (i : Fin m) (j : Fin n),
          (∑ k : Fin l, β (Pi.single (j, k) 1) *
            (ψA (wedgeRight (n - 1) ω (Pi.single ⟨i.val + j.val, by omega⟩ 1)) *
              ∑ i' : Fin m, P.coeff i'.val *
                if i' = i ∧ k₀ = k then (1 : ℂ) else 0)) =
            β (Pi.single (j, k₀) 1) * P.coeff i.val *
              ψA (wedgeRight (n - 1) ω (Pi.single ⟨i.val + j.val, by omega⟩ 1)) := by
        intro i j
        rw [Finset.sum_eq_single k₀ _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · have hi : (∑ i' : Fin m, P.coeff i'.val * if i' = i ∧ k₀ = k₀ then (1 : ℂ) else 0) =
              P.coeff i.val := by
            rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
            · simp
            · intro i' _ hi'; simp [hi']
          rw [hi]; ring
        · intro k _ hk
          have : (∑ i' : Fin m, P.coeff i'.val * if i' = i ∧ k₀ = k then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i' _ ↦ by simp [Ne.symm hk]
          rw [this, mul_zero, mul_zero]
      simp only [smul_eq_mul]
      simp_rw [hsum_inner]
      -- Apply Laplace expansion `pairingDual_ιMulti_wedgeRight` to `ψA (wedgeRight ...)`.
      have hlap : ∀ (i : Fin m) (j : Fin n),
          ψA (wedgeRight (n - 1) ω (Pi.single ⟨i.val + j.val, by omega⟩ 1)) =
            ∑ a : Fin ((n - 1) + 1),
              (-1 : ℂ) ^ (a.val + (n - 1)) * (x a) ^ i.val * (x a) ^ j.val *
                exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
                  (exteriorPower.ιMulti ℂ (n - 1) (fun t ↦ polyEvalDual d (x (a.succAbove t))))
                  ω := by
        intro i j
        rw [pairingDual_ιMulti_wedgeRight]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [polyEvalDual_single, pow_add]
        dsimp only [Function.comp_def]
        ring
      simp_rw [hlap, Finset.mul_sum]
      -- Swap `a` to the outermost sum and factor `∑ i, P.coeff i * (x a)^i = P.eval (x a)`.
      rw [Finset.sum_comm]
      trans (∑ j : Fin n, ∑ a : Fin ((n - 1) + 1), ∑ i : Fin m,
        β (Pi.single (j, k₀) 1) * P.coeff i.val *
          ((-1 : ℂ) ^ (a.val + (n - 1)) * x a ^ i.val * x a ^ j.val *
            exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
              (exteriorPower.ιMulti ℂ (n - 1) (fun t ↦ polyEvalDual d (x (a.succAbove t)))) ω))
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hPeval : P.eval (x a) = ∑ i : Fin m, P.coeff i.val * (x a) ^ i.val := by
          rw [Polynomial.eval_eq_sum_range' hPdeg, ← Fin.sum_univ_eq_sum_range]
        rw [hPeval, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    have hu_rhs : rhsMap u = 0 := by rw [← heq]; exact hΦ0
    simpa [rhsMap, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hu_rhs
  -- Now choose `y : Fin (n - 1) → ℂ` from `{0, ..., d - 1}` and `z ∈ {d, ..., d + n - 1}` disjoint
  -- from `y`, using `P(X) = ∏ t, (X - y t)` of degree `n - 1 < m`.
  have hpair_zero : ∀ (k₀ : Fin l) (z : ℂ) (y : Fin (n - 1) → ℂ),
      (∀ t, z ≠ y t) →
      TensorProduct.dualDistrib ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ)) (⋀[ℂ]^(n - 1) (Fin d → ℂ))
        ((LinearMap.applyₗ (R := ℂ) (∑ j : Fin n, z ^ j.val • Pi.single (j, k₀) (1 : ℂ)))
          ⊗ₜ[ℂ]
          exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
            (exteriorPower.ιMulti ℂ (n - 1) (fun t ↦ polyEvalDual d (y t))))
        u = 0 := by
    intro k₀ z y hzy
    let P : Polynomial ℂ := ∏ t : Fin (n - 1), (Polynomial.X - Polynomial.C (y t))
    have hPdeg : P.natDegree < m := by
      have hle : P.natDegree ≤ ∑ _t : Fin (n - 1), (Polynomial.X - Polynomial.C (y _t)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hle
      omega
    let x : Fin ((n - 1) + 1) → ℂ := Fin.cons z y
    have h0 := hvanish P hPdeg k₀ x
    rw [Fin.sum_univ_succ] at h0
    have htail : ∀ a : Fin (n - 1), P.eval (x a.succ) = 0 := fun a ↦ by
      simp only [P, x, Fin.cons_succ, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    have htail_sum : (∑ a : Fin (n - 1),
        (-1 : ℂ) ^ (a.succ.val + (n - 1)) * P.eval (x a.succ) *
          TensorProduct.dualDistrib ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ)) (⋀[ℂ]^(n - 1) (Fin d → ℂ))
            ((LinearMap.applyₗ (R := ℂ)
                (∑ j : Fin n, (x a.succ) ^ j.val • Pi.single (j, k₀) (1 : ℂ)))
              ⊗ₜ[ℂ]
              exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
                (exteriorPower.ιMulti ℂ (n - 1)
                  (fun t ↦ polyEvalDual d (x (a.succ.succAbove t)))))
            u) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ by rw [htail a, mul_zero, zero_mul]
    rw [htail_sum, add_zero] at h0
    have hPz_ne : P.eval z ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (hzy t)
    have hcoeff_ne : (-1 : ℂ) ^ ((0 : Fin ((n - 1) + 1)).val + (n - 1)) * P.eval (x 0) ≠ 0 := by
      simp only [x, Fin.cons_zero]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hPz_ne
    have hterm := (mul_eq_zero.mp h0).resolve_left hcoeff_ne
    simpa [x, Fin.cons_zero, Fin.succAbove_zero] using hterm
  -- Upgrade to ALL functionals in `(B*)* ⊗ (⋀^(n - 1) A')*` via spanning sets.
  -- First, for any `s : Set.powersetCard (Fin d) (n - 1)`, the points `y_s(t) = (e_s t : ℂ)` lie
  -- in `{0, ..., d - 1}`, while `z_q = (d + q : ℂ)` (`q : Fin n`) are `n` distinct points outside
  -- `{0, ..., d - 1}`.
  let ptsA : Fin d → ℂ := fun r ↦ (r.val : ℂ)
  have hptsA_inj : Function.Injective ptsA := fun r₁ r₂ h ↦ Fin.ext (Nat.cast_injective h)
  let ptsB : Fin n → ℂ := fun q ↦ ((d + q.val : ℕ) : ℂ)
  have hptsB_inj : Function.Injective ptsB := fun q₁ q₂ h ↦ by
    have h' : d + q₁.val = d + q₂.val := Nat.cast_injective h
    exact Fin.ext (by omega)
  have hdisj : ∀ (q : Fin n) (r : Fin d), ptsB q ≠ ptsA r := by
    intro q r h
    have h' : d + q.val = r.val := Nat.cast_injective h
    omega
  -- Show `(dualDistrib (α ⊗ₜ γ)) u = 0` for all `α : (B*)*` and all `γ : (⋀^(n - 1) A')*`.
  -- Step 1: for each fixed `y : Fin (n - 1) → Fin d`, the set of `α ∈ (B*)*` such that
  -- `dualDistrib (α ⊗ₜ pairingDual (ιMulti (polyEvalDual d ∘ ptsA ∘ y))) u = 0` is a submodule
  -- containing all `applyₗ (∑ j, (ptsB q)^j • Pi.single (j, k₀) 1)`, which span `(B*)*`.
  have hspanB : Submodule.span ℂ
      (Set.range (fun p : Fin n × Fin l ↦
        LinearMap.applyₗ (R := ℂ) (M := Fin n × Fin l → ℂ) (M₂ := ℂ)
          (∑ j : Fin n, (ptsB p.1) ^ j.val • Pi.single (j, p.2) (1 : ℂ)))) = ⊤ := by
    rw [eq_top_iff]
    intro α _
    -- Every `α : Dual ℂ (Dual ℂ (Fin n × Fin l → ℂ))` equals `applyₗ v` for some `v`!
    obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ (Fin n × Fin l → ℂ)).surjective α
    -- Express `v = ∑ k₀, ∑ j, v (j, k₀) • Pi.single (j, k₀) 1`, and for each `k₀`,
    -- express `j ↦ v (j, k₀)` in terms of the Vandermonde basis `j ↦ (ptsB q)^j`.
    have hbasis_v : ∀ k₀ : Fin l, ∃ c : Fin n → ℂ,
        (fun j : Fin n ↦ v (j, k₀)) = fun j ↦ ∑ q : Fin n, c q * (ptsB q) ^ j.val := by
      intro k₀
      -- Use surjectivity of the linear map `c ↦ (j ↦ ∑ q, c q * (ptsB q)^j)` whose transpose is
      -- `w ↦ (q ↦ polyEvalDual n (ptsB q) w)`, already proved injective!
      let M : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
        { toFun := fun c j ↦ ∑ q : Fin n, c q * (ptsB q) ^ j.val
          map_add' := fun c₁ c₂ ↦ by funext j; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun z c ↦ by
            funext j
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring }
      have hMinj : Function.Injective M := by
        intro c₁ c₂ hM
        have hli := polyEvalDual_linearIndependent hptsB_inj
        have hlin : ∑ q : Fin n, (c₁ q - c₂ q) • polyEvalDual n (ptsB q) = 0 := by
          apply LinearMap.ext
          intro w
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
            polyEvalDual, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj : ∑ q : Fin n, c₁ q * (ptsB q) ^ j.val =
              ∑ q : Fin n, c₂ q * (ptsB q) ^ j.val := congrFun hM j
          calc ∑ q : Fin n, (c₁ q - c₂ q) * (w j * (ptsB q) ^ j.val)
              = w j * ((∑ q : Fin n, c₁ q * (ptsB q) ^ j.val) -
                  (∑ q : Fin n, c₂ q * (ptsB q) ^ j.val)) := by
                rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun q _ ↦ by ring
            _ = 0 := by rw [hj, sub_self, mul_zero]
        have h0 := Fintype.linearIndependent_iff.mp hli (fun q ↦ c₁ q - c₂ q) hlin
        ext q; exact sub_eq_zero.mp (h0 q)
      have hMsurj : Function.Surjective M :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hMinj
      obtain ⟨c, hc⟩ := hMsurj (fun j ↦ v (j, k₀))
      exact ⟨c, hc.symm⟩
    choose c hc using hbasis_v
    have hv_eq : v = ∑ p : Fin n × Fin l,
        c p.2 p.1 • (∑ j : Fin n, (ptsB p.1) ^ j.val • Pi.single (j, p.2) (1 : ℂ)) := by
      funext ⟨j, k₀⟩
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq,
        mul_ite, mul_one, mul_zero]
      have hinner : ∀ q : Fin n, ∀ k : Fin l,
          (∑ j' : Fin n, if j = j' ∧ k₀ = k then (ptsB q) ^ j'.val else 0) =
            if k₀ = k then (ptsB q) ^ j.val else 0 := by
        intro q k
        rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · simp
        · intro j' _ hj'; simp [Ne.symm hj']
      simp_rw [hinner]
      have houter : ∀ q : Fin n,
          (∑ k : Fin l, c k q * if k₀ = k then (ptsB q) ^ j.val else 0) =
            c k₀ q * (ptsB q) ^ j.val := by
        intro q
        rw [Finset.sum_eq_single k₀ _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
      simp_rw [houter]
      exact congrFun (hc k₀) j
    have heval_eq : Module.evalEquiv ℂ (Fin n × Fin l → ℂ) v =
        ∑ p : Fin n × Fin l, c p.2 p.1 •
          LinearMap.applyₗ (R := ℂ)
            (∑ j : Fin n, (ptsB p.1) ^ j.val • Pi.single (j, p.2) (1 : ℂ)) := by
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [map_smul]; rfl
    rw [heval_eq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  -- Step 2: `pairingDual (ιMulti (polyEvalDual d ∘ ptsA ∘ y))` spans `(⋀^(n - 1) A')*`.
  have hspanA : Submodule.span ℂ
      (Set.range (fun y : Fin (n - 1) → Fin d ↦
        exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
          (exteriorPower.ιMulti ℂ (n - 1) (fun t ↦ polyEvalDual d (ptsA (y t)))))) = ⊤ := by
    have hsurj_pair : Function.Surjective (exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)) :=
      (exteriorPower.bijective_pairingDual ℂ (Fin d → ℂ) (n - 1)).2
    rw [← LinearMap.range_eq_top.mpr hsurj_pair, ← Submodule.map_top,
      ← exteriorPower.ιMulti_span_of_span ℂ (n - 1) (Module.Dual ℂ (Fin d → ℂ))
        (span_polyEvalDual_eq_top hptsA_inj),
      Submodule.map_span]
    congr 1
    ext φ
    simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨fun t ↦ polyEvalDual d (ptsA (y t)), by
        rintro _ ⟨t, rfl⟩; exact ⟨y t, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      have hchoose : ∀ t : Fin (n - 1), ∃ r : Fin d, polyEvalDual d (ptsA r) = f t :=
        fun t ↦ hf ⟨t, rfl⟩
      choose y hy using hchoose
      exact ⟨y, by congr 2; funext t; exact hy t⟩
  -- Combine Step 1 and Step 2: every dual functional on `B* ⊗ ⋀^(n - 1) A'` vanishes on `u`.
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro Ψ
  obtain ⟨W, rfl⟩ := (TensorProduct.dualDistribEquiv (R := ℂ)
    (M := Module.Dual ℂ (Fin n × Fin l → ℂ)) (N := ⋀[ℂ]^(n - 1) (Fin d → ℂ))).surjective Ψ
  have hdualEq :
      TensorProduct.dualDistribEquiv ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ))
        (⋀[ℂ]^(n - 1) (Fin d → ℂ)) W =
      TensorProduct.dualDistrib ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ))
        (⋀[ℂ]^(n - 1) (Fin d → ℂ)) W :=
    LinearMap.congr_fun TensorProduct.toLinearMap_dualDistribEquiv W
  rw [hdualEq]
  refine TensorProduct.inductionOn W ?_ ?_
  · intro α γ
    -- Fix `γ` in the span of `hspanA`, and `α` in the span of `hspanB`.
    let S_A : Submodule ℂ (Module.Dual ℂ (⋀[ℂ]^(n - 1) (Fin d → ℂ))) :=
      { carrier := {γ' | ∀ α' : Module.Dual ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ)),
          TensorProduct.dualDistrib ℂ _ _ (α' ⊗ₜ[ℂ] γ') u = 0}
        add_mem' := fun {γ₁ γ₂} h₁ h₂ α' ↦ by
          rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁ α', h₂ α', add_zero]
        zero_mem' := fun α' ↦ by simp
        smul_mem' := fun c γ' hγ α' ↦ by
          rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, hγ α', smul_zero] }
    have hSA_top : S_A = ⊤ := by
      rw [eq_top_iff, ← hspanA, Submodule.span_le]
      rintro _ ⟨y, rfl⟩ α'
      let S_B : Submodule ℂ (Module.Dual ℂ (Module.Dual ℂ (Fin n × Fin l → ℂ))) :=
        { carrier := {α'' | TensorProduct.dualDistrib ℂ _ _
            (α'' ⊗ₜ[ℂ] exteriorPower.pairingDual ℂ (Fin d → ℂ) (n - 1)
              (exteriorPower.ιMulti ℂ (n - 1) (fun t ↦ polyEvalDual d (ptsA (y t))))) u = 0}
          add_mem' := fun {α₁ α₂} h₁ h₂ ↦ by
            dsimp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
            rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c α'' hα ↦ by
            dsimp only [Set.mem_ofPred_eq] at hα ⊢
            rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, hα, smul_zero] }
      have hSB_top : S_B = ⊤ := by
        rw [eq_top_iff, ← hspanB, Submodule.span_le]
        rintro _ ⟨⟨q, k₀⟩, rfl⟩
        exact hpair_zero k₀ (ptsB q) (fun t ↦ ptsA (y t)) (fun t ↦ hdisj q (y t))
      have hmem : α' ∈ S_B := by rw [hSB_top]; trivial
      exact hmem
    have hmem : γ ∈ S_A := by rw [hSA_top]; trivial
    exact hmem α
  · intro W₁ W₂ h₁ h₂
    rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- Binomial ratio identity used at the end of Section 3:
$m \cdot \binom{m + n - 1}{n - 1} = (m + n - 1) \cdot \binom{m + n - 2}{n - 1}$
for $1 \le n \le m$. -/
theorem mul_choose_eq_mul_choose {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    m * (m + n - 1).choose (n - 1) = (m + n - 1) * (m + n - 2).choose (n - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ m + n - 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ m + n - 2 by omega)
  rw [show m + n - 1 - (n - 1) = m by omega] at h1
  rw [show m + n - 2 - (n - 1) = m - 1 by omega] at h2
  have hfm : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
  have hfmn : (m + n - 1) * (m + n - 2).factorial = (m + n - 1).factorial :=
    Nat.mul_factorial_pred (by omega)
  have hpos : 0 < (n - 1).factorial * (m - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc m * (m + n - 1).choose (n - 1) * ((n - 1).factorial * (m - 1).factorial)
      = (m + n - 1).choose (n - 1) * (n - 1).factorial * (m * (m - 1).factorial) := by ring
    _ = (m + n - 1).choose (n - 1) * (n - 1).factorial * m.factorial := by rw [hfm]
    _ = (m + n - 1).factorial := h1
    _ = (m + n - 1) * (m + n - 2).factorial := hfmn.symm
    _ = (m + n - 1) * ((m + n - 2).choose (n - 1) * (n - 1).factorial * (m - 1).factorial) := by
        rw [h2]
    _ = (m + n - 1) * (m + n - 2).choose (n - 1) * ((n - 1).factorial * (m - 1).factorial) := by
        ring

/-- **Theorem 1.1 (multiplicative form)** (Landsberg–Ottaviani, `toc-v011a011`, §1 & §3):
for all $n \le m$ and all $l \in \mathbb{N}$,
$$
  n l (n + m - 1) \le m \cdot \underline{\mathbf{R}}(M_{\langle m, n, l \rangle}).
$$ -/
theorem theorem_1_1_mul {m n l : ℕ} (hnm : n ≤ m) :
    n * l * (n + m - 1) ≤ m * borderRank (matrixMulTensor m n l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hbr_le : borderRank (restrictedMM m n l) ≤ borderRank (matrixMulTensor m n l) :=
    borderRank_mapA_le (polyMulProj m n) (matrixMulTensor m n l)
  have h21 := theorem_2_1_mul (n - 1) (restrictedMM m n l)
  have hinj := koszulFlattening_restrictedMM_injective (l := l) hn hnm
  have hrank : Module.finrank ℂ
      (LinearMap.range (koszulFlattening (n - 1) (restrictedMM m n l))) =
      n * l * (m + n - 1).choose (n - 1) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct,
      Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, exteriorPower.finrank_eq,
      Module.finrank_fin_fun]
  have hfinA' : Module.finrank ℂ (Fin (m + n - 1) → ℂ) = m + n - 1 := Module.finrank_fin_fun ℂ
  rw [hrank, hfinA', show m + n - 1 - 1 = m + n - 2 by omega] at h21
  have hbinom := mul_choose_eq_mul_choose hn hnm
  have hpos : 0 < (m + n - 2).choose (n - 1) := Nat.choose_pos (by omega)
  have hmul : (n * l * (m + n - 1)) * (m + n - 2).choose (n - 1) ≤
      (m * borderRank (matrixMulTensor m n l)) * (m + n - 2).choose (n - 1) := by
    calc (n * l * (m + n - 1)) * (m + n - 2).choose (n - 1)
        = n * l * ((m + n - 1) * (m + n - 2).choose (n - 1)) := by ring
      _ = n * l * (m * (m + n - 1).choose (n - 1)) := by rw [← hbinom]
      _ = m * (n * l * (m + n - 1).choose (n - 1)) := by ring
      _ ≤ m * (borderRank (restrictedMM m n l) * (m + n - 2).choose (n - 1)) :=
          Nat.mul_le_mul_left m h21
      _ ≤ m * (borderRank (matrixMulTensor m n l) * (m + n - 2).choose (n - 1)) :=
          Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hbr_le)
      _ = (m * borderRank (matrixMulTensor m n l)) * (m + n - 2).choose (n - 1) := by ring
  have hres := Nat.le_of_mul_le_mul_right hmul hpos
  rwa [Nat.add_comm n m]

/-- **Theorem 1.1** (Landsberg–Ottaviani, `toc-v011a011`, §1, eq. (1.1) and §3):
for $n \le m$, $1 \le m$, and $1 \le l$,
$$
  \underline{\mathbf{R}}(M_{\langle m, n, l \rangle}) \ge \frac{nl(n + m - 1)}{m}.
$$ -/
theorem theorem_1_1 {m n l : ℕ} (hm : 1 ≤ m) (hnm : n ≤ m) (_hl : 1 ≤ l) :
    ((n * l * (n + m - 1) : ℕ) : ℝ) / (m : ℝ) ≤ (borderRank (matrixMulTensor m n l) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [div_le_iff₀ hm_pos, mul_comm (borderRank (matrixMulTensor m n l) : ℝ) (m : ℝ)]
  exact_mod_cast theorem_1_1_mul (l := l) hnm

/-- Direct algebraic-degeneration version of Theorem 1.1 on `Cslib.Tensor.mm m n l`:
any degeneration of order `h` of `unit r` to `Cslib.Tensor.mm m n l` over `ℂ` satisfies
$nl(n + m - 1) \le m r$. -/
theorem theorem_1_1_cslib_isDegen {m n l h r : ℕ} (hnm : n ≤ m)
    (hdeg : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm m n l : Cslib.Tensor ℂ _ _ _)
      (Cslib.Tensor.unit r)) :
    n * l * (n + m - 1) ≤ m * r := by
  have hbr : borderRank (matrixMulTensor m n l) ≤ r := by
    rw [matrixMulTensor_eq_ofCslibTensor_mm]
    exact borderRank_le_iff.mpr (hasBorderRankLe_of_cslib_isDegen hdeg)
  exact (theorem_1_1_mul hnm).trans (Nat.mul_le_mul_left m hbr)

/-- **Corollary 1.2 (eq. 1.2)** (Landsberg–Ottaviani, `toc-v011a011`, §1):
$\underline{\mathbf{R}}(M_{\langle n, n, l \rangle}) \ge 2nl - l$. -/
theorem corollary_1_2_rect (n l : ℕ) :
    2 * n * l - l ≤ borderRank (matrixMulTensor n n l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := theorem_1_1_mul (m := n) (n := n) (l := l) le_rfl
  have hmul : n * (2 * n * l - l) ≤ n * borderRank (matrixMulTensor n n l) := by
    have h2 : n * (2 * n * l - l) = n * l * (n + n - 1) := by
      have : l ≤ 2 * n * l := Nat.le_mul_of_pos_left l (by omega)
      zify [this, show 1 ≤ n + n by omega]
      ring
    rwa [h2]
  exact Nat.le_of_mul_le_mul_left hmul hn

/-- **Corollary 1.2 (eq. 1.3)** (Landsberg–Ottaviani, `toc-v011a011`, §1):
$\underline{\mathbf{R}}(M_{\langle n, n, n \rangle}) \ge 2n^2 - n$. -/
theorem corollary_1_2_square (n : ℕ) :
    2 * n ^ 2 - n ≤ borderRank (matrixMulTensor n n n) := by
  simpa [pow_two, mul_assoc] using corollary_1_2_rect n n

/-- **3 × 3 matrix multiplication lower bound** (Landsberg–Ottaviani, `toc-v011a011`, §1):
$15 \le \underline{\mathbf{R}}(M_{\langle 3, 3, 3 \rangle})$. -/
theorem borderRank_mm_3_3_3 : 15 ≤ borderRank (matrixMulTensor 3 3 3) := by
  simpa using corollary_1_2_square 3

/-- Improvement over Lickteig's 1985 bound (Abstract): for all $n \ge 3$,
$2n^2 - n > \frac{3}{2} n^2 + \frac{1}{2} n - 1$. -/
theorem beats_lickteig_bound {n : ℕ} (hn : 3 ≤ n) :
    (3 : ℝ) * (n : ℝ) ^ 2 / 2 + (n : ℝ) / 2 - 1 < 2 * (n : ℝ) ^ 2 - (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Equation (1.4): the Koszul flattening of $M_{\langle m, n, l \rangle}$ maps a space of
dimension $nl \binom{mn}{p}$ to a space of dimension $ml \binom{mn}{p + 1}$, and satisfies
$\underline{\mathbf{R}}(M_{\langle m, n, l \rangle}) \ge
\binom{mn - 1}{p}^{-1} \mathrm{rank}((M_{\langle m, n, l \rangle})_A^{\wedge p})$. -/
theorem equation_1_4 {m n l p : ℕ} (hp : p < m * n) :
    Module.finrank ℂ
        (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) =
      n * l * (m * n).choose p ∧
    Module.finrank ℂ
        (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)) =
      m * l * (m * n).choose (p + 1) ∧
    ((m * n - 1).choose p : ℝ)⁻¹ *
        (Module.finrank ℂ (LinearMap.range (koszulFlattening p (matrixMulTensor m n l))) : ℝ) ≤
      (borderRank (matrixMulTensor m n l) : ℝ) := by
  have hfinA : Module.finrank ℂ (Fin m × Fin n → ℂ) = m * n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      exteriorPower.finrank_eq, hfinA]
  · rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, hfinA,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  · have h := theorem_2_1 (p := p) (by rwa [hfinA]) (matrixMulTensor m n l)
    rwa [hfinA, div_eq_inv_mul] at h

end RestrictedMatrixMultiplication

section PsiFactorization

/-- The reduced Koszul map
$\psi_p : \Lambda^p(M \otimes U) \otimes U \to M^* \otimes \Lambda^{p+1}(M \otimes U)$
(Section 3, eq. 3.2), defined on coordinate spaces $M = \mathrm{Fin}\, m \to \mathbb{C}$,
$U = \mathrm{Fin}\, n \to \mathbb{C}$, with $M \otimes U$ identified with
$\mathrm{Fin}\, m \times \mathrm{Fin}\, n \to \mathbb{C}$. -/
noncomputable def psiMap (m n p : ℕ) :
    (⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) →ₗ[ℂ]
      ((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) :=
  TensorProduct.lift
    { toFun := fun ω ↦
        { toFun := fun u ↦
            ∑ i : Fin m, Pi.single i (1 : ℂ) ⊗ₜ[ℂ]
              wedgeRight p ω (fun q : Fin m × Fin n ↦ if q.1 = i then u q.2 else 0)
          map_add' := fun u₁ u₂ ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hfn : (fun q : Fin m × Fin n ↦ if q.1 = i then (u₁ + u₂) q.2 else 0) =
                (fun q ↦ if q.1 = i then u₁ q.2 else 0) +
                (fun q ↦ if q.1 = i then u₂ q.2 else 0) := by
              funext q; simp only [Pi.add_apply]; split_ifs <;> simp
            rw [hfn, map_add, TensorProduct.tmul_add]
          map_smul' := fun c u ↦ by
            simp only [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hfn : (fun q : Fin m × Fin n ↦ if q.1 = i then (c • u) q.2 else 0) =
                c • (fun q ↦ if q.1 = i then u q.2 else 0) := by
              funext q; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
            rw [hfn, map_smul, TensorProduct.tmul_smul] }
      map_add' := fun ω₁ ω₂ ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun c ω ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, TensorProduct.tmul_smul, Finset.smul_sum] }

@[simp]
theorem psiMap_tmul (m n p : ℕ) (ω : ⋀[ℂ]^p (Fin m × Fin n → ℂ)) (u : Fin n → ℂ) :
    psiMap m n p (ω ⊗ₜ[ℂ] u) =
      ∑ i : Fin m, Pi.single i (1 : ℂ) ⊗ₜ[ℂ]
        wedgeRight p ω (fun q : Fin m × Fin n ↦ if q.1 = i then u q.2 else 0) := by
  simp [psiMap]

/-- The restricted reduced map
$\psi'_p : (U \otimes \Lambda^p A') \to (M^* \otimes \Lambda^{p+1} A')$ (Section 3, eq. 3.6). -/
noncomputable def psiProjMap (m n p : ℕ) :
    ((Fin n → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin (m + n - 1) → ℂ)) →ₗ[ℂ]
      ((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin (m + n - 1) → ℂ)) :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun ω ↦
            ∑ i : Fin m, Pi.single i (1 : ℂ) ⊗ₜ[ℂ]
              wedgeRight p ω (polyMulProj m n fun q : Fin m × Fin n ↦ if q.1 = i then u q.2 else 0)
          map_add' := fun ω₁ ω₂ ↦ by
            simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add,
              Finset.sum_add_distrib]
          map_smul' := fun c ω ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, TensorProduct.tmul_smul,
              Finset.smul_sum] }
      map_add' := fun u₁ u₂ ↦ by
        apply LinearMap.ext; intro ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfn : (fun q : Fin m × Fin n ↦ if q.1 = i then (u₁ + u₂) q.2 else 0) =
            (fun q ↦ if q.1 = i then u₁ q.2 else 0) +
            (fun q ↦ if q.1 = i then u₂ q.2 else 0) := by
          funext q; simp only [Pi.add_apply]; split_ifs <;> simp
        rw [hfn, map_add, map_add, TensorProduct.tmul_add]
      map_smul' := fun c u ↦ by
        apply LinearMap.ext; intro ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfn : (fun q : Fin m × Fin n ↦ if q.1 = i then (c • u) q.2 else 0) =
            c • (fun q ↦ if q.1 = i then u q.2 else 0) := by
          funext q; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
        rw [hfn, map_smul, map_smul, TensorProduct.tmul_smul] }

/-- **Equation (3.1)**: `(matrixMulTensor m n l)_A^{∧ p}` factors as `psiMap m n p ⊗ Id_L`
under the canonical coordinate identifications
`B* ⊗ ⋀^p A ≃ (⋀^p A ⊗ U) ⊗ L` and `⋀^(p+1) A ⊗ C ≃ (M* ⊗ ⋀^(p+1) A) ⊗ L`. -/
theorem koszulFlattening_matrixMulTensor_factorization (m n l p : ℕ) :
    let domEquiv : (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) ≃ₗ[ℂ]
        ((⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
      (TensorProduct.congr
        ((Module.Basis.dualBasis (Pi.basisFun ℂ (Fin n × Fin l))).equivFun.trans
          ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm)
        (LinearEquiv.refl ℂ _)).trans
        ((TensorProduct.comm ℂ _ _).trans
          (TensorProduct.assoc ℂ _ _ _).symm)
    let codEquiv : (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)) ≃ₗ[ℂ]
        (((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
      (TensorProduct.congr (LinearEquiv.refl ℂ _)
        ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm).trans
        ((TensorProduct.assoc ℂ _ _ _).symm.trans
          (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)))
    codEquiv.toLinearMap.comp (koszulFlattening p (matrixMulTensor m n l)) =
      ((psiMap m n p).rTensor (Fin l → ℂ)).comp domEquiv.toLinearMap := by
  classical
  dsimp only
  -- Check equality on basis elements `dualBasis (j, k) ⊗ₜ ω`.
  apply TensorProduct.ext'
  intro β ω
  let bB := Pi.basisFun ℂ (Fin n × Fin l)
  have hβ : β = ∑ q : Fin n × Fin l, β (Pi.single q 1) • bB.dualBasis q := by
    conv_lhs => rw [← bB.dualBasis.sum_repr β]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [bB, Module.Basis.dualBasis_repr]
  rw [hβ, TensorProduct.sum_tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum]
  refine Finset.sum_congr rfl fun ⟨j, k⟩ _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul]
  congr 1
  -- Evaluate LHS on `bB.dualBasis (j, k) ⊗ₜ ω`.
  have hlhs_collapse :
      koszulFlattening p (matrixMulTensor m n l) (bB.dualBasis (j, k) ⊗ₜ[ℂ] ω) =
      ∑ i : Fin m, wedgeRight p ω (Pi.single (i, j) 1) ⊗ₜ[ℂ] Pi.single (i, k) 1 := by
    rw [matrixMulTensor_eq_sum]
    simp only [map_sum, LinearMap.sum_apply, koszulFlattening_pureTensor]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · simp [bB]
      · intro k' _ hk'; simp [bB, Prod.mk.injEq, Ne.symm hk']
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun k' _ ↦ by
        simp [bB, Prod.mk.injEq, Ne.symm hj']
  rw [hlhs_collapse]
  change ((TensorProduct.congr (LinearEquiv.refl ℂ _)
      ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm).trans
      ((TensorProduct.assoc ℂ _ _ _).symm.trans
        (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)))).toLinearMap
      (∑ i : Fin m, wedgeRight p ω (Pi.single (i, j) 1) ⊗ₜ[ℂ] Pi.single (i, k) 1) = _
  rw [map_sum]
  simp only [LinearEquiv.coe_toLinearMap]
  -- Evaluate RHS on `bB.dualBasis (j, k) ⊗ₜ ω`.
  have hdom_eval :
      ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm
        ((Pi.basisFun ℂ (Fin n × Fin l)).dualBasis.equivFun (bB.dualBasis (j, k))) =
      Pi.single j (1 : ℂ) ⊗ₜ[ℂ] Pi.single k (1 : ℂ) := by
    apply ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.injective
    simp only [LinearEquiv.apply_symm_apply]
    ext ⟨j', k'⟩
    simp only [bB, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.single_apply,
      Prod.mk.injEq]
    by_cases h1 : j = j' <;> by_cases h2 : k = k' <;> simp [h1, h2, eq_comm]
  have hcod_eval : ∀ (i : Fin m),
      ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm
        (Pi.single (i, k) (1 : ℂ)) = Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single k (1 : ℂ) := by
    intro i
    apply ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.injective
    simp only [LinearEquiv.apply_symm_apply]
    ext ⟨i', k'⟩
    simp only [Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      Pi.basisFun_repr, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : i = i' <;> by_cases h2 : k = k' <;> simp [h1, h2, eq_comm]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    hdom_eval, hcod_eval, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, psiMap_tmul, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn :
      (fun q : Fin m × Fin n ↦ if q.1 = i then (Pi.single j (1 : ℂ) : Fin n → ℂ) q.2 else 0) =
      (Pi.single (i, j) (1 : ℂ) : Fin m × Fin n → ℂ) := by
    funext ⟨i', j'⟩
    simp only [Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> simp [h1, h2]
  rw [hfn]

/-- **Injectivity of $\psi'_{n-1}$ (Section 3, eq. 3.6)**: for $1 \le n \le m$,
$\psi'_{n-1} : U \otimes \Lambda^{n-1} A' \to M^* \otimes \Lambda^n A'$ is injective. -/
theorem psiProjMap_injective {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Function.Injective (psiProjMap m n (n - 1)) := by
  classical
  -- Identify `psiProjMap m n (n - 1)` with `koszulFlattening (n - 1) (restrictedMM m n 1)` via
  -- the `l = 1` specialization!
  let eB : (Fin n → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (Fin n × Fin 1 → ℂ) :=
    (Pi.basisFun ℂ (Fin n)).equivFun.trans
      ((LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodUnique (Fin n) (Fin 1))).trans
        (Pi.basisFun ℂ (Fin n × Fin 1)).dualBasis.equivFun.symm)
  let eC : (Fin m × Fin 1 → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodUnique (Fin m) (Fin 1)).symm
  have hcomm :
      ((TensorProduct.comm ℂ _ _).toLinearMap.comp (eC.toLinearMap.lTensor _)).comp
        (koszulFlattening (n - 1) (restrictedMM m n 1)) =
      (psiProjMap m n (n - 1)).comp
        (eB.symm.toLinearMap.rTensor _) := by
    apply TensorProduct.ext'
    intro β ω
    let bB := Pi.basisFun ℂ (Fin n × Fin 1)
    have hβ : β = ∑ j : Fin n, β (Pi.single (j, 0) 1) • bB.dualBasis (j, 0) := by
      conv_lhs => rw [← bB.dualBasis.sum_repr β]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_one]
      simp [bB, Module.Basis.dualBasis_repr]
    rw [hβ, TensorProduct.sum_tmul]
    simp only [LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have heB : eB.symm (bB.dualBasis (j, 0)) = Pi.single j (1 : ℂ) := by
      apply eB.injective
      rw [LinearEquiv.apply_symm_apply]
      apply bB.dualBasis.equivFun.injective
      ext ⟨j', k'⟩
      fin_cases k'
      change bB.dualBasis.equivFun (bB.dualBasis (j, 0)) (j', 0) =
        bB.dualBasis.equivFun (bB.dualBasis.equivFun.symm
          (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodUnique (Fin n) (Fin 1))
            ((Pi.basisFun ℂ (Fin n)).equivFun (Pi.single j 1)))) (j', 0)
      rw [LinearEquiv.apply_symm_apply]
      simp [bB, LinearMap.funLeft_apply, Pi.single_apply, eq_comm]
    rw [LinearMap.rTensor_tmul, show eB.symm.toLinearMap (bB.dualBasis (j, 0)) =
      Pi.single j (1 : ℂ) from heB]
    have hlhs :
        koszulFlattening (n - 1) (restrictedMM m n 1) (bB.dualBasis (j, 0) ⊗ₜ[ℂ] ω) =
        ∑ i : Fin m,
          wedgeRight (n - 1) ω (Pi.single ⟨i.val + j.val, by omega⟩ 1) ⊗ₜ[ℂ]
            Pi.single (i, (0 : Fin 1)) 1 := by
      rw [restrictedMM_eq_sum]
      simp only [map_sum, LinearMap.sum_apply, koszulFlattening_pureTensor, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · simp [bB]
      · intro j' _ hj'; simp [bB, Prod.mk.injEq, Ne.symm hj']
    rw [hlhs, map_sum, map_sum]
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, psiProjMap, TensorProduct.lift.tmul, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heC : eC (Pi.single (i, (0 : Fin 1)) 1) = Pi.single i (1 : ℂ) := by
      ext i'; simp [eC, Pi.single_apply]
    have hfn :
        (fun q : Fin m × Fin n ↦ if q.1 = i then (Pi.single j (1 : ℂ) : Fin n → ℂ) q.2 else 0) =
        (Pi.single (i, j) (1 : ℂ) : Fin m × Fin n → ℂ) := by
      funext ⟨i', j'⟩
      simp only [Pi.single_apply, Prod.mk.injEq]
      by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> simp [h1, h2]
    rw [heC, hfn, polyMulProj_single]
  -- Deduce injectivity of `psiProjMap m n (n - 1)` from injectivity of `koszulFlattening`.
  intro x y hxy
  let eDom := TensorProduct.congr eB (LinearEquiv.refl ℂ (⋀[ℂ]^(n - 1) (Fin (m + n - 1) → ℂ)))
  have h1 : (eB.symm.toLinearMap.rTensor _) (eDom x) = x := by
    refine TensorProduct.inductionOn x (fun u ω ↦ ?_) (fun a b ha hb ↦ ?_)
    · simp [eDom]
    · simp [map_add, ha, hb]
  have h2 : (eB.symm.toLinearMap.rTensor _) (eDom y) = y := by
    refine TensorProduct.inductionOn y (fun u ω ↦ ?_) (fun a b ha hb ↦ ?_)
    · simp [eDom]
    · simp [map_add, ha, hb]
  have hEq :
      ((TensorProduct.comm ℂ _ _).toLinearMap.comp (eC.toLinearMap.lTensor _))
        (koszulFlattening (n - 1) (restrictedMM m n 1) (eDom x)) =
      ((TensorProduct.comm ℂ _ _).toLinearMap.comp (eC.toLinearMap.lTensor _))
        (koszulFlattening (n - 1) (restrictedMM m n 1) (eDom y)) := by
    have hx := LinearMap.congr_fun hcomm (eDom x)
    have hy := LinearMap.congr_fun hcomm (eDom y)
    simp only [LinearMap.comp_apply] at hx hy ⊢
    rw [hx, hy, h1, h2, hxy]
  have hker_eq : koszulFlattening (n - 1) (restrictedMM m n 1) (eDom x) =
      koszulFlattening (n - 1) (restrictedMM m n 1) (eDom y) := by
    have hstep := (TensorProduct.comm ℂ _ _).injective hEq
    have hcongr : ∀ w,
        (eC.toLinearMap.lTensor (⋀[ℂ]^((n - 1) + 1) (Fin (m + n - 1) → ℂ))) w =
          TensorProduct.congr (LinearEquiv.refl ℂ _) eC w := fun w ↦
      TensorProduct.inductionOn w (fun _ _ ↦ rfl)
        (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    exact (TensorProduct.congr (LinearEquiv.refl ℂ _) eC).injective (by
      simpa [hcongr] using hstep)
  exact eDom.injective (koszulFlattening_restrictedMM_injective hn hnm hker_eq)

end PsiFactorization

end Papers.toc_v011a011
