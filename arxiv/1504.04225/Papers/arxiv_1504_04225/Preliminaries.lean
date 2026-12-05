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

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_1504_04225.Defs

import PaperLib.Analysis.Matrix.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Preliminaries on Second Largest Distance Eigenvalues and Forbidden Subgraphs

Formalizes Section 2 (Cauchy interlacing, distance-matrix submatrix interlacing, the spectral
lower bound $\lambda_2(D(G)) \ge -1$ with equality iff $G \cong K_n$, the spectral gap
$(-1, 1 - \sqrt{3})$, and the six forbidden induced subgraphs under
$\lambda_2(D(G)) \le \frac{17 - \sqrt{329}}{2}$) together with the $K_{1,6}$ bound
$\lambda_2(D(K_{1,6})) > \sqrt{2} - 2$ for Ruifang Liu, Jie Xue, and Litao Guo,
*On the second largest distance eigenvalue of a graph* (`arXiv:1504.04225v1`).

## Main declarations

- **Cauchy and distance-matrix interlacing (`SimpleGraph`)**: `cauchy_interlace_hermitian`,
  `distEigenvalues_submatrix_interlace`, `distMatrix_submatrix_eq_of_diam_le_two`,
  `second_distEigenvalue_le_of_embedding_diam_le_two`.
- **Exact distance spectra of `⊤`, `pathGraph 2`, and `pathGraph 3` (`SimpleGraph`)**:
  `distCharpoly_top`, `distEigenvalues_top_zero`, `distEigenvalues_top_of_pos`,
  `second_distEigenvalue_top`, `distCharpoly_pathGraph_two`, `second_distEigenvalue_pathGraph_two`,
  `distCharpoly_pathGraph_three`, `second_distEigenvalue_pathGraph_three`.
- **Spectral lower bound and gap (`SimpleGraph`)**:
  `Connected.neg_one_le_second_distEigenvalue`,
  `Connected.second_distEigenvalue_eq_neg_one_iff_iso_top`,
  `Connected.not_neg_one_lt_second_distEigenvalue_lt_one_sub_sqrt_three`.
- **Rayleigh 2-vector lower bound, forbidden subgraphs, and $K_{1,6}$ bound (`SimpleGraph`)**:
  `second_eigenvalues₀_gt_of_twoVec_int`,
  `Connected.isForbiddenSubgraph_of_second_distEigenvalue_le`,
  `second_distEigenvalue_starGraph_fin_seven_gt`.

## Source correspondence

Corresponds to `arXiv:1504.04225v1`:
- Section 2 (Lemma 2.1): `cauchy_interlace_hermitian`.
- Section 2 (Lemma 2.2): `distEigenvalues_submatrix_interlace`,
  `distMatrix_submatrix_eq_of_diam_le_two`, `second_distEigenvalue_le_of_embedding_diam_le_two`.
- Section 2 (Theorem 2.3): `distCharpoly_top`, `distEigenvalues_top_zero`,
  `distEigenvalues_top_of_pos`, `second_distEigenvalue_top`, `distCharpoly_pathGraph_two`,
  `second_distEigenvalue_pathGraph_two`, `distCharpoly_pathGraph_three`,
  `second_distEigenvalue_pathGraph_three`, `Connected.neg_one_le_second_distEigenvalue`,
  `Connected.second_distEigenvalue_eq_neg_one_iff_iso_top`.
- Section 2 (Remark 2.4):
  `Connected.not_neg_one_lt_second_distEigenvalue_lt_one_sub_sqrt_three`.
- Section 2 (Lemma 2.5): `second_eigenvalues₀_gt_of_twoVec_int`,
  `Connected.isForbiddenSubgraph_of_second_distEigenvalue_le`.
- Section 3 (Theorem 3.6, $K_{1,6}$ bound): `second_distEigenvalue_starGraph_fin_seven_gt`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1504_04225

open SimpleGraph

/-! ### 1. Cauchy Interlacing and Distance-Submatrix Interlacing -/

section Interlacing

/-- **Cauchy interlace theorem**: for a Hermitian matrix `A : Matrix n n 𝕜` and a principal
submatrix `A.submatrix f f` along an embedding `f : m ↪ n`, the nonincreasing eigenvalues satisfy
`λ_{|n| - |m| + i}(A) ≤ λ_i(A[f]) ≤ λ_i(A)` for every `i : Fin |m|`. -/
theorem cauchy_interlace_hermitian {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : m ↪ n)
    (i : Fin (Fintype.card m)) :
    hA.eigenvalues₀
        ⟨Fintype.card n - Fintype.card m + i.1,
          by have hle := Fintype.card_le_of_embedding f; have hi := i.2; omega⟩ ≤
      (hA.submatrix f).eigenvalues₀ i ∧
    (hA.submatrix f).eigenvalues₀ i ≤
      hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) := by
  have hlow := hA.eigenvalues₀_le_eigenvalues₀_submatrix f i
  have hup := hA.eigenvalues₀_submatrix_le f i
  refine ⟨le_trans (le_of_eq (congrArg hA.eigenvalues₀ (Fin.ext ?_))) hlow, hup⟩
  simp only [Fin.val_cast, Fin.val_addNat]
  omega

private lemma isHermitian_eigenvalues₀_congr {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- **Distance-eigenvalue Cauchy interlacing**: if `H.distanceMatrix ℝ` equals the principal
submatrix `(G.distanceMatrix ℝ).submatrix f f` along an injection `f : W ↪ V`, then
`λ_{|V| - |W| + i}(D(G)) ≤ λ_i(D(H)) ≤ λ_i(D(G))` for every `i : Fin |W|`. -/
theorem distEigenvalues_submatrix_interlace {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (f : W ↪ V)
    (hsub : (G.distanceMatrix ℝ).submatrix f f = H.distanceMatrix ℝ)
    (i : Fin (Fintype.card W)) :
    distEigenvalues G
        ⟨Fintype.card V - Fintype.card W + i.1,
          by have hle := Fintype.card_le_of_embedding f; have hi := i.2; omega⟩ ≤
      distEigenvalues H i ∧
    distEigenvalues H i ≤
      distEigenvalues G (Fin.castLE (Fintype.card_le_of_embedding f) i) := by
  have hci := cauchy_interlace_hermitian (G.isHermitian_distanceMatrix ℝ) f i
  have heig : ((G.isHermitian_distanceMatrix ℝ).submatrix f).eigenvalues₀ = distEigenvalues H := by
    rw [distEigenvalues_def]
    exact isHermitian_eigenvalues₀_congr hsub _ _
  rw [heig] at hci
  simpa only [distEigenvalues_def] using hci

/-- For any induced subgraph embedding `f : H ↪g G` of a finite connected graph `H` with diameter
at most `2`, the principal submatrix `(G.distanceMatrix R).submatrix f f` equals
`H.distanceMatrix R`. -/
theorem distMatrix_submatrix_eq_of_diam_le_two {V W : Type*} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : H.Connected) (hdiam : H.diam ≤ 2) (f : H ↪g G)
    (R : Type*) [NatCast R] :
    (G.distanceMatrix R).submatrix f f = H.distanceMatrix R := by
  have : Nonempty W := hH.nonempty
  have hed : H.ediam ≠ ⊤ := H.connected_iff_ediam_ne_top.mp hH
  ext u v
  simp only [Matrix.submatrix_apply, distanceMatrix_apply]
  congr 1
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : H.Adj u v
    · have hadjG : G.Adj (f u) (f v) := f.map_rel_iff.mpr hadj
      rw [dist_eq_one_iff_adj.mpr hadj, dist_eq_one_iff_adj.mpr hadjG]
    · have hH_gt : 1 < H.dist u v := hH.one_lt_dist_of_ne_of_not_adj huv hadj
      have hH_le : H.dist u v ≤ 2 := (dist_le_diam hed).trans hdiam
      have hH_eq : H.dist u v = 2 := by omega
      obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist u v
      have hreach : G.Reachable (f u) (f v) := (p.map f.toHom).reachable
      have hG_gt : 1 < G.dist (f u) (f v) :=
        hreach.one_lt_dist_of_ne_of_not_adj (f.injective.ne huv) (mt f.map_rel_iff.mp hadj)
      have hG_le : G.dist (f u) (f v) ≤ 2 := by
        calc G.dist (f u) (f v) ≤ (p.map f.toHom).length := dist_le _
          _ = p.length := Walk.length_map _ _
          _ = 2 := hp.trans hH_eq
      omega

/-- For any induced subgraph embedding `f : H ↪g G` of a finite connected graph `H` with
`2 ≤ Fintype.card W` and `H.diam ≤ 2`, the second largest distance eigenvalue satisfies
`λ₂(D(H)) ≤ λ₂(D(G))`. -/
theorem second_distEigenvalue_le_of_embedding_diam_le_two {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.Connected) (hdiam : H.diam ≤ 2)
    (hW : 2 ≤ Fintype.card W) (f : H ↪g G) :
    distEigenvalues H ⟨1, hW⟩ ≤
      distEigenvalues G ⟨1, lt_of_lt_of_le hW (Fintype.card_le_of_embedding f.toEmbedding)⟩ := by
  have hsub := distMatrix_submatrix_eq_of_diam_le_two hH hdiam f ℝ
  have hinter := (distEigenvalues_submatrix_interlace f.toEmbedding hsub ⟨1, hW⟩).2
  simpa only [Fin.castLE_mk] using hinter

end Interlacing

/-! ### 2. Distance Spectra of `⊤`, `pathGraph 2`, and `pathGraph 3` -/

section CanonicalSpectra

private lemma distEigenvalues_eq_of_distCharpoly_prod {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (f : Fin (Fintype.card V) → ℝ) (hf : Antitone f)
    (hchar : distCharpoly G ℝ = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f i))) :
    distEigenvalues G = f := by
  have hroots : (distCharpoly G ℝ).roots = Multiset.map f Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort := (G.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀
  rw [← distCharpoly_def, hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf.sortedGE_ofFn)] at hsort
  rw [distEigenvalues_def]
  exact List.ofFn_inj.mp hsort.symm

/-- Over any commutative ring `R`, the distance characteristic polynomial of the complete graph `⊤`
on a nonempty finite vertex type `V` is `(X - (|V| - 1)) * (X + 1) ^ (|V| - 1)`. -/
theorem distCharpoly_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : Type*) [CommRing R] :
    distCharpoly (⊤ : SimpleGraph V) R =
      (Polynomial.X - ((Fintype.card V - 1 : ℕ) : R[X])) *
        (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
  let J : Matrix V V R := Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
  have hdist : (⊤ : SimpleGraph V).distanceMatrix R = J - 1 := by
    ext u v
    by_cases huv : u = v <;>
      simp [J, huv, distanceMatrix_apply, dist_top, Matrix.vecMulVec_apply]
  let φ : R[X] →+* R[X] := Polynomial.compRingHom (Polynomial.X + 1)
  have hcharm : ((J - 1).charmatrix) = J.charmatrix.map φ := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [φ, Matrix.charmatrix_apply_eq, J, Matrix.vecMulVec_apply]
    · simp [φ, Matrix.charmatrix_apply_ne, huv, J, Matrix.vecMulVec_apply]
  have hcp : distCharpoly (⊤ : SimpleGraph V) R = J.charpoly.comp (Polynomial.X + 1) := by
    rw [distCharpoly_def, hdist, Matrix.charpoly, hcharm, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← Matrix.charpoly]
    rfl
  have hJ : J.charpoly =
      Polynomial.X ^ Fintype.card V -
        ((fun _ : V ↦ (1 : R)) ⬝ᵥ fun _ ↦ 1) • Polynomial.X ^ (Fintype.card V - 1) :=
    Matrix.charpoly_vecMulVec _ _
  have hdot : ((fun _ : V ↦ (1 : R)) ⬝ᵥ fun _ ↦ 1) = (Fintype.card V : R) := by
    simp [dotProduct]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : (Polynomial.X + 1 : R[X]) ^ Fintype.card V =
      (Polynomial.X + 1) * (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard]
  have hcast : ((Fintype.card V - 1 : ℕ) : R[X]) = (Fintype.card V : R[X]) - 1 := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
  rw [hcp, hJ, hdot, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.smul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, hpow, Algebra.smul_def, Polynomial.algebraMap_eq,
    Polynomial.C_eq_natCast, hcast]
  ring

private lemma distEigenvalues_top_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    distEigenvalues (⊤ : SimpleGraph V) =
      fun i : Fin (Fintype.card V) ↦ if i.1 = 0 then (Fintype.card V : ℝ) - 1 else -1 := by
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ if i.1 = 0 then (Fintype.card V : ℝ) - 1 else -1
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hf : Antitone f := fun a b hab ↦ by
    dsimp only [f]
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · simp [ha, hb]
    · simp only [ha, ↓reduceIte, hb]
      have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      linarith
    · exfalso; exact ha (Nat.eq_zero_of_le_zero (hb ▸ Fin.le_def.mp hab))
    · simp [ha, hb]
  have hprod : distCharpoly (⊤ : SimpleGraph V) ℝ =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f i)) := by
    rw [distCharpoly_top ℝ]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hcard
    have hsub : Fintype.card V - 1 = m := by omega
    rw [hsub]
    let e : Fin (m + 1) ≃ Fin (Fintype.card V) := finCongr hm.symm
    rw [← Fintype.prod_equiv e _ _ fun _ ↦ rfl, Fin.prod_univ_succ]
    have h0 : f (e 0) = (Fintype.card V : ℝ) - 1 := by simp [f, e]
    have hsucc (j : Fin m) : f (e j.succ) = -1 := by simp [f, e]
    simp only [h0, hsucc, map_neg, map_one, sub_neg_eq_add, Finset.prod_const, Finset.card_fin]
    have hcast : ((m : ℕ) : ℝ[X]) = Polynomial.C ((Fintype.card V : ℝ) - 1) := by
      have hmR : (m : ℝ) = (Fintype.card V : ℝ) - 1 := by rw [hm]; push_cast; ring
      rw [← Polynomial.C_eq_natCast, hmR]
    rw [hcast]
  exact distEigenvalues_eq_of_distCharpoly_prod f hf hprod

/-- The largest distance eigenvalue of the complete graph `⊤` on a nonempty finite vertex type `V`
is `|V| - 1`. -/
theorem distEigenvalues_top_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    distEigenvalues (⊤ : SimpleGraph V) ⟨0, Fintype.card_pos⟩ = (Fintype.card V : ℝ) - 1 := by
  rw [distEigenvalues_top_eq]
  simp

/-- Every distance eigenvalue of `⊤` beyond index `0` equals `-1`. -/
theorem distEigenvalues_top_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {i : Fin (Fintype.card V)} (hi : 0 < i.1) :
    distEigenvalues (⊤ : SimpleGraph V) i = -1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_trans hi i.2)
  rw [distEigenvalues_top_eq]
  simp [hi.ne']

/-- The second largest distance eigenvalue of the complete graph `⊤` on `2 ≤ |V|` vertices is
`-1`. -/
theorem second_distEigenvalue_top {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) :
    distEigenvalues (⊤ : SimpleGraph V) ⟨1, hV⟩ = -1 :=
  distEigenvalues_top_of_pos Nat.one_pos

/-- Over any commutative ring `R`, `distCharpoly (pathGraph 2) R = X ^ 2 - 1`. -/
theorem distCharpoly_pathGraph_two (R : Type*) [CommRing R] :
    distCharpoly (pathGraph 2) R = Polynomial.X ^ 2 - 1 := by
  rw [pathGraph_two_eq_top, distCharpoly_top R, Fintype.card_fin]
  norm_num
  ring

/-- The second largest distance eigenvalue of `pathGraph 2` is `-1`. -/
theorem second_distEigenvalue_pathGraph_two :
    distEigenvalues (pathGraph 2) ⟨1, by simp⟩ = -1 := by
  rw [pathGraph_two_eq_top]
  exact second_distEigenvalue_top (by simp)

private lemma dist_pathGraph_three (u v : Fin 3) :
    (pathGraph 3).dist u v =
      if u = v then 0 else if (pathGraph 3).Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; simp
  · exact dist_eq_one_iff_adj.mpr hadj
  · have hed : (pathGraph 3).edist u v = 2 := by
      refine edist_eq_two_iff.mpr ⟨huv, hadj, ⟨1, (pathGraph 3).mem_commonNeighbors.mpr ?_⟩⟩
      fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
    exact congrArg ENat.toNat hed

/-- Over any commutative ring `R`, `distCharpoly (pathGraph 3) R = X ^ 3 - 6 * X - 4`. -/
theorem distCharpoly_pathGraph_three (R : Type*) [CommRing R] :
    distCharpoly (pathGraph 3) R = Polynomial.X ^ 3 - 6 * Polynomial.X - 4 := by
  rw [distCharpoly_def, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, distanceMatrix_apply, dist_pathGraph_three, pathGraph_adj]
  norm_num
  have hC2 : Polynomial.C (2 : R) = 2 := map_ofNat Polynomial.C 2
  rw [hC2]
  ring

/-- The second largest distance eigenvalue of `pathGraph 3` is `1 - √3`. -/
theorem second_distEigenvalue_pathGraph_three :
    distEigenvalues (pathGraph 3) ⟨1, by simp⟩ = 1 - Real.sqrt 3 := by
  let f : Fin (Fintype.card (Fin 3)) → ℝ :=
    fun i ↦ match i.1 with | 0 => 1 + Real.sqrt 3 | 1 => 1 - Real.sqrt 3 | _ => -2
  have hf : Antitone f := by
    have hsq3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hsq3_lt : Real.sqrt 3 < 2 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (3 : ℝ) < 2 ^ 2)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (simp only [f]; linarith)
  have hprod : distCharpoly (pathGraph 3) ℝ =
      ∏ i : Fin (Fintype.card (Fin 3)), (Polynomial.X - Polynomial.C (f i)) := by
    have hfin : (∏ i : Fin (Fintype.card (Fin 3)), (Polynomial.X - Polynomial.C (f i))) =
        ∏ i : Fin 3, (Polynomial.X - Polynomial.C (f (Fin.cast (Fintype.card_fin 3).symm i))) :=
      (Equiv.prod_comp (finCongr (Fintype.card_fin 3)).symm _).symm
    rw [distCharpoly_pathGraph_three ℝ, hfin, Fin.prod_univ_three]
    simp only [f, Fin.val_cast, Fin.val_zero, Fin.val_one, Fin.val_two,
      map_add, map_sub, map_neg, map_one, map_ofNat]
    have hsq : Polynomial.C (Real.sqrt 3) ^ 2 = (3 : ℝ[X]) := by
      rw [← Polynomial.C_pow, Real.sq_sqrt (by norm_num)]
      exact map_ofNat Polynomial.C 3
    ring_nf
    rw [hsq]
    ring
  have heig := distEigenvalues_eq_of_distCharpoly_prod f hf hprod
  exact (congrFun heig ⟨1, by simp⟩).trans rfl

end CanonicalSpectra

/-! ### 3. Spectral Lower Bound `-1 ≤ λ₂(D(G))`, Rigidity, and Spectral Gap -/

section SpectralLowerBoundAndGap

private lemma one_sub_sqrt_three_le_second_distEigenvalue_of_ne_top {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    1 - Real.sqrt 3 ≤ distEigenvalues G ⟨1, hV⟩ := by
  obtain ⟨x, y, hxy, hnxy⟩ := ne_top_iff_exists_not_adj.mp hne
  have hl : 1 < G.dist x y := hG.one_lt_dist_of_ne_of_not_adj hxy hnxy
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  obtain ⟨a, b, c, hab, hbc, hnac, hac⟩ := p.exists_adj_adj_not_adj_ne hp hl
  let g : Fin 3 → V := ![a, b, c]
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij hab.ne | exact absurd hij.symm hab.ne |
        exact absurd hij hbc.ne | exact absurd hij.symm hbc.ne |
        exact absurd hij hac | exact absurd hij.symm hac
  let emb : pathGraph 3 ↪g G :=
    { toFun := g
      inj' := hginj
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [g, pathGraph_adj, hab, hab.symm, hbc, hbc.symm, hnac, (mt G.adj_symm) hnac] }
  have hdiam : (pathGraph 3).diam ≤ 2 := by
    obtain ⟨u, v, huv⟩ := (pathGraph 3).exists_dist_eq_diam
    rw [← huv, dist_pathGraph_three]
    split_ifs <;> omega
  have hle := second_distEigenvalue_le_of_embedding_diam_le_two
    (connected_pathGraph_add_one 2) hdiam (by simp) emb
  rwa [second_distEigenvalue_pathGraph_three] at hle

/-- **Distance-spectral lower bound**: every connected finite simple graph `G` on at least `2`
vertices satisfies `-1 ≤ λ₂(D(G))`. -/
theorem Connected.neg_one_le_second_distEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    -1 ≤ distEigenvalues G ⟨1, hV⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w, hw⟩ := (hG u v).nonempty_neighborSet_left huv
  have hadj : G.Adj u w := (mem_neighborSet _ _ _).mp hw
  let g : Fin 2 → V := ![u, w]
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij hadj.ne | exact absurd hij.symm hadj.ne
  let emb : pathGraph 2 ↪g G :=
    { toFun := g
      inj' := hginj
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j
        · exact iff_of_false (G.loopless.irrefl u) (by decide)
        · exact iff_of_true hadj (by decide)
        · exact iff_of_true hadj.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl w) (by decide) }
  have hdiam : (pathGraph 2).diam ≤ 2 := by
    rw [pathGraph_two_eq_top, diam_top]; decide
  have hle := second_distEigenvalue_le_of_embedding_diam_le_two
    (connected_pathGraph_add_one 1) hdiam (by simp) emb
  rwa [second_distEigenvalue_pathGraph_two] at hle

/-- **Equality characterization**: for a connected finite simple graph `G` on `2 ≤ |V|` vertices,
`λ₂(D(G)) = -1` if and only if `G` is isomorphic to the complete graph `⊤`. -/
theorem Connected.second_distEigenvalue_eq_neg_one_iff_iso_top {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    distEigenvalues G ⟨1, hV⟩ = -1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph V)) := by
  constructor
  · intro heq
    by_cases htop : G = ⊤
    · subst htop; exact ⟨.refl⟩
    · have hle := one_sub_sqrt_three_le_second_distEigenvalue_of_ne_top hG hV htop
      rw [heq] at hle
      have hsq3 : Real.sqrt 3 < 2 :=
        Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (3 : ℝ) < 2 ^ 2)
      linarith
  · rintro ⟨e⟩
    have heig := congrFun (Iso.distEigenvalues_eq e) ⟨1, hV⟩
    simpa [second_distEigenvalue_top hV] using heig

/-- **Distance-spectral gap**: no connected finite simple graph `G` on `2 ≤ |V|` vertices satisfies
`-1 < λ₂(D(G)) < 1 - √3`. -/
theorem Connected.not_neg_one_lt_second_distEigenvalue_lt_one_sub_sqrt_three {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    ¬ (-1 < distEigenvalues G ⟨1, hV⟩ ∧ distEigenvalues G ⟨1, hV⟩ < 1 - Real.sqrt 3) := by
  rintro ⟨hgt, hlt⟩
  by_cases htop : G = ⊤
  · subst htop; rw [second_distEigenvalue_top hV] at hgt; exact lt_irrefl (-1 : ℝ) hgt
  · have hle := one_sub_sqrt_three_le_second_distEigenvalue_of_ne_top hG hV htop
    linarith

end SpectralLowerBoundAndGap

/-! ### 4. Rayleigh 2-Vector Lower Bound, Forbidden Subgraphs, and `K_{1,6}` Bound -/

section RayleighAndForbidden

private lemma rayleigh_pos_on_two_span {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (M : Matrix (Fin m) (Fin m) ℤ) (hAM : ∀ i j, A i j = (M i j : ℝ))
    (u v : Fin m → ℤ) (p q : ℤ) (hq : 0 < q)
    (h11 : 0 < q * (u ⬝ᵥ M *ᵥ u) - p * (u ⬝ᵥ u))
    (hdet : (q * (u ⬝ᵥ M *ᵥ v) - p * (u ⬝ᵥ v)) ^ 2 <
      (q * (u ⬝ᵥ M *ᵥ u) - p * (u ⬝ᵥ u)) * (q * (v ⬝ᵥ M *ᵥ v) - p * (v ⬝ᵥ v))) :
    ∃ (F : Submodule ℝ (Fin m → ℝ)) (δ : ℝ),
      0 < δ ∧ Module.finrank ℝ F = 2 ∧ (∃ x ∈ F, x ≠ 0) ∧
        ∀ x ∈ F, x ≠ 0 → (p : ℝ) / q + δ ≤ Matrix.rayleighQuotient A x := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let uR : Fin m → ℝ := fun i ↦ (u i : ℝ)
  let vR : Fin m → ℝ := fun i ↦ (v i : ℝ)
  let c : ℝ := (p : ℝ) / q
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsymm : ∀ x y : Fin m → ℝ, x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hA).eq, dotProduct_comm]
  have hdot_cast (x y : Fin m → ℤ) :
      ((x ⬝ᵥ y : ℤ) : ℝ) = (fun i ↦ (x i : ℝ)) ⬝ᵥ (fun i ↦ (y i : ℝ)) := by simp [dotProduct]
  have hquad_cast (x y : Fin m → ℤ) :
      ((x ⬝ᵥ M *ᵥ y : ℤ) : ℝ) = (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (y i : ℝ)) := by
    simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, hAM]
  let A11 : ℝ := uR ⬝ᵥ A *ᵥ uR - c * (uR ⬝ᵥ uR)
  let A12 : ℝ := uR ⬝ᵥ A *ᵥ vR - c * (uR ⬝ᵥ vR)
  let A22 : ℝ := vR ⬝ᵥ A *ᵥ vR - c * (vR ⬝ᵥ vR)
  have hA11_eq : A11 = ((q * (u ⬝ᵥ M *ᵥ u) - p * (u ⬝ᵥ u) : ℤ) : ℝ) / q := by
    dsimp [A11, c]; rw [← hquad_cast u u, ← hdot_cast u u]; push_cast; field_simp [hq_pos.ne']
  have hA12_eq : A12 = ((q * (u ⬝ᵥ M *ᵥ v) - p * (u ⬝ᵥ v) : ℤ) : ℝ) / q := by
    dsimp [A12, c]; rw [← hquad_cast u v, ← hdot_cast u v]; push_cast; field_simp [hq_pos.ne']
  have hA22_eq : A22 = ((q * (v ⬝ᵥ M *ᵥ v) - p * (v ⬝ᵥ v) : ℤ) : ℝ) / q := by
    dsimp [A22, c]; rw [← hquad_cast v v, ← hdot_cast v v]; push_cast; field_simp [hq_pos.ne']
  have hA11_pos : 0 < A11 := by rw [hA11_eq]; exact div_pos (by exact_mod_cast h11) hq_pos
  have hdet_pos : 0 < A11 * A22 - A12 ^ 2 := by
    have hZ : (0 : ℝ) < ((q * (u ⬝ᵥ M *ᵥ u) - p * (u ⬝ᵥ u)) *
        (q * (v ⬝ᵥ M *ᵥ v) - p * (v ⬝ᵥ v)) -
        (q * (u ⬝ᵥ M *ᵥ v) - p * (u ⬝ᵥ v)) ^ 2 : ℤ) := by exact_mod_cast sub_pos.mpr hdet
    rw [hA11_eq, hA12_eq, hA22_eq]
    calc 0 < ((q * (u ⬝ᵥ M *ᵥ u) - p * (u ⬝ᵥ u)) *
            (q * (v ⬝ᵥ M *ᵥ v) - p * (v ⬝ᵥ v)) -
            (q * (u ⬝ᵥ M *ᵥ v) - p * (u ⬝ᵥ v)) ^ 2 : ℤ) / (q : ℝ) ^ 2 :=
          div_pos hZ (sq_pos_of_pos hq_pos)
      _ = _ := by push_cast; ring
  have hA22_pos : 0 < A22 :=
    pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg A12) (sub_pos.mp hdet_pos)) hA11_pos.le
  let t : ℝ := min (A11 / 2) ((A11 * A22 - A12 ^ 2) / (2 * (A11 + A22)))
  have ht_pos : 0 < t := lt_min (half_pos hA11_pos) (div_pos hdet_pos (by positivity))
  have ht1 : 0 < A11 - t := by
    linarith [min_le_left (A11 / 2) ((A11 * A22 - A12 ^ 2) / (2 * (A11 + A22)))]
  have ht_det : 0 ≤ (A11 - t) * (A22 - t) - A12 ^ 2 := by
    have hle : t * (A11 + A22) ≤ (A11 * A22 - A12 ^ 2) / 2 := by
      have h1 : t ≤ (A11 * A22 - A12 ^ 2) / (2 * (A11 + A22)) := min_le_right _ _
      calc t * (A11 + A22) ≤ ((A11 * A22 - A12 ^ 2) / (2 * (A11 + A22))) * (A11 + A22) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (A11 * A22 - A12 ^ 2) / 2 := by field_simp [(by positivity : A11 + A22 ≠ 0)]
    nlinarith [sq_nonneg t]
  have hquad_ge (α β : ℝ) : t * (α ^ 2 + β ^ 2) ≤
      (α • uR + β • vR) ⬝ᵥ A *ᵥ (α • uR + β • vR) -
        c * ((α • uR + β • vR) ⬝ᵥ (α • uR + β • vR)) := by
    have hexpand :
        (α • uR + β • vR) ⬝ᵥ A *ᵥ (α • uR + β • vR) -
          c * ((α • uR + β • vR) ⬝ᵥ (α • uR + β • vR)) =
          A11 * α ^ 2 + 2 * A12 * α * β + A22 * β ^ 2 := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, A11, A12, A22,
        hsymm vR uR, dotProduct_comm vR uR]
      ring
    rw [hexpand]
    have hcs :
        (A11 - t) * ((A11 - t) * α ^ 2 + 2 * A12 * α * β + (A22 - t) * β ^ 2) =
          ((A11 - t) * α + A12 * β) ^ 2 + ((A11 - t) * (A22 - t) - A12 ^ 2) * β ^ 2 := by ring
    have hnonneg : 0 ≤ (A11 - t) * α ^ 2 + 2 * A12 * α * β + (A22 - t) * β ^ 2 := by
      have hrhs :
          0 ≤ ((A11 - t) * α + A12 * β) ^ 2 + ((A11 - t) * (A22 - t) - A12 ^ 2) * β ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg ht_det (sq_nonneg _))
      rw [← hcs] at hrhs; exact nonneg_of_mul_nonneg_right hrhs ht1
    linarith
  have huR_ne : uR ≠ 0 := fun h0 ↦ by
    have : A11 = 0 := by simp [A11, h0]
    linarith
  have huR_dot : 0 < uR ⬝ᵥ uR := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (uR i)) fun h ↦
      huR_ne (funext fun i ↦ mul_self_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (uR j)).mp h.symm i
      (Finset.mem_univ i)
  let N : ℝ := 2 * (uR ⬝ᵥ uR + vR ⬝ᵥ vR)
  have hN_pos : 0 < N := by
    have hv_nn : 0 ≤ vR ⬝ᵥ vR := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (vR i)
    dsimp [N]; linarith
  have hnorm_le (α β : ℝ) : (α • uR + β • vR) ⬝ᵥ (α • uR + β • vR) ≤ N * (α ^ 2 + β ^ 2) := by
    have hsub : 0 ≤ (α • uR - β • vR) ⬝ᵥ (α • uR - β • vR) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hid : (α • uR + β • vR) ⬝ᵥ (α • uR + β • vR) +
        (α • uR - β • vR) ⬝ᵥ (α • uR - β • vR) =
        2 * (α ^ 2 * (uR ⬝ᵥ uR) + β ^ 2 * (vR ⬝ᵥ vR)) := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm vR uR]; ring
    have hv_nn : 0 ≤ vR ⬝ᵥ vR := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (vR i)
    nlinarith [sq_nonneg α, sq_nonneg β, huR_dot.le]
  let B : Fin 2 → (Fin m → ℝ) := ![uR, vR]
  have hB_li : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg
    have h0 : g 0 • uR + g 1 • vR = 0 := by simpa [B] using hg
    have hg0 : (g 0 • uR + g 1 • vR) ⬝ᵥ A *ᵥ (g 0 • uR + g 1 • vR) -
        c * ((g 0 • uR + g 1 • vR) ⬝ᵥ (g 0 • uR + g 1 • vR)) = 0 := by rw [h0]; simp
    have hle0 := (hquad_ge (g 0) (g 1)).trans_eq hg0
    have hsq0 : g 0 ^ 2 + g 1 ^ 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    have hg0_eq : g 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (g 1)])
    have hg1_eq : g 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (g 0)])
    fin_cases i
    · exact hg0_eq
    · exact hg1_eq
  refine ⟨Submodule.span ℝ (Set.range B), t / N, div_pos ht_pos hN_pos,
    by rw [finrank_span_eq_card hB_li, Fintype.card_fin],
    ⟨uR, Submodule.subset_span ⟨0, rfl⟩, huR_ne⟩, fun x hxF hx0 ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxF
  rw [Fin.sum_univ_two] at hx0 ⊢
  dsimp [B] at hx0 ⊢
  rw [Matrix.le_rayleighQuotient_iff hx0]
  have h1 : (t / N) * ((g 0 • uR + g 1 • vR) ⬝ᵥ (g 0 • uR + g 1 • vR)) ≤
      t * (g 0 ^ 2 + g 1 ^ 2) := by
    calc (t / N) * ((g 0 • uR + g 1 • vR) ⬝ᵥ (g 0 • uR + g 1 • vR))
        ≤ (t / N) * (N * (g 0 ^ 2 + g 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left (hnorm_le (g 0) (g 1)) (div_pos ht_pos hN_pos).le
      _ = t * (g 0 ^ 2 + g 1 ^ 2) := by field_simp [hN_pos.ne']
  change (↑p / ↑q + t / N) * ((g 0 • uR + g 1 • vR) ⬝ᵥ (g 0 • uR + g 1 • vR)) ≤
      (g 0 • uR + g 1 • vR) ⬝ᵥ A *ᵥ (g 0 • uR + g 1 • vR)
  have h1' : (↑p / ↑q) * ((g 0 • uR + g 1 • vR) ⬝ᵥ (g 0 • uR + g 1 • vR)) =
      c * ((g 0 • uR + g 1 • vR) ⬝ᵥ (g 0 • uR + g 1 • vR)) := rfl
  linarith [hquad_ge (g 0) (g 1)]

/-- **Rayleigh 2-vector lower bound** for the second largest eigenvalue `λ₂(A)`: if `M` is an
integer matrix representing the real Hermitian matrix `A` and the `2 × 2` Gram form of `M - (p/q) I`
on two integer vectors `u, v : Fin m → ℤ` has positive `(1, 1)` entry and positive determinant, then
`p / q < λ₂(A)`. -/
theorem second_eigenvalues₀_gt_of_twoVec_int {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (M : Matrix (Fin m) (Fin m) ℤ) (hAM : ∀ i j, A i j = (M i j : ℝ))
    (u v : Fin m → ℤ) (p q : ℤ) (hq : 0 < q)
    (h11 : 0 < q * (u ⬝ᵥ M *ᵥ u) - p * (u ⬝ᵥ u))
    (hdet : (q * (u ⬝ᵥ M *ᵥ v) - p * (u ⬝ᵥ v)) ^ 2 <
      (q * (u ⬝ᵥ M *ᵥ u) - p * (u ⬝ᵥ u)) * (q * (v ⬝ᵥ M *ᵥ v) - p * (v ⬝ᵥ v))) :
    (p : ℝ) / q < hA.eigenvalues₀ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (by simpa using hm)⟩ := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨F, δ, hδ_pos, hF_dim, ⟨x₀, hx₀F, hx₀0⟩, hray⟩ :=
    rayleigh_pos_on_two_span hm hA M hAM u v p q hq h11 hdet
  have hinf_ge : (p : ℝ) / q + δ ≤ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) F := by
    rw [Matrix.subspaceInfNonZero_def]
    refine le_csInf ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun r ⟨x, hxF, hx0, hrx⟩ ↦ ?_
    rw [← hrx]; exact hray x hxF hx0
  let j : Fin (Fintype.card (Fin m)) := ⟨m - 2, by rw [Fintype.card_fin]; omega⟩
  have hj_rev : j.rev = ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (by simpa using hm)⟩ := by
    ext; simp [j, Fin.val_rev]; omega
  have hj_eq : hA.eigenvalues₀
        ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (by simpa using hm)⟩ =
      Matrix.maxMinFunctional (Matrix.rayleighQuotient A) 2 := by
    rw [← hj_rev, ← hA.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev,
      hA.eigenvaluesInc_eq_maxMinFunctional j]
    congr 1; simp [j]; omega
  have hbddA : BddAbove {r : ℝ | ∃ F' : Submodule ℝ (Fin m → ℝ),
      Module.finrank ℝ F' = 2 ∧ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) F' = r} := by
    refine ⟨hA.eigenvaluesInc ⟨Fintype.card (Fin m) - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, fun r ⟨F', hF'dim, hr⟩ ↦ ?_⟩
    obtain ⟨y, hyF', hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (hbot : F' = ⊥) ↦ by
      rw [hbot, finrank_bot] at hF'dim; omega
    have hinf_le : Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) F' ≤
        Matrix.rayleighQuotient A y := by
      rw [Matrix.subspaceInfNonZero_def]
      exact csInf_le (hA.bddBelow_rayleighQuotient F') ⟨y, hyF', hy0, rfl⟩
    rw [← hr]; exact hinf_le.trans (hA.rayleighQuotient_le_eigenvaluesInc_last hy0)
  have hsup_ge : Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) F ≤
      Matrix.maxMinFunctional (Matrix.rayleighQuotient A) 2 := by
    rw [Matrix.maxMinFunctional_def]; exact le_csSup hbddA ⟨F, hF_dim, rfl⟩
  linarith [hj_eq]

private lemma isForbiddenSubgraph_of_diam_le_two_of_twoVec {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V)
    (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold)
    {m : ℕ} (hm : 2 ≤ m) {H : SimpleGraph (Fin m)} (hH : H.Connected) (hdiam : H.diam ≤ 2)
    (M : Matrix (Fin m) (Fin m) ℤ) (hHM : ∀ i j : Fin m, (H.dist i j : ℝ) = (M i j : ℝ))
    (u v : Fin m → ℤ)
    (h11 : 0 < 1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u))
    (hdet : (1000 * (u ⬝ᵥ M *ᵥ v) - (-569) * (u ⬝ᵥ v)) ^ 2 <
      (1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u)) *
        (1000 * (v ⬝ᵥ M *ᵥ v) - (-569) * (v ⬝ᵥ v))) :
    IsForbiddenSubgraph G H := by
  rw [isForbiddenSubgraph_iff]
  refine ⟨fun emb ↦ ?_⟩
  have hle_emb :
      distEigenvalues H ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (by simpa using hm)⟩ ≤
        distEigenvalues G ⟨1, hV⟩ := by
    simpa only using second_distEigenvalue_le_of_embedding_diam_le_two hH hdiam
      (by simpa using hm) emb
  have hgt := second_eigenvalues₀_gt_of_twoVec_int hm (H.isHermitian_distanceMatrix ℝ) M
    (fun i j ↦ by simp only [distanceMatrix_apply]; exact hHM i j)
    u v (-569) 1000 (by decide) h11 hdet
  rw [← distEigenvalues_def] at hgt
  norm_num at hgt
  linarith [secondDistThreshold_lt]

private lemma contradiction_of_submatrix_fin5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V)
    (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold)
    (f : Fin 5 ↪ V) (M : Matrix (Fin 5) (Fin 5) ℤ)
    (hM : ∀ i j : Fin 5, (G.dist (f i) (f j) : ℝ) = (M i j : ℝ))
    (u v : Fin 5 → ℤ)
    (h11 : 0 < 1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u))
    (hdet : (1000 * (u ⬝ᵥ M *ᵥ v) - (-569) * (u ⬝ᵥ v)) ^ 2 <
      (1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u)) *
        (1000 * (v ⬝ᵥ M *ᵥ v) - (-569) * (v ⬝ᵥ v))) : False := by
  have hsub := (cauchy_interlace_hermitian (G.isHermitian_distanceMatrix ℝ) f ⟨1, by simp⟩).2
  have hgt := second_eigenvalues₀_gt_of_twoVec_int (by decide : 2 ≤ 5)
    ((G.isHermitian_distanceMatrix ℝ).submatrix f) M
    (fun i j ↦ by simpa only [Matrix.submatrix_apply, distanceMatrix_apply] using hM i j)
    u v (-569) 1000 (by decide) h11 hdet
  have hG1 : (G.isHermitian_distanceMatrix ℝ).eigenvalues₀
      (Fin.castLE (Fintype.card_le_of_embedding f) ⟨1, by simp⟩) = distEigenvalues G ⟨1, hV⟩ := by
    rw [distEigenvalues_def]; rfl
  rw [hG1] at hsub
  norm_num at hgt
  linarith [secondDistThreshold_lt]

private lemma dist_embedding_eq_one {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {u v : W} (h : H.Adj u v) : G.dist (f u) (f v) = 1 :=
  dist_eq_one_iff_adj.mpr (f.map_rel_iff.mpr h)

private lemma dist_embedding_eq_two {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (u v w : W) (hne : u ≠ v) (hnadj : ¬ H.Adj u v)
    (h1 : H.Adj u w) (h2 : H.Adj w v) : G.dist (f u) (f v) = 2 := by
  have hed : G.edist (f u) (f v) = 2 :=
    edist_eq_two_iff.mpr ⟨f.injective.ne hne, mt f.map_rel_iff.mp hnadj,
      ⟨f w, G.mem_commonNeighbors.mpr
        ⟨f.map_rel_iff.mpr h1, (f.map_rel_iff.mpr h2).symm⟩⟩⟩
  rw [SimpleGraph.dist, hed]; rfl

private lemma dist_embedding_two_or_three {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (f : H ↪g G) (u v a b : W) (hne : u ≠ v) (hnadj : ¬ H.Adj u v)
    (h1 : H.Adj u a) (h2 : H.Adj a b) (h3 : H.Adj b v) :
    G.dist (f u) (f v) = 2 ∨ G.dist (f u) (f v) = 3 := by
  have hgt : 1 < G.dist (f u) (f v) :=
    hG.one_lt_dist_of_ne_of_not_adj (f.injective.ne hne) (mt f.map_rel_iff.mp hnadj)
  have hle : G.dist (f u) (f v) ≤ 3 :=
    dist_le (Walk.cons (f.map_rel_iff.mpr h1)
      (Walk.cons (f.map_rel_iff.mpr h2) (Walk.cons (f.map_rel_iff.mpr h3) .nil)))
  omega

private def c4Mat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else if (cycleGraph 4).Adj i j then 1 else 2

private def c5Mat : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else if (cycleGraph 5).Adj i j then 1 else 2

private def h1Mat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 then 2 else 1

private def p5Mat (a b c : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then b
    else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then c
    else Int.natAbs ((i.val : ℤ) - (j.val : ℤ))

private def h2Mat (a b : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then b
    else if (i.val < 4 ∧ j.val < 4 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
        (i = 1 ∧ j = 4 ∨ i = 4 ∧ j = 1) then 1
    else 2

private def h3Mat (a b : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then b
    else if (i.val < 4 ∧ j.val < 4 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
        ((i = 0 ∨ i = 1) ∧ j = 4 ∨ i = 4 ∧ (j = 0 ∨ j = 1)) then 1
    else 2

private lemma p5Mat_symm (a b c : ℤ) (i j : Fin 5) : p5Mat a b c i j = p5Mat a b c j i := by
  fin_cases i <;> fin_cases j <;> simp [p5Mat]

private lemma h2Mat_symm (a b : ℤ) (i j : Fin 5) : h2Mat a b i j = h2Mat a b j i := by
  fin_cases i <;> fin_cases j <;> simp [h2Mat]

private lemma h3Mat_symm (a b : ℤ) (i j : Fin 5) : h3Mat a b i j = h3Mat a b j i := by
  fin_cases i <;> fin_cases j <;> simp [h3Mat]

private def twoThreeVal (x : Bool) : ℤ := if x then 3 else 2

private def p5VecU : Fin 5 → ℤ := fun _ ↦ 1

private def p5VecV (x y z : Bool) : Fin 5 → ℤ :=
  match x, y, z with
  | false, false, false => ![-1, 0, -1, 0, -1]
  | false, false, true => ![-1, 0, -1, -1, 0]
  | false, true, false => ![-1, 0, -1, 0, -1]
  | false, true, true => ![-1, 1, -1, 0, 0]
  | true, false, false => ![-1, 0, 0, -1, 0]
  | true, false, true => ![-1, 0, -1, -1, 0]
  | true, true, false => ![0, -1, 1, -1, 0]
  | true, true, true => ![-1, 1, 0, -1, 1]

private def h2VecU : Fin 5 → ℤ := fun _ ↦ 1

private def h2VecV (x y : Bool) : Fin 5 → ℤ :=
  match x, y with
  | false, false => ![-1, 0, -1, 0, -1]
  | false, true => ![-1, 1, -1, 0, -1]
  | true, false => ![-1, 1, -1, 0, -1]
  | true, true => ![-1, 1, -2, 0, -1]

private def h3VecU (x y : Bool) : Fin 5 → ℤ :=
  match x, y with
  | true, true => ![0, 2, 0, 1, 0]
  | _, _ => fun _ ↦ 1

private def h3VecV (x y : Bool) : Fin 5 → ℤ :=
  match x, y with
  | false, false => ![-1, 1, -1, 0, -1]
  | false, true => ![-1, 0, -1, 0, 0]
  | true, false => ![-1, -1, 0, -1, 0]
  | true, true => ![-1, -3, -4, -2, -1]

private lemma p5_twoVec_valid : ∀ x y z : Bool,
    let M := p5Mat (twoThreeVal x) (twoThreeVal y) (twoThreeVal z)
    let u := p5VecU
    let v := p5VecV x y z
    0 < 1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u) ∧
    (1000 * (u ⬝ᵥ M *ᵥ v) - (-569) * (u ⬝ᵥ v)) ^ 2 <
      (1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u)) *
        (1000 * (v ⬝ᵥ M *ᵥ v) - (-569) * (v ⬝ᵥ v)) := by
  decide

private lemma h2_twoVec_valid : ∀ x y : Bool,
    let M := h2Mat (twoThreeVal x) (twoThreeVal y)
    let u := h2VecU
    let v := h2VecV x y
    0 < 1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u) ∧
    (1000 * (u ⬝ᵥ M *ᵥ v) - (-569) * (u ⬝ᵥ v)) ^ 2 <
      (1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u)) *
        (1000 * (v ⬝ᵥ M *ᵥ v) - (-569) * (v ⬝ᵥ v)) := by
  decide

private lemma h3_twoVec_valid : ∀ x y : Bool,
    let M := h3Mat (twoThreeVal x) (twoThreeVal y)
    let u := h3VecU x y
    let v := h3VecV x y
    0 < 1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u) ∧
    (1000 * (u ⬝ᵥ M *ᵥ v) - (-569) * (u ⬝ᵥ v)) ^ 2 <
      (1000 * (u ⬝ᵥ M *ᵥ u) - (-569) * (u ⬝ᵥ u)) *
        (1000 * (v ⬝ᵥ M *ᵥ v) - (-569) * (v ⬝ᵥ v)) := by
  decide

private lemma nat_eq_two_or_three_iff {n : ℕ} (h : n = 2 ∨ n = 3) :
    ∃ x : Bool, (n : ℤ) = twoThreeVal x := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private lemma match_upper_fin5 {V : Type*} {G : SimpleGraph V} {f : Fin 5 → V}
    {M : Matrix (Fin 5) (Fin 5) ℤ} (hsym : ∀ i j : Fin 5, M i j = M j i)
    (hup : ∀ i j : Fin 5, i < j → (G.dist (f i) (f j) : ℝ) = (M i j : ℝ))
    (hdiag : ∀ i : Fin 5, M i i = 0) (i j : Fin 5) :
    (G.dist (f i) (f j) : ℝ) = (M i j : ℝ) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hup i j hij
  · simp [hdiag]
  · rw [G.dist_comm, hsym i j]; exact hup j i hij

private lemma forbidden_pathGraph_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold) :
    IsForbiddenSubgraph G (pathGraph 5) :=
  (isForbiddenSubgraph_iff _ _).mpr ⟨fun f ↦ by
    have h01 := dist_embedding_eq_one f (by decide : (pathGraph 5).Adj 0 1)
    have h12 := dist_embedding_eq_one f (by decide : (pathGraph 5).Adj 1 2)
    have h23 := dist_embedding_eq_one f (by decide : (pathGraph 5).Adj 2 3)
    have h34 := dist_embedding_eq_one f (by decide : (pathGraph 5).Adj 3 4)
    have h02 := dist_embedding_eq_two f 0 2 1 (by decide) (by decide) (by decide) (by decide)
    have h13 := dist_embedding_eq_two f 1 3 2 (by decide) (by decide) (by decide) (by decide)
    have h24 := dist_embedding_eq_two f 2 4 3 (by decide) (by decide) (by decide) (by decide)
    have h03 := dist_embedding_two_or_three hG f 0 3 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h14 := dist_embedding_two_or_three hG f 1 4 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h04_gt : 1 < G.dist (f 0) (f 4) :=
      hG.one_lt_dist_of_ne_of_not_adj (f.injective.ne (by decide))
        (mt f.map_rel_iff.mp (by decide))
    have h04_le : G.dist (f 0) (f 4) ≤ 4 := by
      calc G.dist (f 0) (f 4) ≤ G.dist (f 0) (f 3) + G.dist (f 3) (f 4) := hG.dist_triangle
        _ ≤ 3 + 1 := by omega
    have hmatch (a b c : ℤ) (ha : (G.dist (f 0) (f 3) : ℝ) = a)
        (hb : (G.dist (f 0) (f 4) : ℝ) = b) (hc : (G.dist (f 1) (f 4) : ℝ) = c)
        (i j : Fin 5) : (G.dist (f i) (f j) : ℝ) = (p5Mat a b c i j : ℝ) := by
      refine match_upper_fin5 (p5Mat_symm a b c) (fun x y hxy ↦ ?_)
        (fun x ↦ by simp [p5Mat]) i j
      fin_cases x <;> fin_cases y <;> try exact absurd hxy (by decide)
      all_goals simp [p5Mat, ha, hb, hc, h01, h12, h23, h34, h02, h13, h24]
    by_cases hb4 : G.dist (f 0) (f 4) = 4
    · have htri03 : G.dist (f 0) (f 4) ≤ G.dist (f 0) (f 3) + G.dist (f 3) (f 4) :=
        hG.dist_triangle
      have htri14 : G.dist (f 0) (f 4) ≤ G.dist (f 0) (f 1) + G.dist (f 1) (f 4) :=
        hG.dist_triangle
      have ha3 : G.dist (f 0) (f 3) = 3 := by omega
      have hc3 : G.dist (f 1) (f 4) = 3 := by omega
      exact contradiction_of_submatrix_fin5 hV hle f.toEmbedding (p5Mat 3 4 3)
        (hmatch 3 4 3 (by simp [ha3]) (by simp [hb4]) (by simp [hc3]))
        ![1, 1, 1, 1, 1] ![-1, 1, -2, 1, -1] (by decide) (by decide)
    · have hb23 : G.dist (f 0) (f 4) = 2 ∨ G.dist (f 0) (f 4) = 3 := by omega
      obtain ⟨x, hx⟩ := nat_eq_two_or_three_iff h03
      obtain ⟨y, hy⟩ := nat_eq_two_or_three_iff hb23
      obtain ⟨z, hz⟩ := nat_eq_two_or_three_iff h14
      exact contradiction_of_submatrix_fin5 hV hle f.toEmbedding
        (p5Mat (twoThreeVal x) (twoThreeVal y) (twoThreeVal z))
        (hmatch _ _ _ (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz))
        p5VecU (p5VecV x y z) (p5_twoVec_valid x y z).1 (p5_twoVec_valid x y z).2⟩

private lemma forbidden_graphH2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold) :
    IsForbiddenSubgraph G graphH2 :=
  (isForbiddenSubgraph_iff _ _).mpr ⟨fun f ↦ by
    have h01 := dist_embedding_eq_one f (by decide : graphH2.Adj 0 1)
    have h12 := dist_embedding_eq_one f (by decide : graphH2.Adj 1 2)
    have h23 := dist_embedding_eq_one f (by decide : graphH2.Adj 2 3)
    have h14 := dist_embedding_eq_one f (by decide : graphH2.Adj 1 4)
    have h02 := dist_embedding_eq_two f 0 2 1 (by decide) (by decide) (by decide) (by decide)
    have h13 := dist_embedding_eq_two f 1 3 2 (by decide) (by decide) (by decide) (by decide)
    have h04 := dist_embedding_eq_two f 0 4 1 (by decide) (by decide) (by decide) (by decide)
    have h24 := dist_embedding_eq_two f 2 4 1 (by decide) (by decide) (by decide) (by decide)
    have h03 := dist_embedding_two_or_three hG f 0 3 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h34 := dist_embedding_two_or_three hG f 3 4 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨x, hx⟩ := nat_eq_two_or_three_iff h03
    obtain ⟨y, hy⟩ := nat_eq_two_or_three_iff h34
    have hmatch (i j : Fin 5) :
        (G.dist (f i) (f j) : ℝ) = (h2Mat (twoThreeVal x) (twoThreeVal y) i j : ℝ) := by
      have ha : (G.dist (f 0) (f 3) : ℝ) = (twoThreeVal x : ℝ) := by exact_mod_cast hx
      have hb : (G.dist (f 3) (f 4) : ℝ) = (twoThreeVal y : ℝ) := by exact_mod_cast hy
      refine match_upper_fin5 (h2Mat_symm _ _) (fun u v huv ↦ ?_)
        (fun u ↦ by simp [h2Mat]) i j
      fin_cases u <;> fin_cases v <;> try exact absurd huv (by decide)
      all_goals simp [h2Mat, ha, hb, h01, h12, h23, h14, h02, h13, h04, h24]
    exact contradiction_of_submatrix_fin5 hV hle f.toEmbedding
      (h2Mat (twoThreeVal x) (twoThreeVal y)) hmatch h2VecU (h2VecV x y)
      (h2_twoVec_valid x y).1 (h2_twoVec_valid x y).2⟩

private lemma forbidden_graphH3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold) :
    IsForbiddenSubgraph G graphH3 :=
  (isForbiddenSubgraph_iff _ _).mpr ⟨fun f ↦ by
    have h01 := dist_embedding_eq_one f (by decide : graphH3.Adj 0 1)
    have h12 := dist_embedding_eq_one f (by decide : graphH3.Adj 1 2)
    have h23 := dist_embedding_eq_one f (by decide : graphH3.Adj 2 3)
    have h04 := dist_embedding_eq_one f (by decide : graphH3.Adj 0 4)
    have h14 := dist_embedding_eq_one f (by decide : graphH3.Adj 1 4)
    have h02 := dist_embedding_eq_two f 0 2 1 (by decide) (by decide) (by decide) (by decide)
    have h13 := dist_embedding_eq_two f 1 3 2 (by decide) (by decide) (by decide) (by decide)
    have h24 := dist_embedding_eq_two f 2 4 1 (by decide) (by decide) (by decide) (by decide)
    have h03 := dist_embedding_two_or_three hG f 0 3 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h34 := dist_embedding_two_or_three hG f 3 4 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨x, hx⟩ := nat_eq_two_or_three_iff h03
    obtain ⟨y, hy⟩ := nat_eq_two_or_three_iff h34
    have hmatch (i j : Fin 5) :
        (G.dist (f i) (f j) : ℝ) = (h3Mat (twoThreeVal x) (twoThreeVal y) i j : ℝ) := by
      have ha : (G.dist (f 0) (f 3) : ℝ) = (twoThreeVal x : ℝ) := by exact_mod_cast hx
      have hb : (G.dist (f 3) (f 4) : ℝ) = (twoThreeVal y : ℝ) := by exact_mod_cast hy
      refine match_upper_fin5 (h3Mat_symm _ _) (fun u v huv ↦ ?_)
        (fun u ↦ by simp [h3Mat]) i j
      fin_cases u <;> fin_cases v <;> try exact absurd huv (by decide)
      all_goals simp [h3Mat, ha, hb, h01, h12, h23, h04, h14, h02, h13, h24]
    exact contradiction_of_submatrix_fin5 hV hle f.toEmbedding
      (h3Mat (twoThreeVal x) (twoThreeVal y)) hmatch (h3VecU x y) (h3VecV x y)
      (h3_twoVec_valid x y).1 (h3_twoVec_valid x y).2⟩

/-- **Forbidden induced subgraphs**: every connected finite simple graph `G` with `2 ≤ |V|` and
`λ₂(D(G)) ≤ (17 - √329) / 2` forbids induced copies of `cycleGraph 4`, `cycleGraph 5`,
`pathGraph 5`, `graphH1`, `graphH2`, and `graphH3`. -/
theorem Connected.isForbiddenSubgraph_of_second_distEigenvalue_le {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold) :
    IsForbiddenSubgraph G (cycleGraph 4) ∧
      IsForbiddenSubgraph G (cycleGraph 5) ∧
      IsForbiddenSubgraph G (pathGraph 5) ∧
      IsForbiddenSubgraph G graphH1 ∧
      IsForbiddenSubgraph G graphH2 ∧
      IsForbiddenSubgraph G graphH3 := by
  have hc4_diam : (cycleGraph 4).diam ≤ 2 := by
    obtain ⟨u, v, huv⟩ := (cycleGraph 4).exists_dist_eq_diam
    rw [← huv, dist_cycleGraph_four_eq]
    split_ifs <;> omega
  have hc5_diam : (cycleGraph 5).diam ≤ 2 := by
    obtain ⟨u, v, huv⟩ := (cycleGraph 5).exists_dist_eq_diam
    rw [← huv, dist_cycleGraph_five_eq]
    split_ifs <;> omega
  have hh1_diam : graphH1.diam ≤ 2 := by
    obtain ⟨u, v, huv⟩ := graphH1.exists_dist_eq_diam
    rw [← huv, dist_graphH1_eq]
    split_ifs <;> omega
  refine ⟨?_, ?_, forbidden_pathGraph_five hG hV hle, ?_,
    forbidden_graphH2 hG hV hle, forbidden_graphH3 hG hV hle⟩
  · exact isForbiddenSubgraph_of_diam_le_two_of_twoVec hV hle (by decide)
      (@connected_cycleGraph_add_one 3) hc4_diam c4Mat
      (fun i j ↦ by rw [dist_cycleGraph_four_eq]; simp [c4Mat])
      ![1, 1, 1, 1] ![-1, 0, -1, 0] (by decide) (by decide)
  · exact isForbiddenSubgraph_of_diam_le_two_of_twoVec hV hle (by decide)
      (@connected_cycleGraph_add_one 4) hc5_diam c5Mat
      (fun i j ↦ by rw [dist_cycleGraph_five_eq]; simp [c5Mat])
      ![1, 1, 1, 1, 1] ![-1, 0, 0, -1, 1] (by decide) (by decide)
  · exact isForbiddenSubgraph_of_diam_le_two_of_twoVec hV hle (by decide)
      connected_graphH1 hh1_diam h1Mat
      (fun i j ↦ by rw [dist_graphH1_eq]; simp [h1Mat])
      ![1, 1, 1, 1] ![-1, 0, -1, 0] (by decide) (by decide)

private def k16Mat : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2

/-- Strict spectral lower bound `√2 - 2 < λ₂(D(K_{1,6}))` for the `7`-vertex star graph
`starGraph (0 : Fin 7)`. -/
theorem second_distEigenvalue_starGraph_fin_seven_gt :
    Real.sqrt 2 - 2 < distEigenvalues (starGraph (0 : Fin 7)) ⟨1, by simp⟩ := by
  have hgt := second_eigenvalues₀_gt_of_twoVec_int (by decide : 2 ≤ 7)
    ((starGraph (0 : Fin 7)).isHermitian_distanceMatrix ℝ) k16Mat
    (fun i j ↦ by
      simp only [distanceMatrix_apply, dist_starGraph_fin_seven, k16Mat, Matrix.of_apply]
      split_ifs <;> simp)
    (fun _ ↦ 1) ![-1, 0, 0, 0, 0, 0, 0] (-569) 1000 (by decide) (by decide) (by decide)
  rw [← distEigenvalues_def] at hgt
  norm_num at hgt
  linarith [sqrt_two_sub_two_lt_secondDistThreshold, secondDistThreshold_lt]

end RayleighAndForbidden

end Papers.arxiv_1504_04225
