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

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions and Graph Families for Second Largest Distance Eigenvalues

Introduces the distance spectrum, distance characteristic polynomial, distance cospectrality,
distance-spectral determination, the threshold $\frac{17 - \sqrt{329}}{2}$, forbidden induced
subgraphs (`Fig. 2` and $K_{1,6}$), and the extremal families $K_s^t$
(`Papers.arxiv_1504_04225.cliquePendantGraph`) and $K_n^{n_1,\ldots,n_k}$
(`Papers.arxiv_1504_04225.coneCliquesGraph`) for Ruifang Liu, Jie Xue, and Litao Guo,
*On the second largest distance eigenvalue of a graph* (`arXiv:1504.04225v1`).

## Main declarations

- **Distance spectrum & cospectrality (`SimpleGraph`)**: `distEigenvalues`, `distEigenvalues_def`,
  `distEigenvalues_antitone`, `distEigenvalues_congr_decidable`, `Iso.distEigenvalues_eq`,
  `sum_distEigenvalues_eq_zero`, `sum_sq_distEigenvalues_eq_sum_sq_dist`, `distCharpoly`,
  `distCharpoly_def`, `distCharpoly_congr_decidable`, `distCharpoly_map`,
  `distCharpoly_real_eq_prod`, `Iso.distCharpoly_eq`, `eval_distCharpoly_distEigenvalues`,
  `AreDistCospectral`, `areDistCospectral_iff`, `areDistCospectral_iff_distCharpoly_eq`,
  `AreDistCospectral.{card_eq,distEigenvalues_eq,refl,symm,trans,distCharpoly_eq}`,
  `Iso.areDistCospectral`, `IsDeterminedByDistSpectrum`, `isDeterminedByDistSpectrum_def`,
  `IsDeterminedByDistSpectrum.{iso_of_areDistCospectral,of_iso}`,
  `Iso.isDeterminedByDistSpectrum_iff`, `isDeterminedByDistSpectrum_top`.
- **Threshold & forbidden subgraphs (`SimpleGraph`)**: `secondDistThreshold`,
  `secondDistThreshold_def`, `lt_secondDistThreshold`, `secondDistThreshold_lt`,
  `sqrt_two_sub_two_lt_secondDistThreshold`, `IsForbiddenSubgraph`, `isForbiddenSubgraph_def`,
  `isForbiddenSubgraph_iff`, `IsForbiddenSubgraph.{of_embedding,of_subgraph_embedding,of_iso}`,
  `Iso.isForbiddenSubgraph_iff`, `graphH1`, `graphH2`, `graphH3`,
  `connected_{graphH1,graphH2,graphH3}`, `dist_{graphH1,graphH2,graphH3}_eq`,
  `dist_cycleGraph_four_eq`, `dist_cycleGraph_five_eq`, `dist_pathGraph_five_eq`,
  `dist_starGraph_fin_eq`, `dist_starGraph_fin_seven`.
- **Clique-pendant family $K_s^t$ (`SimpleGraph`)**: `cliquePendantGraph`,
  `cliquePendantGraph_def`, `cliquePendantGraph_adj_{inl_inl,inl_inr,inr_inl,inr_inr}`,
  `connected_cliquePendantGraph`, `two_mul_card_edgeFinset_cliquePendantGraph`,
  `card_edgeFinset_cliquePendantGraph`, `dist_cliquePendantGraph_{inl_inl,inl_inr,inr_inl,inr_inr}`,
  `InCliquePendantFamily`, `inCliquePendantFamily_iff`, `InCliquePendantFamily.of_iso`,
  `Iso.inCliquePendantFamily_iff`.
- **Cone-of-cliques family $K_n^{n_1,\ldots,n_k}$ (`SimpleGraph`)**: `coneCliquesGraph`,
  `coneCliquesGraph_def`,
  `coneCliquesGraph_adj_{none_none,none_some,some_none,some_some,some_mk_same,some_mk_of_ne}`,
  `connected_coneCliquesGraph`, `two_mul_card_edgeFinset_coneCliquesGraph`,
  `card_edgeFinset_coneCliquesGraph`,
  `dist_coneCliquesGraph_{none_none,none_some,some_none,some_some}`, `InConeCliquesFamily`,
  `inConeCliquesFamily_iff`, `InConeCliquesFamily.of_iso`, `Iso.inConeCliquesFamily_iff`,
  `inConeCliquesFamily_iff_exists_universal_disjoint_cliques`.

## Source correspondence

Corresponds to `arXiv:1504.04225v1`:
- Section 1 (distance spectrum, $D$-cospectrality, $D$-spectral determination, $K_s^t$,
  $K_n^{n_1,\ldots,n_k}$): `distEigenvalues`, `distCharpoly`, `AreDistCospectral`,
  `IsDeterminedByDistSpectrum`, `cliquePendantGraph`, `InCliquePendantFamily`,
  `coneCliquesGraph`, `InConeCliquesFamily`,
  `inConeCliquesFamily_iff_exists_universal_disjoint_cliques`.
- Section 2 (Lemma 2.5, Fig. 2, threshold $\frac{17-\sqrt{329}}{2}$): `secondDistThreshold`,
  `IsForbiddenSubgraph`, `graphH1`, `graphH2`, `graphH3`, `dist_graphH1_eq`,
  `dist_graphH2_eq`, `dist_graphH3_eq`, `dist_cycleGraph_four_eq`, `dist_cycleGraph_five_eq`,
  `dist_pathGraph_five_eq`.
- Section 3 (Theorem 3.6, Theorem 3.7, `K_n` determination, $K_{1,6}$ distances):
  `isDeterminedByDistSpectrum_top`, `dist_starGraph_fin_seven`,
  `card_edgeFinset_cliquePendantGraph`, `card_edgeFinset_coneCliquesGraph`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1504_04225

open SimpleGraph

/-! ### 1. Distance Eigenvalues, Characteristic Polynomials, and Cospectrality -/

section DistEigenvaluesDecidable

variable {V : Type*} [Fintype V]

/-- Ordered real distance eigenvalues of a finite simple graph `G` in nonincreasing order. -/
noncomputable def distEigenvalues [DecidableEq V] (G : SimpleGraph V) :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀

theorem distEigenvalues_def [DecidableEq V] (G : SimpleGraph V) :
    distEigenvalues G = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ := rfl

/-- `Papers.arxiv_1504_04225.distEigenvalues` is independent of the `DecidableEq V` instance. -/
theorem distEigenvalues_congr_decidable (G : SimpleGraph V) (d₁ d₂ : DecidableEq V) :
    @distEigenvalues V _ d₁ G = @distEigenvalues V _ d₂ G := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- The monic distance characteristic polynomial `det (X · I - D(G))` of `G` over `R`. -/
noncomputable def distCharpoly [DecidableEq V] (G : SimpleGraph V) (R : Type*) [CommRing R] :
    R[X] :=
  (G.distanceMatrix R).charpoly

theorem distCharpoly_def [DecidableEq V] (G : SimpleGraph V) (R : Type*) [CommRing R] :
    distCharpoly G R = (G.distanceMatrix R).charpoly := rfl

/-- `Papers.arxiv_1504_04225.distCharpoly` is independent of the `DecidableEq V` instance. -/
theorem distCharpoly_congr_decidable (G : SimpleGraph V) (R : Type*) [CommRing R]
    (d₁ d₂ : DecidableEq V) : @distCharpoly V _ d₁ G R _ = @distCharpoly V _ d₂ G R _ := by
  cases Subsingleton.elim d₁ d₂; rfl

end DistEigenvaluesDecidable

section DistSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered real distance eigenvalue tuple `distEigenvalues G` is antitone. -/
theorem distEigenvalues_antitone (G : SimpleGraph V) : Antitone (distEigenvalues G) :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀_antitone

@[simp, grind =]
theorem distCharpoly_map (G : SimpleGraph V) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (distCharpoly G R).map f = distCharpoly G S := by
  have hmat : (G.distanceMatrix R).map f = G.distanceMatrix S := by ext u v; simp
  rw [distCharpoly_def, distCharpoly_def, ← Matrix.charpoly_map, hmat]

/-- Linear factorization of `distCharpoly G ℝ` in terms of `distEigenvalues G`. -/
theorem distCharpoly_real_eq_prod (G : SimpleGraph V) :
    distCharpoly G ℝ =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (distEigenvalues G i)) := by
  rw [distCharpoly_def, (G.isHermitian_distanceMatrix ℝ).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- Isomorphic finite simple graphs have equal distance characteristic polynomials over `R`. -/
theorem Iso.distCharpoly_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [CommRing R] :
    distCharpoly G R = distCharpoly H R := by
  rw [distCharpoly_def, distCharpoly_def, ← e.reindex_distanceMatrix R, Matrix.charpoly_reindex]

@[simp, grind =]
theorem eval_distCharpoly_distEigenvalues (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    (distCharpoly G ℝ).eval (distEigenvalues G i) = 0 := by
  rw [distCharpoly_real_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma distEigenvalues_eq_of_distCharpoly_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hchar : distCharpoly G ℝ = distCharpoly H ℝ)
    (hcard : Fintype.card V = Fintype.card W) (i : Fin (Fintype.card V)) :
    distEigenvalues G i = distEigenvalues H (i.cast hcard) := by
  have hlist : List.ofFn (distEigenvalues G) = List.ofFn (distEigenvalues H) := by
    rw [distEigenvalues_def, distEigenvalues_def,
      ← (G.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← distCharpoly_def, ← distCharpoly_def, hchar]
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := hcard ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (distEigenvalues H) (Fin.ext rfl))

/-- Isomorphic finite simple graphs have equal ordered real distance eigenvalue tuples. -/
theorem Iso.distEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distEigenvalues G = distEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) :=
  funext fun i ↦
    distEigenvalues_eq_of_distCharpoly_eq (Iso.distCharpoly_eq e ℝ) (Fintype.card_congr e.toEquiv) i

/-- The sum of the real distance eigenvalues of any finite simple graph is `0`. -/
theorem sum_distEigenvalues_eq_zero (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), distEigenvalues G i = 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), distEigenvalues G i =
      ∑ v : V, (G.isHermitian_distanceMatrix ℝ).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  have htr : (G.distanceMatrix ℝ).trace = 0 := by simp [Matrix.trace]
  rw [hsum]; simpa [htr] using (G.isHermitian_distanceMatrix ℝ).trace_eq_sum_eigenvalues.symm

/-- The sum of squares of the real distance eigenvalues equals the sum of squared distances. -/
theorem sum_sq_distEigenvalues_eq_sum_sq_dist (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), distEigenvalues G i ^ 2 =
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) ^ 2 := by
  have hsum : ∑ i : Fin (Fintype.card V), distEigenvalues G i ^ 2 =
      ∑ v : V, (G.isHermitian_distanceMatrix ℝ).eigenvalues v ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ ?_
    rw [distEigenvalues_def, (G.isHermitian_distanceMatrix ℝ).eigenvalues_apply_equivOfCardEq]
  have htr : ((G.distanceMatrix ℝ) ^ 2).trace =
      ∑ v : V, (G.isHermitian_distanceMatrix ℝ).eigenvalues v ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (G.isHermitian_distanceMatrix ℝ).trace_pow_eq_sum_eigenvalues_pow 2
  rw [hsum, ← htr, sq, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, distanceMatrix_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [G.dist_comm (u := v) (v := u), ← sq]

end DistSpectrum

section DistCospectrality

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- Two finite simple graphs are **distance-cospectral** (`D`-cospectral) if they have the same
vertex cardinality and identical ordered real distance eigenvalues. -/
def AreDistCospectral (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ h : Fintype.card V = Fintype.card W,
    ∀ i : Fin (Fintype.card V), distEigenvalues G i = distEigenvalues H (i.cast h)

@[grind =]
theorem areDistCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    AreDistCospectral G H ↔
      ∃ h : Fintype.card V = Fintype.card W,
        ∀ i : Fin (Fintype.card V), distEigenvalues G i = distEigenvalues H (i.cast h) := Iff.rfl

/-- Two finite simple graphs are distance-cospectral iff their real distance charpolys agree. -/
theorem areDistCospectral_iff_distCharpoly_eq (G : SimpleGraph V) (H : SimpleGraph W) :
    AreDistCospectral G H ↔ distCharpoly G ℝ = distCharpoly H ℝ := by
  constructor
  · rintro ⟨h, hi⟩
    rw [distCharpoly_real_eq_prod G, distCharpoly_real_eq_prod H]
    exact Fintype.prod_equiv (finCongr h) _ _ fun i ↦ by rw [hi i]; rfl
  · intro hchar
    have hcard : Fintype.card V = Fintype.card W := by
      simpa [distCharpoly_def, Matrix.charpoly_natDegree_eq_dim] using
        congrArg Polynomial.natDegree hchar
    exact ⟨hcard, distEigenvalues_eq_of_distCharpoly_eq hchar hcard⟩

/-- Distance-cospectral finite simple graphs have equal vertex cardinalities. -/
theorem AreDistCospectral.card_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (h : AreDistCospectral G H) : Fintype.card V = Fintype.card W := h.1

/-- Distance-cospectral finite simple graphs have equal `i`-th distance eigenvalues. -/
theorem AreDistCospectral.distEigenvalues_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (h : AreDistCospectral G H) (i : Fin (Fintype.card V)) :
    distEigenvalues G i = distEigenvalues H (i.cast h.card_eq) := h.choose_spec i

/-- Reflexivity of distance cospectrality. -/
theorem AreDistCospectral.refl (G : SimpleGraph V) : AreDistCospectral G G := ⟨rfl, fun _ ↦ rfl⟩

/-- Symmetry of distance cospectrality. -/
@[symm]
theorem AreDistCospectral.symm {G : SimpleGraph V} {H : SimpleGraph W}
    (h : AreDistCospectral G H) : AreDistCospectral H G :=
  ⟨h.card_eq.symm, fun j ↦
    (congrArg (distEigenvalues H) (Fin.ext rfl)).trans
      (h.distEigenvalues_eq (j.cast h.card_eq.symm)).symm⟩

/-- Transitivity of distance cospectrality. -/
@[trans]
theorem AreDistCospectral.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (hGH : AreDistCospectral G H) (hHK : AreDistCospectral H K) : AreDistCospectral G K :=
  ⟨hGH.card_eq.trans hHK.card_eq, fun i ↦
    (hGH.distEigenvalues_eq i).trans (hHK.distEigenvalues_eq (i.cast hGH.card_eq))⟩

/-- Isomorphic finite simple graphs are distance-cospectral. -/
theorem Iso.areDistCospectral {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    AreDistCospectral G H := (areDistCospectral_iff_distCharpoly_eq G H).mpr (Iso.distCharpoly_eq e
      ℝ)

/-- Distance-cospectral finite simple graphs have equal distance charpolys over every `R`. -/
theorem AreDistCospectral.distCharpoly_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (h : AreDistCospectral G H) (R : Type*) [CommRing R] : distCharpoly G R = distCharpoly H R := by
  have hR := (areDistCospectral_iff_distCharpoly_eq G H).mp h
  rw [← distCharpoly_map G (Int.castRingHom ℝ), ← distCharpoly_map H (Int.castRingHom ℝ)] at hR
  have hZ := Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hR
  rw [← distCharpoly_map G (Int.castRingHom R), ← distCharpoly_map H (Int.castRingHom R), hZ]

/-- A finite simple graph `G` is **determined by its distance spectrum** if every connected finite
simple graph `H` (on `W : Type`) distance-cospectral to `G` is isomorphic to `G`. -/
def IsDeterminedByDistSpectrum (G : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
    H.Connected → AreDistCospectral G H → Nonempty (G ≃g H)

theorem isDeterminedByDistSpectrum_def (G : SimpleGraph V) :
    IsDeterminedByDistSpectrum G ↔
      ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
        H.Connected → AreDistCospectral G H → Nonempty (G ≃g H) := Iff.rfl

/-- Universe-polymorphic elimination for `Papers.arxiv_1504_04225.IsDeterminedByDistSpectrum`. -/
theorem IsDeterminedByDistSpectrum.iso_of_areDistCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsDeterminedByDistSpectrum G) (hH : H.Connected) (hcos : AreDistCospectral G H) :
    Nonempty (G ≃g H) := by
  classical
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap eW.symm
  let iso : H ≃g H' := { toEquiv := eW, map_rel_iff' := fun {a b} ↦ by simp [H'] }
  exact ⟨(hG H' (iso.connected_iff.mp hH) (hcos.trans (Iso.areDistCospectral iso))).some.trans
    iso.symm⟩

/-- Determination by the distance spectrum is preserved under graph isomorphism. -/
theorem IsDeterminedByDistSpectrum.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsDeterminedByDistSpectrum G) : IsDeterminedByDistSpectrum H := by
  intro U _ _ K hK hHK
  exact ⟨e.symm.trans (hG K hK ((Iso.areDistCospectral e).trans hHK)).some⟩

/-- Determination by the distance spectrum is invariant under graph isomorphism. -/
theorem Iso.isDeterminedByDistSpectrum_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsDeterminedByDistSpectrum G ↔ IsDeterminedByDistSpectrum H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every complete finite simple graph `⊤` is determined by its distance spectrum. -/
theorem isDeterminedByDistSpectrum_top : IsDeterminedByDistSpectrum (⊤ : SimpleGraph V) := by
  intro W _ _ H hH hcos
  let e : V ≃ W := Fintype.equivOfCardEq hcos.card_eq
  have hsum : ∑ p : W × W, (if p.1 = p.2 then (0 : ℝ) else 1) =
      ∑ p : W × W, (H.dist p.1 p.2 : ℝ) ^ 2 := by
    simp only [Fintype.sum_prod_type]
    have htop : ∑ u : W, ∑ v : W, (if u = v then (0 : ℝ) else 1) =
        ∑ u : V, ∑ v : V, ((⊤ : SimpleGraph V).dist u v : ℝ) ^ 2 :=
      (Fintype.sum_equiv e _ _ fun u ↦ Fintype.sum_equiv e _ _ fun v ↦ by
        rw [dist_top]; by_cases huv : u = v <;> simp [huv]).symm
    rw [htop, ← sum_sq_distEigenvalues_eq_sum_sq_dist, ← sum_sq_distEigenvalues_eq_sum_sq_dist]
    exact Fintype.sum_equiv (finCongr hcos.card_eq) _ _ fun i ↦ by
      rw [hcos.distEigenvalues_eq i]; rfl
  have hle (p : W × W) : (if p.1 = p.2 then (0 : ℝ) else 1) ≤ (H.dist p.1 p.2 : ℝ) ^ 2 := by
    by_cases hp : p.1 = p.2
    · simp [hp]
    · have h1 : (1 : ℝ) ≤ H.dist p.1 p.2 := Nat.one_le_cast.mpr (hH.pos_dist_of_ne hp)
      simpa [hp] using (by nlinarith : (1 : ℝ) ≤ (H.dist p.1 p.2 : ℝ) ^ 2)
  have hpt := (Finset.sum_eq_sum_iff_of_le fun p _ ↦ hle p).mp hsum
  have hH_top : H = ⊤ := by
    ext u v; simp only [top_adj]; refine ⟨H.ne_of_adj, fun huv ↦ ?_⟩
    have huv' := hpt (u, v) (Finset.mem_univ _)
    simp only [huv, ↓reduceIte] at huv'
    have h1 : (H.dist u v : ℝ) = 1 := by nlinarith [(Nat.cast_nonneg (H.dist u v) : (0 : ℝ) ≤ _)]
    exact dist_eq_one_iff_adj.mp (Nat.cast_injective (h1.trans Nat.cast_one.symm))
  subst hH_top; exact ⟨Iso.completeGraph e⟩

end DistCospectrality

/-! ### 2. The Second Largest Distance Eigenvalue Threshold -/

section Threshold

/-- The spectral threshold `(17 - √329) / 2 ≈ -0.5692`. -/
noncomputable def secondDistThreshold : ℝ := (17 - Real.sqrt 329) / 2

theorem secondDistThreshold_def : secondDistThreshold = (17 - Real.sqrt 329) / 2 := rfl

/-- Strict lower rational approximation `-0.5692 < (17 - √329) / 2`. -/
theorem lt_secondDistThreshold : (-0.5692 : ℝ) < secondDistThreshold := by
  rw [secondDistThreshold_def]
  linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (329 : ℝ) < 18.1384 ^ 2)]

/-- Strict upper rational approximation `(17 - √329) / 2 < -569 / 1000`. -/
theorem secondDistThreshold_lt : secondDistThreshold < (-569 / 1000 : ℝ) := by
  rw [secondDistThreshold_def]
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (18.138 : ℝ) ^ 2 < 329)]

/-- Comparison `√2 - 2 < (17 - √329) / 2`. -/
theorem sqrt_two_sub_two_lt_secondDistThreshold : Real.sqrt 2 - 2 < secondDistThreshold := by
  linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 1.43 ^ 2),
    lt_secondDistThreshold]

end Threshold

/-! ### 3. Forbidden Subgraphs, Fig. 2 Graphs, and Concrete Distance Formulas -/

section ForbiddenSubgraphs

/-- `H` is a **forbidden subgraph** of `G` when `G` contains no induced copy of `H`. -/
def IsForbiddenSubgraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  IsEmpty (H ↪g G)

theorem isForbiddenSubgraph_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsForbiddenSubgraph G H ↔ IsEmpty (H ↪g G) := Iff.rfl

@[grind =]
theorem isForbiddenSubgraph_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsForbiddenSubgraph G H ↔ IsEmpty (H ↪g G) := Iff.rfl

/-- Forbidden-subgraph freeness is preserved under induced-subgraph embeddings of the host graph. -/
theorem IsForbiddenSubgraph.of_embedding {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (e : G' ↪g G) (h : IsForbiddenSubgraph G H) : IsForbiddenSubgraph G' H :=
  ⟨fun f ↦ h.false (e.comp f)⟩

/-- Forbidden-subgraph freeness is monotone in the forbidden pattern under embeddings. -/
theorem IsForbiddenSubgraph.of_subgraph_embedding {V W W' : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H' ↪g H) (h : IsForbiddenSubgraph G H') :
    IsForbiddenSubgraph G H :=
  ⟨fun f ↦ h.false (f.comp e)⟩

/-- Forbidden-subgraph freeness is preserved under graph isomorphism in the host graph. -/
theorem IsForbiddenSubgraph.of_iso {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (e : G ≃g G') (h : IsForbiddenSubgraph G H) : IsForbiddenSubgraph G' H :=
  h.of_embedding e.symm.toEmbedding

/-- Forbidden-subgraph freeness is invariant under graph isomorphism in the host graph. -/
theorem Iso.isForbiddenSubgraph_iff {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (H : SimpleGraph W) : IsForbiddenSubgraph G H ↔ IsForbiddenSubgraph G' H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private lemma dist_eq_two_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (h1 : G.Adj u w) (h2 : G.Adj w v) : G.dist u v = 2 := by
  have hed : G.edist u v = 2 :=
    edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨w, G.mem_commonNeighbors.mpr ⟨h1, h2.symm⟩⟩⟩
  rw [SimpleGraph.dist, hed]; rfl

private lemma dist_eq_three_of_walk {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hcomm : G.commonNeighbors u v = ∅)
    (h1 : G.Adj u a) (h2 : G.Adj a b) (h3 : G.Adj b v) : G.dist u v = 3 := by
  let hp : G.Walk u v := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))
  have hgt : 2 < G.edist u v := two_lt_edist_iff.mpr ⟨hne, hnadj, hcomm⟩
  have hle : G.edist u v ≤ 3 := (edist_le hp).trans_eq rfl
  rw [← hp.reachable.coe_dist_eq_edist] at hgt hle
  exact le_antisymm (Nat.cast_le.mp hle) (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))

private lemma dist_eq_if_diam_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (u v : Fin n) : G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; simp
  · exact dist_eq_one_iff_adj.mpr hadj
  · obtain ⟨w, h1, h2'⟩ := h2 u v huv hadj; exact dist_eq_two_of_ne_of_not_adj huv hadj h1 h2'

private lemma dist_eq_if_diam_three {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Fin n → Fin n → Prop) [DecidableRel P]
    (h2 : ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → ¬ P u v → ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (h3 : ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → P u v →
      (∀ w : Fin n, ¬ (G.Adj u w ∧ G.Adj w v)) ∧
      ∃ a b : Fin n, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v)
    (u v : Fin n) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else if P u v then 3 else 2 := by
  split_ifs with huv hadj hP
  · subst huv; simp
  · exact dist_eq_one_iff_adj.mpr hadj
  · obtain ⟨hno, a, b, h1, h2', h3'⟩ := h3 u v huv hadj hP
    have hcomm : G.commonNeighbors u v = ∅ := by
      ext w; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨ha, hb⟩ ↦ hno w ⟨ha, hb.symm⟩
    exact dist_eq_three_of_walk huv hadj hcomm h1 h2' h3'
  · obtain ⟨w, h1, h2'⟩ := h2 u v huv hadj hP; exact dist_eq_two_of_ne_of_not_adj huv hadj h1 h2'

/-- The `4`-vertex diamond graph `H₁` on `Fin 4` (`K₄` minus edge `0 ~ 2`). -/
def graphH1 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem graphH1_def :
    graphH1.Adj = fun (u v : Fin 4) ↦ u ≠ v ∧ ¬ (u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0) := rfl

@[simp, grind =] theorem graphH1_adj {u v : Fin 4} :
    graphH1.Adj u v ↔ u ≠ v ∧ ¬ (u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0) := Iff.rfl

/-- Decidability of adjacency in `Papers.arxiv_1504_04225.graphH1`. -/
instance instDecidableRelGraphH1Adj : DecidableRel graphH1.Adj := fun _ _ ↦
  decidable_of_iff' _ graphH1_adj

/-- `Papers.arxiv_1504_04225.graphH1` is connected. -/
theorem connected_graphH1 : graphH1.Connected where
  preconnected u v := by
    have hreach (x : Fin 4) : graphH1.Reachable 1 x := by
      fin_cases x <;>
        first | exact Reachable.rfl | exact (by decide : graphH1.Adj 1 _).reachable
    exact (hreach u).symm.trans (hreach v)
  nonempty := ⟨0⟩

/-- Exact all-pairs distance formula for `Papers.arxiv_1504_04225.graphH1`. -/
theorem dist_graphH1_eq (u v : Fin 4) :
    graphH1.dist u v =
      if u = v then 0 else if u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0 then 2 else 1 := by
  rw [dist_eq_if_diam_two graphH1 (by decide) u v]; fin_cases u <;> fin_cases v <;> decide

/-- The graph `H₂` on `Fin 5`: `pathGraph 4` on `0..3` with `4` adjacent solely to `1`. -/
def graphH2 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u = 1 ∧ v = 4 ∨ u = 4 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem graphH2_def :
    graphH2.Adj = fun (u v : Fin 5) ↦
      (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (u = 1 ∧ v = 4 ∨ u = 4 ∧ v = 1) := rfl

@[simp, grind =] theorem graphH2_adj {u v : Fin 5} :
    graphH2.Adj u v ↔
      (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (u = 1 ∧ v = 4 ∨ u = 4 ∧ v = 1) := Iff.rfl

/-- Decidability of adjacency in `Papers.arxiv_1504_04225.graphH2`. -/
instance instDecidableRelGraphH2Adj : DecidableRel graphH2.Adj := fun _ _ ↦
  decidable_of_iff' _ graphH2_adj

private lemma connected_fin5_of_adj {G : SimpleGraph (Fin 5)}
    (h : ∀ x : Fin 5, x = 1 ∨ G.Adj 1 x ∨ (x = 3 ∧ G.Adj 1 2 ∧ G.Adj 2 3)) : G.Connected where
  preconnected u v := by
    have hreach (x : Fin 5) : G.Reachable 1 x := by
      rcases h x with rfl | hx | ⟨rfl, h12, h23⟩
      · exact Reachable.rfl
      · exact hx.reachable
      · exact h12.reachable.trans h23.reachable
    exact (hreach u).symm.trans (hreach v)
  nonempty := ⟨0⟩

/-- `Papers.arxiv_1504_04225.graphH2` is connected. -/
theorem connected_graphH2 : graphH2.Connected := connected_fin5_of_adj (by decide)

/-- Exact all-pairs distance formula for `Papers.arxiv_1504_04225.graphH2`. -/
theorem dist_graphH2_eq (u v : Fin 5) :
    graphH2.dist u v =
      if u = v then 0
      else if graphH2.Adj u v then 1
      else if (u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 4 ∨ u = 4 ∧ v = 3) then 3
      else 2 :=
  dist_eq_if_diam_three graphH2
    (fun a b ↦ (a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 4 ∨ a = 4 ∧ b = 3))
    (by decide) (by decide) u v

/-- The graph `H₃` on `Fin 5`: `pathGraph 4` on `0..3` with `4` adjacent to `0` and `1`. -/
def graphH3 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      ((u = 0 ∨ u = 1) ∧ v = 4 ∨ u = 4 ∧ (v = 0 ∨ v = 1))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem graphH3_def :
    graphH3.Adj = fun (u v : Fin 5) ↦
      (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        ((u = 0 ∨ u = 1) ∧ v = 4 ∨ u = 4 ∧ (v = 0 ∨ v = 1)) := rfl

@[simp, grind =] theorem graphH3_adj {u v : Fin 5} :
    graphH3.Adj u v ↔
      (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        ((u = 0 ∨ u = 1) ∧ v = 4 ∨ u = 4 ∧ (v = 0 ∨ v = 1)) := Iff.rfl

/-- Decidability of adjacency in `Papers.arxiv_1504_04225.graphH3`. -/
instance instDecidableRelGraphH3Adj : DecidableRel graphH3.Adj := fun _ _ ↦
  decidable_of_iff' _ graphH3_adj

/-- `Papers.arxiv_1504_04225.graphH3` is connected. -/
theorem connected_graphH3 : graphH3.Connected := connected_fin5_of_adj (by decide)

/-- Exact all-pairs distance formula for `Papers.arxiv_1504_04225.graphH3`. -/
theorem dist_graphH3_eq (u v : Fin 5) :
    graphH3.dist u v =
      if u = v then 0
      else if graphH3.Adj u v then 1
      else if (u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 4 ∨ u = 4 ∧ v = 3) then 3
      else 2 :=
  dist_eq_if_diam_three graphH3
    (fun a b ↦ (a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 4 ∨ a = 4 ∧ b = 3))
    (by decide) (by decide) u v

/-- Exact all-pairs distance formula for `cycleGraph 4`. -/
theorem dist_cycleGraph_four_eq (u v : Fin 4) :
    (cycleGraph 4).dist u v = if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 :=
  dist_eq_if_diam_two (cycleGraph 4) (by decide) u v

/-- Exact all-pairs distance formula for `cycleGraph 5`. -/
theorem dist_cycleGraph_five_eq (u v : Fin 5) :
    (cycleGraph 5).dist u v = if u = v then 0 else if (cycleGraph 5).Adj u v then 1 else 2 :=
  dist_eq_if_diam_two (cycleGraph 5) (by decide) u v

private lemma pathGraph_natAbs_le_length {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih => rw [pathGraph_adj] at hadj; rw [Walk.length_cons]; omega

private lemma exists_walk_pathGraph_le {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val ≤ v.val → v.val - u.val = d →
      ∃ w : (pathGraph n).Walk u v, w.length = d
  | 0, u, v, _, _ => by obtain rfl : u = v := Fin.ext (by omega); exact ⟨.nil, rfl⟩
  | d + 1, u, v, _, _ => by
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    obtain ⟨w', hw'⟩ := exists_walk_pathGraph_le d u' v
      (by dsimp [u']; omega) (by dsimp [u']; omega)
    exact ⟨.cons (pathGraph_adj.mpr (Or.inl rfl)) w', by simp [hw']⟩

/-- Exact all-pairs distance formula for `pathGraph 5`. -/
theorem dist_pathGraph_five_eq (u v : Fin 5) :
    (pathGraph 5).dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  refine le_antisymm ?_ ?_
  · rcases le_total u.val v.val with huv | hvu
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_le (v.val - u.val) u v huv rfl
      refine (dist_le w).trans_eq ?_; rw [hw]; omega
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_le (u.val - v.val) v u hvu rfl
      rw [dist_comm]; refine (dist_le w).trans_eq ?_; rw [hw]; omega
  · obtain ⟨w, hw⟩ := (connected_pathGraph_add_one 4).exists_walk_length_eq_dist u v
    exact (pathGraph_natAbs_le_length w).trans_eq hw

/-- Exact all-pairs distance formula on `starGraph r` over `Fin n`. -/
theorem dist_starGraph_fin_eq {n : ℕ} (r u v : Fin n) :
    (starGraph r).dist u v = if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  split_ifs with huv hr
  · subst huv; simp
  · exact dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨huv, hr⟩)
  · push Not at hr
    exact dist_eq_two_of_ne_of_not_adj huv (by simp [starGraph_adj, hr.1, hr.2])
      (starGraph_center_adj' hr.1.symm) (starGraph_center_adj hr.2.symm)

/-- Exact all-pairs distance formula for `K_{1,6}` (`starGraph (0 : Fin 7)`). -/
theorem dist_starGraph_fin_seven (u v : Fin 7) :
    (starGraph (0 : Fin 7)).dist u v = if u = v then 0 else if u = 0 ∨ v = 0 then 1 else 2 :=
  dist_starGraph_fin_eq 0 u v

end ForbiddenSubgraphs

/-! ### 4. The Clique-Pendant Family $K_s^t$ -/

section CliquePendant

private lemma degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree,
    show G.neighborFinset v = Finset.univ.filter (G.Adj v) from by
      ext w; simp [mem_neighborFinset],
    Finset.card_filter]

/-- The graph `K_s^t` on `Fin s ⊕ Fin t` (for `t ≤ s`), obtained from the complete graph on
`Fin s` by attaching one pendant edge from each `inr j` to `inl (Fin.castLE ht j)`. -/
def cliquePendantGraph (s t : ℕ) (ht : t ≤ s) : SimpleGraph (Fin s ⊕ Fin t) where
  Adj
  | .inl i₁, .inl i₂ => i₁ ≠ i₂
  | .inl i, .inr j => i = Fin.castLE ht j
  | .inr j, .inl i => i = Fin.castLE ht j
  | .inr _, .inr _ => False
  symm := ⟨by rintro (i₁ | j₁) (i₂ | j₂) h <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (i | j) h <;> simp_all⟩

/-- Decidability of adjacency in `Papers.arxiv_1504_04225.cliquePendantGraph`. -/
instance instDecidableRelCliquePendantGraphAdj (s t : ℕ) (ht : t ≤ s) :
    DecidableRel (cliquePendantGraph s t ht).Adj
  | .inl i₁, .inl i₂ => inferInstanceAs (Decidable (i₁ ≠ i₂))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = Fin.castLE ht j))
  | .inr j, .inl i => inferInstanceAs (Decidable (i = Fin.castLE ht j))
  | .inr _, .inr _ => isFalse id

theorem cliquePendantGraph_def (s t : ℕ) (ht : t ≤ s) :
    (cliquePendantGraph s t ht).Adj = fun
      | .inl i₁, .inl i₂ => i₁ ≠ i₂
      | .inl i, .inr j => i = Fin.castLE ht j
      | .inr j, .inl i => i = Fin.castLE ht j
      | .inr _, .inr _ => False := rfl

@[simp, grind =] theorem cliquePendantGraph_adj_inl_inl {s t : ℕ} (ht : t ≤ s) (i₁ i₂ : Fin s) :
    (cliquePendantGraph s t ht).Adj (.inl i₁) (.inl i₂) ↔ i₁ ≠ i₂ := Iff.rfl

@[simp, grind =] theorem cliquePendantGraph_adj_inl_inr {s t : ℕ} (ht : t ≤ s) (i : Fin s)
    (j : Fin t) : (cliquePendantGraph s t ht).Adj (.inl i) (.inr j) ↔ i = Fin.castLE ht j := Iff.rfl

@[simp, grind =] theorem cliquePendantGraph_adj_inr_inl {s t : ℕ} (ht : t ≤ s) (j : Fin t)
    (i : Fin s) : (cliquePendantGraph s t ht).Adj (.inr j) (.inl i) ↔ i = Fin.castLE ht j := Iff.rfl

@[simp] theorem cliquePendantGraph_adj_inr_inr {s t : ℕ} (ht : t ≤ s) (j₁ j₂ : Fin t) :
    ¬ (cliquePendantGraph s t ht).Adj (.inr j₁) (.inr j₂) := id

/-- `cliquePendantGraph s t ht` is connected whenever `1 ≤ s`. -/
theorem connected_cliquePendantGraph {s t : ℕ} (ht : t ≤ s) (hs : 1 ≤ s) :
    (cliquePendantGraph s t ht).Connected where
  preconnected u v := by
    let r : Fin s := ⟨0, hs⟩
    have hcl (i : Fin s) : (cliquePendantGraph s t ht).Reachable (.inl r) (.inl i) := by
      by_cases hi : r = i
      · subst hi; exact Reachable.rfl
      · exact ((cliquePendantGraph_adj_inl_inl ht r i).mpr hi).reachable
    have hreach : ∀ x : Fin s ⊕ Fin t, (cliquePendantGraph s t ht).Reachable (.inl r) x
      | .inl i => hcl i
      | .inr j => (hcl _).trans ((cliquePendantGraph_adj_inl_inr ht _ j).mpr rfl).reachable
    exact (hreach u).symm.trans (hreach v)
  nonempty := ⟨.inl ⟨0, hs⟩⟩

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.add_sub_cancel]
    rcases k with _ | m <;> [simp; (rw [Nat.add_sub_cancel]; ring)]

private lemma sum_ne_ite_fin (n : ℕ) :
    (∑ i₁ : Fin n, ∑ i₂ : Fin n, if i₁ ≠ i₂ then 1 else 0) = n * (n - 1) := by
  have hrow (i : Fin n) : (∑ i₂ : Fin n, if i ≠ i₂ then 1 else 0) = n - 1 := by
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun i₂ : Fin n ↦ i ≠ i₂) = Finset.univ.erase i from by
        ext x; simp [ne_comm],
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Twice the number of edges of `cliquePendantGraph s t ht` equals `s * (s - 1) + 2 * t`. -/
theorem two_mul_card_edgeFinset_cliquePendantGraph (s t : ℕ) (ht : t ≤ s) :
    2 * (cliquePendantGraph s t ht).edgeFinset.card = s * (s - 1) + 2 * t := by
  rw [← (cliquePendantGraph s t ht).sum_degrees_eq_twice_card_edges]
  simp_rw [degree_eq_sum_ite, Fintype.sum_sum_type, cliquePendantGraph_adj_inl_inl,
    cliquePendantGraph_adj_inl_inr, cliquePendantGraph_adj_inr_inl]
  have h12 : (∑ i : Fin s, ∑ j : Fin t, if i = Fin.castLE ht j then 1 else 0) = t := by
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
  have h21 : (∑ j : Fin t, ∑ i : Fin s, if i = Fin.castLE ht j then 1 else 0) = t := by
    simp [Finset.sum_ite_eq']
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ne_ite_fin s, h12, h21]
  simp [cliquePendantGraph_adj_inr_inr]; ring

/-- The number of edges of `cliquePendantGraph s t ht` is `s.choose 2 + t`. -/
theorem card_edgeFinset_cliquePendantGraph (s t : ℕ) (ht : t ≤ s) :
    (cliquePendantGraph s t ht).edgeFinset.card = s.choose 2 + t := by
  have h2 := two_mul_card_edgeFinset_cliquePendantGraph s t ht
  have hch := two_mul_choose_two s; omega

/-- Exact distance between two clique vertices in `cliquePendantGraph s t ht`. -/
theorem dist_cliquePendantGraph_inl_inl {s t : ℕ} (ht : t ≤ s) (i₁ i₂ : Fin s) :
    (cliquePendantGraph s t ht).dist (.inl i₁) (.inl i₂) = if i₁ = i₂ then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · exact dist_eq_one_iff_adj.mpr ((cliquePendantGraph_adj_inl_inl ht i₁ i₂).mpr h)

/-- Exact distance between a clique vertex and a pendant vertex in `cliquePendantGraph s t ht`. -/
theorem dist_cliquePendantGraph_inl_inr {s t : ℕ} (ht : t ≤ s) (i : Fin s) (j : Fin t) :
    (cliquePendantGraph s t ht).dist (.inl i) (.inr j) =
      if i = Fin.castLE ht j then 1 else 2 := by
  split_ifs with h
  · exact dist_eq_one_iff_adj.mpr ((cliquePendantGraph_adj_inl_inr ht i j).mpr h)
  · exact dist_eq_two_of_ne_of_not_adj (by simp) (by simpa [cliquePendantGraph_adj_inl_inr] using h)
      ((cliquePendantGraph_adj_inl_inl ht i _).mpr h)
      ((cliquePendantGraph_adj_inl_inr ht _ j).mpr rfl)

/-- Exact distance between a pendant vertex and a clique vertex in `cliquePendantGraph s t ht`. -/
theorem dist_cliquePendantGraph_inr_inl {s t : ℕ} (ht : t ≤ s) (j : Fin t) (i : Fin s) :
    (cliquePendantGraph s t ht).dist (.inr j) (.inl i) =
      if i = Fin.castLE ht j then 1 else 2 := by
  rw [dist_comm]; exact dist_cliquePendantGraph_inl_inr ht i j

/-- Exact distance between two pendant vertices in `cliquePendantGraph s t ht`. -/
theorem dist_cliquePendantGraph_inr_inr {s t : ℕ} (ht : t ≤ s) (j₁ j₂ : Fin t) :
    (cliquePendantGraph s t ht).dist (.inr j₁) (.inr j₂) = if j₁ = j₂ then 0 else 3 := by
  split_ifs with h
  · subst h; simp
  · have hne : Fin.castLE ht j₁ ≠ Fin.castLE ht j₂ := fun e ↦ h (Fin.castLE_injective ht e)
    have hcomm : (cliquePendantGraph s t ht).commonNeighbors (.inr j₁) (.inr j₂) = ∅ := by
      ext (i | k) <;> simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false,
        cliquePendantGraph_adj_inr_inl, cliquePendantGraph_adj_inr_inr, not_and]
      · exact fun h1 h2 ↦ hne (h1.symm.trans h2)
      · exact False.elim
    exact dist_eq_three_of_walk (by simpa using h) (cliquePendantGraph_adj_inr_inr ht j₁ j₂) hcomm
      ((cliquePendantGraph_adj_inr_inl ht j₁ _).mpr rfl)
      ((cliquePendantGraph_adj_inl_inl ht _ _).mpr hne)
      ((cliquePendantGraph_adj_inl_inr ht _ j₂).mpr rfl)

/-- `G` belongs to $\mathbb{K}_s^t$ if `G ≃g cliquePendantGraph s t ht` for some `2 ≤ t ≤ s`. -/
def InCliquePendantFamily {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (s t : ℕ) (ht : t ≤ s), 2 ≤ t ∧ Nonempty (G ≃g cliquePendantGraph s t ht)

@[grind =]
theorem inCliquePendantFamily_iff {V : Type*} (G : SimpleGraph V) :
    InCliquePendantFamily G ↔
      ∃ (s t : ℕ) (ht : t ≤ s), 2 ≤ t ∧ Nonempty (G ≃g cliquePendantGraph s t ht) := Iff.rfl

/-- Membership in `Papers.arxiv_1504_04225.InCliquePendantFamily` is preserved under graph
isomorphism. -/
theorem InCliquePendantFamily.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : InCliquePendantFamily G) : InCliquePendantFamily H := by
  rcases h with ⟨s, t, ht, ht2, ⟨iso⟩⟩; exact ⟨s, t, ht, ht2, ⟨e.symm.trans iso⟩⟩

/-- Membership in `Papers.arxiv_1504_04225.InCliquePendantFamily` is invariant under graph
isomorphism. -/
theorem Iso.inCliquePendantFamily_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InCliquePendantFamily G ↔ InCliquePendantFamily H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end CliquePendant

/-! ### 5. The Cone-of-Cliques Family $K_n^{n_1,\ldots,n_k}$ -/

section ConeCliques

/-- The graph `K_n^{n_1,\ldots,n_k}` on `Option (Σ i : Fin k, Fin (ns i))`, obtained by joining
a universal apex `none` to the disjoint union of `k` complete graphs of orders `ns i`. -/
def coneCliquesGraph {k : ℕ} (ns : Fin k → ℕ) :
    SimpleGraph (Option (Σ i : Fin k, Fin (ns i))) where
  Adj
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some p, some q => p ≠ q ∧ p.1 = q.1
  symm := ⟨by rintro (_ | p) (_ | q) h <;> simp_all [eq_comm]⟩
  loopless := ⟨by rintro (_ | p) h <;> simp_all⟩

/-- Decidability of adjacency in `Papers.arxiv_1504_04225.coneCliquesGraph`. -/
instance instDecidableRelConeCliquesGraphAdj {k : ℕ} (ns : Fin k → ℕ) :
    DecidableRel (coneCliquesGraph ns).Adj
  | none, none => isFalse id
  | none, some _ => isTrue trivial
  | some _, none => isTrue trivial
  | some p, some q => inferInstanceAs (Decidable (p ≠ q ∧ p.1 = q.1))

theorem coneCliquesGraph_def {k : ℕ} (ns : Fin k → ℕ) :
    (coneCliquesGraph ns).Adj = fun
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some p, some q => p ≠ q ∧ p.1 = q.1 := rfl

/-- The universal apex `none` of `coneCliquesGraph ns` is not adjacent to itself. -/
theorem coneCliquesGraph_adj_none_none {k : ℕ} (ns : Fin k → ℕ) :
    ¬ (coneCliquesGraph ns).Adj none none := id

@[simp] theorem coneCliquesGraph_adj_none_some {k : ℕ} (ns : Fin k → ℕ)
    (p : Σ i : Fin k, Fin (ns i)) : (coneCliquesGraph ns).Adj none (some p) := trivial

@[simp] theorem coneCliquesGraph_adj_some_none {k : ℕ} (ns : Fin k → ℕ)
    (p : Σ i : Fin k, Fin (ns i)) : (coneCliquesGraph ns).Adj (some p) none := trivial

@[simp, grind =] theorem coneCliquesGraph_adj_some_some {k : ℕ} (ns : Fin k → ℕ)
    (p q : Σ i : Fin k, Fin (ns i)) :
    (coneCliquesGraph ns).Adj (some p) (some q) ↔ p ≠ q ∧ p.1 = q.1 := Iff.rfl

/-- Two vertices in the same clique part of `coneCliquesGraph ns` are adjacent iff distinct. -/
theorem coneCliquesGraph_adj_some_mk_same {k : ℕ} (ns : Fin k → ℕ) {i : Fin k}
    (a b : Fin (ns i)) : (coneCliquesGraph ns).Adj (some ⟨i, a⟩) (some ⟨i, b⟩) ↔ a ≠ b := by
  simp [coneCliquesGraph_adj_some_some]

/-- Vertices in distinct clique parts of `coneCliquesGraph ns` are not adjacent. -/
theorem coneCliquesGraph_adj_some_mk_of_ne {k : ℕ} (ns : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j)
    (a : Fin (ns i)) (b : Fin (ns j)) :
    ¬ (coneCliquesGraph ns).Adj (some ⟨i, a⟩) (some ⟨j, b⟩) := by
  simp [coneCliquesGraph_adj_some_some, hij]

/-- Every `coneCliquesGraph ns` is connected. -/
theorem connected_coneCliquesGraph {k : ℕ} (ns : Fin k → ℕ) : (coneCliquesGraph ns).Connected :=
  Connected.of_isUniversal (v := none) fun w hw ↦ by
    cases w with | none => exact (hw rfl).elim | some _ => trivial

/-- Twice the number of edges of `coneCliquesGraph ns` equals `∑ i, ns i * (ns i + 1)`. -/
theorem two_mul_card_edgeFinset_coneCliquesGraph {k : ℕ} (ns : Fin k → ℕ) :
    2 * (coneCliquesGraph ns).edgeFinset.card = ∑ i : Fin k, ns i * (ns i + 1) := by
  rw [← (coneCliquesGraph ns).sum_degrees_eq_twice_card_edges]
  simp_rw [degree_eq_sum_ite, Fintype.sum_option]
  have h00 : (if (coneCliquesGraph ns).Adj none none then 1 else 0) = 0 := by simp
  have h01 : (∑ p : Σ i : Fin k, Fin (ns i),
      if (coneCliquesGraph ns).Adj none (some p) then 1 else 0) = ∑ i : Fin k, ns i := by simp
  have h10 : (∑ p : Σ i : Fin k, Fin (ns i),
      if (coneCliquesGraph ns).Adj (some p) none then 1 else 0) = ∑ i : Fin k, ns i := by simp
  have h11 : (∑ p : Σ i : Fin k, Fin (ns i), ∑ q : Σ i : Fin k, Fin (ns i),
      if (coneCliquesGraph ns).Adj (some p) (some q) then 1 else 0) =
        ∑ i : Fin k, ns i * (ns i - 1) := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow (a : Fin (ns i)) : (∑ q : Σ j : Fin k, Fin (ns j),
        if (coneCliquesGraph ns).Adj (some ⟨i, a⟩) (some q) then 1 else 0) =
          ∑ b : Fin (ns i), if a ≠ b then 1 else 0 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [coneCliquesGraph_adj_some_mk_of_ne ns hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hrow]; exact sum_ne_ite_fin (ns i)
  rw [h00, h01, zero_add, Finset.sum_add_distrib, h10, h11, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases ns i with _ | m <;> [simp; (rw [Nat.add_sub_cancel]; ring)]

/-- The number of edges of `coneCliquesGraph ns` equals `∑ i : Fin k, (ns i + 1).choose 2`. -/
theorem card_edgeFinset_coneCliquesGraph {k : ℕ} (ns : Fin k → ℕ) :
    (coneCliquesGraph ns).edgeFinset.card = ∑ i : Fin k, (ns i + 1).choose 2 := by
  have h2 := two_mul_card_edgeFinset_coneCliquesGraph ns
  have hsum : ∑ i : Fin k, ns i * (ns i + 1) = 2 * ∑ i : Fin k, (ns i + 1).choose 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [two_mul_choose_two, Nat.add_sub_cancel, mul_comm]
  omega

/-- Distance from the apex `none` to itself in `coneCliquesGraph ns` is `0`. -/
theorem dist_coneCliquesGraph_none_none {k : ℕ} (ns : Fin k → ℕ) :
    (coneCliquesGraph ns).dist none none = 0 := dist_self

@[simp] theorem dist_coneCliquesGraph_none_some {k : ℕ} (ns : Fin k → ℕ)
    (p : Σ i : Fin k, Fin (ns i)) : (coneCliquesGraph ns).dist none (some p) = 1 :=
  dist_eq_one_iff_adj.mpr (coneCliquesGraph_adj_none_some ns p)

@[simp] theorem dist_coneCliquesGraph_some_none {k : ℕ} (ns : Fin k → ℕ)
    (p : Σ i : Fin k, Fin (ns i)) : (coneCliquesGraph ns).dist (some p) none = 1 :=
  dist_eq_one_iff_adj.mpr (coneCliquesGraph_adj_some_none ns p)

/-- Exact distance between two clique vertices in `coneCliquesGraph ns`. -/
theorem dist_coneCliquesGraph_some_some {k : ℕ} (ns : Fin k → ℕ)
    (p q : Σ i : Fin k, Fin (ns i)) :
    (coneCliquesGraph ns).dist (some p) (some q) =
      if p = q then 0 else if p.1 = q.1 then 1 else 2 := by
  split_ifs with hpq hpart
  · subst hpq; simp
  · exact dist_eq_one_iff_adj.mpr ((coneCliquesGraph_adj_some_some ns p q).mpr ⟨hpq, hpart⟩)
  · exact dist_eq_two_of_ne_of_not_adj (by simpa using hpq)
      (by simpa [coneCliquesGraph_adj_some_some] using fun _ ↦ hpart)
      (coneCliquesGraph_adj_some_none ns p) (coneCliquesGraph_adj_none_some ns q)

/-- `G` belongs to $\mathbb{K}_n^{n_1,\ldots,n_k}$ if `G ≃g coneCliquesGraph ns` for some
`2 ≤ k` and `ns : Fin k → ℕ` with every `1 ≤ ns i`. -/
def InConeCliquesFamily {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (ns : Fin k → ℕ), 2 ≤ k ∧ (∀ i, 1 ≤ ns i) ∧ Nonempty (G ≃g coneCliquesGraph ns)

@[grind =]
theorem inConeCliquesFamily_iff {V : Type*} (G : SimpleGraph V) :
    InConeCliquesFamily G ↔
      ∃ (k : ℕ) (ns : Fin k → ℕ), 2 ≤ k ∧ (∀ i, 1 ≤ ns i) ∧ Nonempty (G ≃g coneCliquesGraph ns) :=
  Iff.rfl

/-- Membership in `Papers.arxiv_1504_04225.InConeCliquesFamily` is preserved under graph
isomorphism. -/
theorem InConeCliquesFamily.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : InConeCliquesFamily G) : InConeCliquesFamily H := by
  rcases h with ⟨k, ns, hk, hns, ⟨iso⟩⟩; exact ⟨k, ns, hk, hns, ⟨e.symm.trans iso⟩⟩

/-- Membership in `Papers.arxiv_1504_04225.InConeCliquesFamily` is invariant under graph
isomorphism. -/
theorem Iso.inConeCliquesFamily_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InConeCliquesFamily G ↔ InConeCliquesFamily H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private lemma sigma_mk_eq_of_fst_eq {α : Type*} {β : α → Type*} {i j : α} (hij : i = j)
    {a : β i} {b : β j} (h : ∀ eq : i = j, eq ▸ a = b) : (⟨i, a⟩ : Σ x, β x) = ⟨j, b⟩ := by
  subst hij; simp [h rfl]

private lemma sigma_equiv_subtype_eq {V : Type*} {k : ℕ} {C : Fin k → Set V} {ns : Fin k → ℕ}
    (eC : ∀ i : Fin k, C i ≃ Fin (ns i)) {i j : Fin k} (hij : i = j)
    {x : V} (hx1 : x ∈ C i) (hx2 : x ∈ C j) :
    (⟨i, eC i ⟨x, hx1⟩⟩ : Σ r, Fin (ns r)) = ⟨j, eC j ⟨x, hx2⟩⟩ := by subst hij; rfl

/-- Structural characterization of `Papers.arxiv_1504_04225.InConeCliquesFamily` on finite vertex
types. -/
theorem inConeCliquesFamily_iff_exists_universal_disjoint_cliques
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    InConeCliquesFamily G ↔
      ∃ (v : V) (k : ℕ) (C : Fin k → Set V),
        2 ≤ k ∧ G.IsUniversal v ∧ (∀ i, (C i).Nonempty) ∧ (∀ i, v ∉ C i) ∧
        (∀ w : V, w ≠ v → ∃ i, w ∈ C i) ∧ Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
        (∀ i, G.IsClique (C i)) ∧ (∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y) := by
  classical
  constructor
  · rintro ⟨k, ns, hk, hns, ⟨e⟩⟩
    refine ⟨e.symm none, k, fun i ↦ {w : V | ∃ a : Fin (ns i), e w = some ⟨i, a⟩},
      hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw; cases hq : e w with
      | none => exact (hw (e.injective (by simp [hq]))).elim
      | some q =>
        rw [← e.map_rel_iff, e.apply_symm_apply, hq]; exact coneCliquesGraph_adj_none_some ns q
    · exact fun i ↦ ⟨e.symm (some ⟨i, ⟨0, hns i⟩⟩), ⟨⟨0, hns i⟩, e.apply_symm_apply _⟩⟩
    · rintro i ⟨a, ha⟩; simp at ha
    · intro w hw; cases hq : e w with
      | none => exact (hw (e.injective (by simp [hq]))).elim
      | some q => exact ⟨q.1, q.2, hq⟩
    · intro i j hij; rw [Set.disjoint_left]; rintro w ⟨a, ha⟩ ⟨b, hb⟩
      rw [ha, Option.some.injEq] at hb; exact hij (Sigma.mk.inj_iff.mp hb).1
    · rintro i x ⟨a, ha⟩ y ⟨b, hb⟩ hxy
      rw [← e.map_rel_iff, ha, hb, coneCliquesGraph_adj_some_mk_same]
      exact fun hab ↦ hxy (e.injective (by rw [ha, hb, hab]))
    · rintro i j hij x ⟨a, ha⟩ y ⟨b, hb⟩ hadj
      rw [← e.map_rel_iff, ha, hb] at hadj; exact coneCliquesGraph_adj_some_mk_of_ne ns hij a b hadj
  · rintro ⟨v, k, C, hk, huniv, hne, hvmem, hcov, hdisj, hcl, hnoedge⟩
    have hfin : ∀ i : Fin k, Fintype (C i) := fun i ↦ Fintype.ofFinite (C i)
    let ns : Fin k → ℕ := fun i ↦ Fintype.card (C i)
    let eC : ∀ i : Fin k, C i ≃ Fin (ns i) := fun i ↦ Fintype.equivFin (C i)
    have hns (i : Fin k) : 1 ≤ ns i := Fintype.card_pos_iff.mpr (let ⟨x, hx⟩ := hne i; ⟨⟨x, hx⟩⟩)
    have huniq (w : V) (hw : w ≠ v) : ∃! i : Fin k, w ∈ C i := let ⟨i, hi⟩ := hcov w hw
      ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ (Set.disjoint_left.mp (hdisj hji)) hj hi⟩
    let toFun (w : V) : Option (Σ i : Fin k, Fin (ns i)) :=
      if hw : w = v then none else some ⟨(hcov w hw).choose, eC _ ⟨w, (hcov w hw).choose_spec⟩⟩
    let invFun : Option (Σ i : Fin k, Fin (ns i)) → V
      | none => v | some ⟨i, a⟩ => ((eC i).symm a).1
    have hleft (w : V) : invFun (toFun w) = w := by by_cases hw : w = v <;> simp [toFun, invFun, hw]
    have hright : ∀ q : Option (Σ i : Fin k, Fin (ns i)), toFun (invFun q) = q := by
      rintro (_ | ⟨i, a⟩)
      · simp [toFun, invFun]
      · have hx : ((eC i).symm a).1 ∈ C i := ((eC i).symm a).2
        have hnv : ((eC i).symm a).1 ≠ v := fun h0 ↦ hvmem i (h0 ▸ hx)
        have hi_eq := (huniq _ hnv).unique (hcov _ hnv).choose_spec hx
        simp only [invFun, toFun]; rw [dite_eq_right_of_eq_false (eq_false hnv)]
        exact congrArg some
          ((sigma_equiv_subtype_eq eC hi_eq (hcov _ hnv).choose_spec hx).trans (by simp))
    let eqv : V ≃ Option (Σ i : Fin k, Fin (ns i)) := ⟨toFun, invFun, hleft, hright⟩
    have hadj_iff (x y : V) : (coneCliquesGraph ns).Adj (eqv x) (eqv y) ↔ G.Adj x y := by
      by_cases hx : x = v <;> by_cases hy : y = v
      · simp [eqv, toFun, hx, hy]
      · simp [eqv, toFun, hx, hy, huniv (Ne.symm hy)]
      · simp [eqv, toFun, hx, hy, (huniv (Ne.symm hx)).symm]
      · have hx' : eqv x = some ⟨(hcov x hx).choose, eC _ ⟨x, (hcov x hx).choose_spec⟩⟩ := by
          simp [eqv, toFun, hx]
        have hy' : eqv y = some ⟨(hcov y hy).choose, eC _ ⟨y, (hcov y hy).choose_spec⟩⟩ := by
          simp [eqv, toFun, hy]
        rw [hx', hy', coneCliquesGraph_adj_some_some]
        set ix := (hcov x hx).choose; set iy := (hcov y hy).choose
        have hxC : x ∈ C ix := (hcov x hx).choose_spec
        have hyC : y ∈ C iy := (hcov y hy).choose_spec
        by_cases hij : ix = iy
        · refine ⟨fun ⟨hne, _⟩ ↦ hcl ix hxC (hij ▸ hyC) fun h0 ↦ hne (sigma_mk_eq_of_fst_eq hij
              fun eq ↦ by subst h0; cases eq; rfl),
            fun hadj ↦ ⟨fun h0 ↦ hadj.ne (eqv.injective (by rw [hx', hy', h0])), hij⟩⟩
        · exact ⟨fun h0 ↦ (hij h0.2).elim, fun hadj ↦ (hnoedge ix iy hij x hxC y hyC hadj).elim⟩
    exact ⟨k, ns, hk, hns, ⟨{ toEquiv := eqv, map_rel_iff' := hadj_iff _ _ }⟩⟩

end ConeCliques

end Papers.arxiv_1504_04225
