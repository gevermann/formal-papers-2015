module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Topology.Compactness.Paracompact
public import Papers.arxiv_1507_02950.HemicompactLemmas

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Continuous Selection, Compact Invariant Hulls, and Condition $\alpha$ (Lemmas 3.5–3.7)

This module formalizes the repaired statements and counterexamples for Lemma 3.5 (Michael's
selection theorem) and Lemma 3.6 (compact convex invariant hulls for condensing operators), together
with Lemma 3.7 (Condition $\alpha$ implies Condition (*)), from Monica Patriche, *Random fixed
point theorems for lower semicontinuous condensing random operators* (`arXiv:1507.02950v1`).

## Main declarations

- `Papers.arxiv_1507_02950.exists_continuous_selection_of_t2_paracompact`: repaired Michael
  selection theorem under Hausdorff paracompactness, with counterexample
  `Papers.arxiv_1507_02950.exists_t1_paracompact_lsc_no_continuous_selection` on $\mathbb{N}$
  with the cofinite topology.
- `Papers.arxiv_1507_02950.exists_compact_convex_invariant_of_condensing`: repaired existence of
  a nonempty compact convex invariant subset for condensing self-maps on closed convex subsets of
  Banach spaces, with counterexample
  `Papers.arxiv_1507_02950.exists_incomplete_normed_condensing_no_compact_invariant` on finitely
  supported sequences in $\ell^2(\mathbb{N}, \mathbb{R})$.
- `Papers.arxiv_1507_02950.SatisfiesConditionAlpha.satisfiesConditionStar`: implication from
  Condition $\alpha$ to Condition (*).

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Lemma 3.5 (`lines 344–347`):
  - Repaired: `exists_continuous_selection_of_t2_paracompact`.
  - Counterexample: `exists_t1_paracompact_lsc_no_continuous_selection`.
- Lemma 3.6 (`lines 349–352`):
  - Repaired: `exists_compact_convex_invariant_of_condensing`.
  - Counterexample: `exists_incomplete_normed_condensing_no_compact_invariant`.
- Lemma 3.7 (`lines 462–466`):
  `SatisfiesConditionAlpha.satisfiesConditionStar`.

## Formalization notes

- **Lemma 3.5 (`lines 344–347`)**: $T_1$ and paracompactness without $T_2$ (or normality) are
  insufficient for Michael's selection theorem; disproved on $\mathbb{N}$ with the cofinite
  topology.
- **Lemma 3.6 (`lines 349–352`)**: stated for arbitrary Hausdorff locally convex topological
  vector spaces without completeness (or metric structure for $\gamma$); disproved on the
  incomplete separable normed space of finitely supported sequences in $\ell^2(\mathbb{N},
  \mathbb{R})$. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Lemma 3.5: Michael continuous selection, repair, and counterexample -/

section Lemma35

/-- **Repaired Michael continuous selection theorem**: every lower hemicontinuous correspondence
with nonempty closed convex values from a Hausdorff paracompact topological space $X$ into a
Banach space $Y$ admits a continuous selection. -/
theorem exists_continuous_selection_of_t2_paracompact {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : X → Set Y} (h_lsc : LowerHemicontinuous T) (h_ne : HasNonemptyValues T)
    (h_conv : HasConvexValues T) (h_cl : HasClosedValues T) :
    ∃ f : X → Y, Continuous f ∧ ∀ x, f x ∈ T x :=
  h_lsc.exists_continuous_selection (hasNonemptyValues_iff.mp h_ne)
    (hasConvexValues_iff.mp h_conv) (hasClosedValues_iff.mp h_cl)

/-- **Counterexample without Hausdorff separation**: there exist a $T_1$ paracompact (in fact
compact) space $X$ (namely $\mathbb{N}$ with the cofinite topology) and a lower hemicontinuous
correspondence $T : X \to \mathcal{P}(\mathbb{R})$ with nonempty closed convex values that admits
no continuous selection. -/
theorem exists_t1_paracompact_lsc_no_continuous_selection :
    ∃ (X : Type) (inst : TopologicalSpace X),
      @T1Space X inst ∧ @ParacompactSpace X inst ∧
        ∃ T : X → Set ℝ, @LowerHemicontinuous X ℝ inst _ T ∧
          HasNonemptyValues T ∧ HasConvexValues T ∧ HasClosedValues T ∧
          ¬ ∃ f : X → ℝ, @Continuous X ℝ inst _ f ∧ ∀ x, f x ∈ T x := by
  let inst : TopologicalSpace ℕ :=
    { IsOpen := fun s ↦ s = ∅ ∨ sᶜ.Finite
      isOpen_univ := Or.inr (by simp)
      isOpen_inter := fun s t hs ht ↦ by
        rcases hs with rfl | hs
        · simp
        · rcases ht with rfl | ht
          · simp
          · refine Or.inr ?_
            rw [compl_inter]
            exact hs.union ht
      isOpen_sUnion := fun S hS ↦ by
        by_cases hemp : ⋃₀ S = ∅
        · exact Or.inl hemp
        · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨s, hsS, _⟩ := mem_sUnion.mp hx
          rcases hS s hsS with rfl | hs_fin
          · contradiction
          · exact Or.inr (hs_fin.subset (compl_subset_compl.mpr (subset_sUnion_of_mem hsS))) }
  have hT1 : @T1Space ℕ inst := @T1Space.mk ℕ inst fun x ↦ ⟨Or.inr (by simp)⟩
  have hcomp : @CompactSpace ℕ inst := @CompactSpace.mk ℕ inst <| by
    refine (@isCompact_iff_finite_subcover ℕ inst univ).mpr fun {ι} U hUo hcov ↦ ?_
    by_cases hall_empty : ∀ i, U i = ∅
    · have : (univ : Set ℕ) ⊆ ∅ := hcov.trans (iUnion_subset fun i ↦ (hall_empty i).subset)
      exact absurd (this (mem_univ 0)) (notMem_empty 0)
    · push Not at hall_empty
      obtain ⟨i₀, hi₀⟩ := hall_empty
      rcases hUo i₀ with hi₀_empty | hi₀_fin
      · exact absurd hi₀_empty hi₀.ne_empty
      · have hex : ∀ x ∈ (U i₀)ᶜ, ∃ i, x ∈ U i := fun x _ ↦
          mem_iUnion.mp (hcov (mem_univ x))
        choose j hj using hex
        classical
        let t : Finset ι := insert i₀
          (hi₀_fin.toFinset.attach.image fun x ↦ j x.1 (hi₀_fin.mem_toFinset.mp x.2))
        refine ⟨t, fun n _ ↦ ?_⟩
        by_cases hn : n ∈ U i₀
        · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hn⟩
        · have hmem_c : n ∈ (U i₀)ᶜ := hn
          refine mem_iUnion₂.mpr ⟨j n hmem_c, Finset.mem_insert_of_mem ?_, hj n hmem_c⟩
          exact Finset.mem_image.mpr ⟨⟨n, hi₀_fin.mem_toFinset.mpr hmem_c⟩,
            Finset.mem_attach _ _, rfl⟩
  have hpara : @ParacompactSpace ℕ inst := @paracompact_of_compact ℕ inst hcomp
  let T : ℕ → Set ℝ := fun n ↦
    if n = 0 then {0} else if n = 1 then {1} else Set.Icc 0 1
  have hlsc : @LowerHemicontinuous ℕ ℝ inst _ T := by
    rw [@lowerHemicontinuous_iff_isOpen_inter_nonempty ℕ ℝ inst _]
    intro V _
    by_cases hemp : {x : ℕ | (T x ∩ V).Nonempty} = ∅
    · exact Or.inl hemp
    · refine Or.inr ?_
      by_cases hV_icc : (Set.Icc (0 : ℝ) 1 ∩ V).Nonempty
      · refine (Set.finite_lt_nat 2).subset fun n hn ↦ ?_
        simp only [mem_compl_iff, mem_ofPred_eq] at hn
        by_contra hnot
        have hge : 2 ≤ n := not_lt.mp hnot
        have hn0 : n ≠ 0 := by omega
        have hn1 : n ≠ 1 := by omega
        exact hn (by simpa only [T, hn0, ↓reduceIte, hn1] using hV_icc)
      · have hsub01 : {x : ℕ | (T x ∩ V).Nonempty} ⊆ ({0, 1} : Set ℕ) := fun n hn ↦ by
          by_contra hn01
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn01
          simp only [mem_ofPred_eq, T, hn01.1, ↓reduceIte, hn01.2] at hn
          exact hV_icc hn
        exfalso
        have h0in : ¬ (0 : ℝ) ∈ V := fun h0V ↦
          hV_icc ⟨0, ⟨le_rfl, zero_le_one⟩, h0V⟩
        have h1in : ¬ (1 : ℝ) ∈ V := fun h1V ↦
          hV_icc ⟨1, ⟨zero_le_one, le_rfl⟩, h1V⟩
        obtain ⟨n, hn⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        rcases hsub01 hn with rfl | rfl
        · exact h0in (by simpa [T] using hn)
        · exact h1in (by simpa [T] using hn)
  have hne : HasNonemptyValues T := hasNonemptyValues_iff.mpr fun n ↦ by
    rcases n with _ | _ | n <;> simp [T]
  have hconv : HasConvexValues T := hasConvexValues_iff.mpr fun n ↦ by
    rcases n with _ | _ | n
    · exact convex_singleton 0
    · exact convex_singleton 1
    · exact convex_Icc 0 1
  have hcl : HasClosedValues T := hasClosedValues_iff.mpr fun n ↦ by
    rcases n with _ | _ | n <;> simp [T, isClosed_Icc]
  refine ⟨ℕ, inst, hT1, hpara, T, hlsc, hne, hconv, hcl, ?_⟩
  rintro ⟨f, hf_cont, hf_mem⟩
  have hf0 : f 0 = 0 := by simpa [T] using hf_mem 0
  have hf1 : f 1 = 1 := by simpa [T] using hf_mem 1
  let U₀ : Set ℕ := f ⁻¹' Metric.ball (0 : ℝ) (1 / 2)
  let U₁ : Set ℕ := f ⁻¹' Metric.ball (1 : ℝ) (1 / 2)
  have hU₀_open : @IsOpen ℕ inst U₀ :=
    @Continuous.isOpen_preimage ℕ ℝ inst _ f hf_cont _ Metric.isOpen_ball
  have hU₁_open : @IsOpen ℕ inst U₁ :=
    @Continuous.isOpen_preimage ℕ ℝ inst _ f hf_cont _ Metric.isOpen_ball
  have h0_mem : 0 ∈ U₀ := by simp [U₀, hf0]
  have h1_mem : 1 ∈ U₁ := by simp [U₁, hf1]
  rcases hU₀_open with h0_eq | h0_fin
  · rw [h0_eq] at h0_mem; exact h0_mem
  rcases hU₁_open with h1_eq | h1_fin
  · rw [h1_eq] at h1_mem; exact h1_mem
  have hinter_ne : (U₀ ∩ U₁).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hcompl : (univ : Set ℕ) = U₀ᶜ ∪ U₁ᶜ := by
      rw [← compl_inter, h_empty, compl_empty]
    have huniv_fin : (univ : Set ℕ).Finite := hcompl ▸ h0_fin.union h1_fin
    exact Set.infinite_univ huniv_fin
  obtain ⟨k, hk0, hk1⟩ := hinter_ne
  have hd0 : |f k - 0| < 1 / 2 := Metric.mem_ball.mp hk0
  have hd1 : |f k - 1| < 1 / 2 := Metric.mem_ball.mp hk1
  rcases abs_lt.mp hd0 with ⟨_, _⟩
  rcases abs_lt.mp hd1 with ⟨_, _⟩
  linarith

end Lemma35

/-! ### Lemma 3.6: Compact convex invariant subsets for condensing maps -/

section Lemma36

private abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2Basis (n : ℕ) : L2Seq :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1

private lemma norm_l2Basis (n : ℕ) : ‖l2Basis n‖ = 1 :=
  (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) n (1 : ℝ)).trans norm_one

private lemma dist_l2Basis_of_ne {m n : ℕ} (hmn : m ≠ n) :
    dist (l2Basis m) (l2Basis n) = Real.sqrt 2 := by
  rw [dist_eq_norm]
  have hsq : ‖l2Basis m - l2Basis n‖ ^ 2 = (2 : ℝ) := by
    rw [@norm_sub_sq ℝ, norm_l2Basis m, norm_l2Basis n]
    have hterm : ∀ k : ℕ, inner ℝ ((l2Basis m) k) ((l2Basis n) k) = 0 := fun k ↦ by
      by_cases hkm : k = m
      · subst hkm; dsimp only [l2Basis]; rw [lp.single_apply_ne 2 n 1 hmn, inner_zero_right]
      · dsimp only [l2Basis]; rw [lp.single_apply_ne 2 m 1 hkm, inner_zero_left]
    have horth : @inner ℝ L2Seq _ (l2Basis m) (l2Basis n) = 0 := by
      rw [lp.inner_eq_tsum]
      exact (tsum_congr hterm).trans tsum_zero
    rw [horth]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg (l2Basis m - l2Basis n)), hsq]

private lemma not_totallyBounded_of_one_le_dist {X : Type*} [MetricSpace X] {f : ℕ → X}
    (hf : ∀ m n, m ≠ n → 1 ≤ dist (f m) (f n)) : ¬ TotallyBounded (range f) := by
  rw [Metric.totallyBounded_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun t ht hcov ↦ ?_⟩
  have hmem : ∀ n, f n ∈ ⋃ c ∈ t, Metric.ball c (1 / 2) := fun n ↦ hcov (mem_range_self n)
  let g : ℕ → t := fun n ↦ ⟨(mem_iUnion₂.mp (hmem n)).choose,
    (mem_iUnion₂.mp (hmem n)).choose_spec.1⟩
  have hg_ball : ∀ n, dist (f n) (g n : X) < 1 / 2 := fun n ↦
    Metric.mem_ball.mp (mem_iUnion₂.mp (hmem n)).choose_spec.2
  have : Finite t := ht
  obtain ⟨m, n, hne_mn, hgm⟩ := Finite.exists_ne_map_eq_of_infinite g
  have htri : dist (f m) (f n) < 1 := by
    calc dist (f m) (f n)
      _ ≤ dist (f m) (g m : X) + dist (g m : X) (f n) := dist_triangle _ _ _
      _ = dist (f m) (g m : X) + dist (g n : X) (f n) := by rw [hgm]
      _ < 1 / 2 + 1 / 2 := by
          rw [dist_comm (g n : X)]
          exact add_lt_add (hg_ball m) (hg_ball n)
      _ = 1 := by norm_num
  exact absurd htri (not_lt.mpr (hf m n hne_mn))

/-- **Repaired compact convex invariant hull theorem**: if $X$ is a nonempty closed convex subset
of a real Banach space $E$ and $T : X \to \mathcal{P}(X)$ is a condensing correspondence, then
there exists a nonempty compact convex subset $K \subseteq X$ such that $T(x) \subseteq K$ for
every $x \in K$. -/
theorem exists_compact_convex_invariant_of_condensing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) {T : X → Set E} (hT_self : ∀ x : X, T x ⊆ X)
    (hT_cond : IsCondensingCorrespondence T) :
    ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ X ∧
      ∀ x : X, (x : E) ∈ K → T x ⊆ K := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let ℱ : Set (Set E) := {A : Set E |
    A ⊆ X ∧ IsClosed A ∧ Convex ℝ A ∧ x₀ ∈ A ∧ ∀ x : X, (x : E) ∈ A → T x ⊆ A}
  have hX_mem : X ∈ ℱ := ⟨Subset.rfl, hX_cl, hX_conv, hx₀, fun x _ ↦ hT_self x⟩
  let K : Set E := ⋂₀ ℱ
  have hK_ne : K.Nonempty := ⟨x₀, mem_sInter.mpr fun A hA ↦ hA.2.2.2.1⟩
  have hK_sub : K ⊆ X := sInter_subset_of_mem hX_mem
  have hK_cl : IsClosed K := isClosed_sInter fun _ hA ↦ hA.2.1
  have hK_conv : Convex ℝ K := convex_sInter fun _ hA ↦ hA.2.2.1
  have hK_inv : ∀ x : X, (x : E) ∈ K → T x ⊆ K := fun x hx y hy ↦
    mem_sInter.mpr fun A hA ↦ hA.2.2.2.2 x (mem_sInter.mp hx A hA) hy
  let Ksub : Set X := ((↑) : X → E) ⁻¹' K
  have hK_img : ((↑) : X → E) '' Ksub = K := by
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right, Ksub]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hK_sub hy, hy⟩⟩
  let S : Set E := closure (convexHull ℝ (insert x₀ (SetValuedMap.image T Ksub)))
  have hS_sub_K : S ⊆ K := by
    refine closure_minimal (convexHull_min ?_ hK_conv) hK_cl
    refine insert_subset (mem_sInter.mpr fun A hA ↦ hA.2.2.2.1) ?_
    rintro y hy
    obtain ⟨x, hxK, hyT⟩ := SetValuedMap.mem_image_iff.mp hy
    exact hK_inv x hxK hyT
  have hS_mem : S ∈ ℱ := by
    refine ⟨hS_sub_K.trans hK_sub, isClosed_closure, (convex_convexHull ℝ _).closure, ?_,
      fun x hx y hy ↦ ?_⟩
    · exact subset_closure (subset_convexHull ℝ _ (mem_insert x₀ _))
    · exact subset_closure (subset_convexHull ℝ _ (mem_insert_of_mem x₀
        (SetValuedMap.mem_image_iff.mpr ⟨x, hS_sub_K hx, hy⟩)))
  have hK_eq_S : K = S := Subset.antisymm (sInter_subset_of_mem hS_mem) hS_sub_K
  have hγ_eq : Metric.eKuratowskiMeasure K =
      Metric.eKuratowskiMeasure (SetValuedMap.image T Ksub) := by
    calc Metric.eKuratowskiMeasure K
      _ = Metric.eKuratowskiMeasure S := congrArg Metric.eKuratowskiMeasure hK_eq_S
      _ = Metric.eKuratowskiMeasure
            (convexHull ℝ (insert x₀ (SetValuedMap.image T Ksub))) :=
          Metric.eKuratowskiMeasure_closure _
      _ = Metric.eKuratowskiMeasure (insert x₀ (SetValuedMap.image T Ksub)) :=
          Metric.eKuratowskiMeasure_convexHull _
      _ = max (Metric.eKuratowskiMeasure ({x₀} : Set E))
            (Metric.eKuratowskiMeasure (SetValuedMap.image T Ksub)) := by
          rw [insert_eq, Metric.eKuratowskiMeasure_union]
      _ = Metric.eKuratowskiMeasure (SetValuedMap.image T Ksub) := by
          simp
  have hγ_zero : Metric.eKuratowskiMeasure K = 0 := by
    by_contra hne_zero
    have hpos : 0 < Metric.eKuratowskiMeasure (((↑) : X → E) '' Ksub) := by
      rw [hK_img]
      exact pos_iff_ne_zero.mpr hne_zero
    have hlt := (isCondensingCorrespondence_iff.mp hT_cond) Ksub hpos
    rw [hK_img, hγ_eq] at hlt
    exact lt_irrefl _ hlt
  have hK_comp : IsCompact K :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨Metric.eKuratowskiMeasure_eq_zero_iff.mp hγ_zero, hK_cl.isComplete⟩
  exact ⟨K, hK_ne, hK_comp, hK_conv, hK_sub, hK_inv⟩

/-- **Counterexample without completeness**: there exist an incomplete separable real normed
space $E$ (finitely supported sequences in $\ell^2(\mathbb{N}, \mathbb{R})$), a nonempty closed
bounded convex subset $X \subseteq E$, and a continuous $\frac{1}{2}$-Lipschitz (hence
non-vacuously condensing) self-map $T : X \to \mathcal{P}(X)$ with singleton values that admits no
nonempty compact $T$-invariant subset $K \subseteq X$. -/
theorem exists_incomplete_normed_condensing_no_compact_invariant :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : LocallyConvexSpace ℝ E) (X : Set E) (T : X → Set E),
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ (∀ x : X, T x ⊆ X) ∧
        HasNonemptyValues T ∧ HasClosedValues T ∧ HasConvexValues T ∧
        IsCondensingCorrespondence T ∧
        (∃ C : Set X, 0 < Metric.eKuratowskiMeasure (((↑) : X → E) '' C)) ∧
        ¬ ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧ K ⊆ X ∧ ∀ x : X, (x : E) ∈ K → T x ⊆ K := by
  let E : Submodule ℝ L2Seq := Submodule.span ℝ (range l2Basis)
  have he_mem : ∀ n, l2Basis n ∈ E := fun n ↦ Submodule.subset_span (mem_range_self n)
  have h_finsupp : ∀ v ∈ E, ∃ N : ℕ, ∀ k ≥ N, v k = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ ∃ N : ℕ, ∀ k ≥ N, w k = 0)
      (fun w hw ↦ ?_) ⟨0, fun k _ ↦ rfl⟩ ?_ ?_ hv
    · obtain ⟨n, rfl⟩ := hw
      exact ⟨n + 1, fun k hk ↦ lp.single_apply_ne 2 n 1 (by omega)⟩
    · rintro u v _ _ ⟨Nu, hu⟩ ⟨Nv, hv⟩
      refine ⟨max Nu Nv, fun k hk ↦ ?_⟩
      change u k + v k = 0
      rw [hu k ((le_max_left Nu Nv).trans hk), hv k ((le_max_right Nu Nv).trans hk), add_zero]
    · rintro c u _ ⟨Nu, hu⟩
      refine ⟨Nu, fun k hk ↦ ?_⟩
      change c * u k = 0
      rw [hu k hk, mul_zero]
  let X : Set E := Metric.closedBall (0 : E) 1
  have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hX_cl : IsClosed X := Metric.isClosed_closedBall
  have hX_conv : Convex ℝ X := convex_closedBall (0 : E) 1
  let shiftFn : E → (ℕ → ℝ) := fun x n ↦ if n = 0 then (1 / 2 : ℝ) else (1 / 2 : ℝ) * x.1 (n - 1)
  have hshift_finite : ∀ x : E, ∃ N : ℕ, ∀ k ≥ N, shiftFn x k = 0 := fun x ↦ by
    obtain ⟨N, hN⟩ := h_finsupp x.1 x.2
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp only [shiftFn, hk0, ↓reduceIte]
    rw [hN (k - 1) (by omega), mul_zero]
  have hshift_memL2 : ∀ x : E, Memℓp (shiftFn x) 2 := fun x ↦ by
    obtain ⟨N, hN⟩ := hshift_finite x
    exact memℓp_gen' (C := ∑ k ∈ Finset.range N, ‖shiftFn x k‖ ^ (2 : ℝ)) fun s ↦ by
      have hsub : s = (s ∩ Finset.range N) ∪ (s \ Finset.range N) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have h0 : ∀ k ∈ s \ Finset.range N, ‖shiftFn x k‖ ^ (2 : ℝ) = 0 := fun k hk ↦ by
        have hge : N ≤ k := by simpa using (Finset.mem_sdiff.mp hk).2
        simp [hN k hge]
      calc ∑ k ∈ s, ‖shiftFn x k‖ ^ (2 : ℝ)
        _ = ∑ k ∈ s ∩ Finset.range N, ‖shiftFn x k‖ ^ (2 : ℝ) +
              ∑ k ∈ s \ Finset.range N, ‖shiftFn x k‖ ^ (2 : ℝ) := by
            conv_lhs => rw [hsub]
            rw [Finset.sum_union (Finset.disjoint_sdiff_inter s (Finset.range N)).symm]
        _ = ∑ k ∈ s ∩ Finset.range N, ‖shiftFn x k‖ ^ (2 : ℝ) := by
            rw [Finset.sum_eq_zero h0, add_zero]
        _ ≤ ∑ k ∈ Finset.range N, ‖shiftFn x k‖ ^ (2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ ↦ by positivity)
  let shiftL2 : E → L2Seq := fun x ↦ ⟨shiftFn x, hshift_memL2 x⟩
  have hshift_memE : ∀ x : E, shiftL2 x ∈ E := fun x ↦ by
    obtain ⟨N, hN⟩ := hshift_finite x
    have heq : shiftL2 x = ∑ k ∈ Finset.range N, shiftFn x k • l2Basis k := by
      ext m
      have hsum : (∑ k ∈ Finset.range N, shiftFn x k • l2Basis k : L2Seq) m =
          ∑ k ∈ Finset.range N, shiftFn x k * (l2Basis k) m := by
        rw [lp.coeFn_sum]
        simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      change shiftFn x m = (∑ k ∈ Finset.range N, shiftFn x k • l2Basis k : L2Seq) m
      rw [hsum]
      by_cases hm : m < N
      · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by
          simp only [l2Basis, lp.single_apply_ne 2 k 1 hkm.symm, mul_zero])
          (fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm')]
        simp only [l2Basis, lp.single_apply_self, mul_one]
      · rw [hN m (not_lt.mp hm), Finset.sum_eq_zero fun k hk ↦ by
          have hkm : k ≠ m := by have := Finset.mem_range.mp hk; omega
          simp only [l2Basis, lp.single_apply_ne 2 k 1 hkm.symm, mul_zero]]
    rw [heq]
    exact E.sum_mem fun k _ ↦ E.smul_mem _ (he_mem k)
  let f : E → E := fun x ↦ ⟨shiftL2 x, hshift_memE x⟩
  have hnorm_sq : ∀ u : L2Seq, ‖u‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖u n‖ ^ (2 : ℝ) := fun u ↦ by
    simpa only [ENNReal.toReal_ofNat] using
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u
  have hsum_sq : ∀ u : L2Seq, Summable fun n : ℕ ↦ ‖u n‖ ^ (2 : ℝ) := fun u ↦ by
    simpa only [ENNReal.toReal_ofNat] using
      (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hf_lip : LipschitzWith (1 / 2 : ℝ≥0) f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist (shiftL2 a) (shiftL2 b) ≤ (1 / 2 : ℝ) * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsq_le : ‖shiftL2 a - shiftL2 b‖ ^ (2 : ℝ) ≤
        ((1 / 2 : ℝ) * ‖a.1 - b.1‖) ^ (2 : ℝ) := by
      rw [hnorm_sq (shiftL2 a - shiftL2 b)]
      have heq_tsum : (∑' n : ℕ, ‖(shiftL2 a - shiftL2 b) n‖ ^ (2 : ℝ)) =
          ∑' n : ℕ, (1 / 4 : ℝ) * ‖(a.1 - b.1) n‖ ^ (2 : ℝ) := by
        rw [(hsum_sq (shiftL2 a - shiftL2 b)).tsum_eq_zero_add]
        have h0 : ‖(shiftL2 a - shiftL2 b) 0‖ ^ (2 : ℝ) = 0 := by
          change |(shiftFn a 0 - shiftFn b 0)| ^ (2 : ℝ) = 0
          simp [shiftFn]
        rw [h0, zero_add]
        refine tsum_congr fun n ↦ ?_
        change |shiftFn a (n + 1) - shiftFn b (n + 1)| ^ (2 : ℝ) =
          (1 / 4 : ℝ) * |(a.1 - b.1) n| ^ (2 : ℝ)
        simp only [shiftFn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.mul_rpow
          (by norm_num) (abs_nonneg _)]
        norm_num
      rw [heq_tsum, tsum_mul_left, ← hnorm_sq (a.1 - b.1),
        Real.mul_rpow (by norm_num) (norm_nonneg _)]
      norm_num
    simp only [Real.rpow_two] at hsq_le
    nlinarith [norm_nonneg (shiftL2 a - shiftL2 b), norm_nonneg (a.1 - b.1)]
  have hf_X : ∀ x : X, f x ∈ X := fun x ↦ by
    have hx1 : ‖x.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    rw [mem_closedBall_zero_iff]
    change ‖shiftL2 x‖ ≤ 1
    have hsq : ‖shiftL2 x‖ ^ (2 : ℝ) ≤ 1 := by
      rw [hnorm_sq (shiftL2 x), (hsum_sq (shiftL2 x)).tsum_eq_zero_add]
      have h0 : ‖(shiftL2 x) 0‖ ^ (2 : ℝ) = 1 / 4 := by
        change |shiftFn x 0| ^ (2 : ℝ) = 1 / 4
        simp [shiftFn]; norm_num
      have htail : (∑' n : ℕ, ‖(shiftL2 x) (n + 1)‖ ^ (2 : ℝ)) =
          (1 / 4 : ℝ) * ∑' n : ℕ, ‖x.1.1 n‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        change |shiftFn x (n + 1)| ^ (2 : ℝ) = (1 / 4 : ℝ) * |x.1.1 n| ^ (2 : ℝ)
        simp only [shiftFn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
        norm_num
      rw [h0, htail, ← hnorm_sq x.1.1]
      have : ‖x.1.1‖ ^ (2 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow (norm_nonneg _) hx1 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    rw [Real.rpow_two] at hsq
    nlinarith [norm_nonneg (shiftL2 x)]
  let T : X → Set E := fun x ↦ {f x}
  refine ⟨E, inferInstance, inferInstance, inferInstance, X, T, hX_ne, hX_cl, hX_conv,
    fun x ↦ singleton_subset_iff.mpr (hf_X x),
    hasNonemptyValues_iff.mpr fun x ↦ singleton_nonempty _,
    hasClosedValues_iff.mpr fun x ↦ isClosed_singleton,
    hasConvexValues_iff.mpr fun x ↦ convex_singleton _, ?_, ?_, ?_⟩
  · rw [isCondensingCorrespondence_iff]
    intro C hC_pos
    have hC_bdd : Bornology.IsBounded (((↑) : X → E) '' C) :=
      Metric.isBounded_closedBall.subset (Subtype.coe_image_subset X C)
    have hlt_top : Metric.eKuratowskiMeasure (((↑) : X → E) '' C) < ⊤ :=
      Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hC_bdd
    have himg : SetValuedMap.image T C = f '' (((↑) : X → E) '' C) := by
      ext z
      simp only [SetValuedMap.mem_image_iff, T, mem_singleton_iff, mem_image]
      constructor
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨(x : E), ⟨x, hxC, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
        exact ⟨x, hxC, rfl⟩
    rw [himg]
    refine (hf_lip.eKuratowskiMeasure_image_le _).trans_lt ?_
    simpa using ENNReal.mul_lt_mul_left hC_pos.ne' hlt_top.ne
      (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1)
  · let seq : ℕ → X := fun n ↦ ⟨⟨l2Basis n, he_mem n⟩, by
      rw [mem_closedBall_zero_iff]
      change ‖l2Basis n‖ ≤ 1
      rw [norm_l2Basis n]⟩
    refine ⟨range seq, pos_iff_ne_zero.mpr (mt Metric.eKuratowskiMeasure_eq_zero_iff.mp ?_)⟩
    rw [← Set.range_comp]
    refine not_totallyBounded_of_one_le_dist fun m n hmn ↦ ?_
    change 1 ≤ dist (l2Basis m) (l2Basis n)
    rw [dist_l2Basis_of_ne hmn, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rintro ⟨K, ⟨y₀, hy₀K⟩, hK_comp, hK_sub, hK_inv⟩
    let iter : ℕ → X := Nat.rec ⟨y₀, hK_sub hy₀K⟩ fun _ x ↦ ⟨f x.1, hf_X x⟩
    have hiter_K : ∀ m : ℕ, (iter m).1 ∈ K := fun m ↦ by
      induction m with
      | zero => exact hy₀K
      | succ m ih => exact hK_inv (iter m) ih (mem_singleton (f (iter m).1))
    have hiter_coord : ∀ k m : ℕ, k < m → (iter m).1.1 k = (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro m hm
        rcases m with _ | m'
        · omega
        · simp [iter, f, shiftL2, shiftFn]
      | succ k ih =>
        intro m hm
        rcases m with _ | m'
        · omega
        · have hkm : k < m' := by omega
          change shiftFn (iter m').1 (k + 1) = (1 / 2 : ℝ) ^ (k + 1 + 1)
          simp only [shiftFn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [ih m' hkm]
          ring
    obtain ⟨y, hyK, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq fun m ↦ hiter_K m
    obtain ⟨N, hN⟩ := h_finsupp y.1 y.2
    have hcoord_cont : Continuous fun z : E ↦ z.1.1 N := by
      refine continuous_iff_continuousAt.mpr fun z ↦ ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {w} hw ↦ ?_⟩
      change |(w.1 - z.1) N| < ε
      have hle : ‖(w.1 - z.1) N‖ ≤ ‖w.1 - z.1‖ := lp.norm_apply_le_norm (by norm_num) (w.1 - z.1) N
      exact hle.trans_lt (by simpa [dist_eq_norm] using hw)
    have hlim_N : Tendsto (fun j ↦ (iter (φ j)).1.1 N) atTop (𝓝 (y.1 N)) :=
      (hcoord_cont.tendsto y).comp hφ_lim
    have hevent : ∀ᶠ j in atTop, (iter (φ j)).1.1 N = (1 / 2 : ℝ) ^ (N + 1) := by
      filter_upwards [Filter.eventually_gt_atTop N] with j hj
      exact hiter_coord N (φ j) (hj.trans_le (hφ_mono.id_le j))
    have hlim_pow : Tendsto (fun j ↦ (iter (φ j)).1.1 N) atTop (𝓝 ((1 / 2 : ℝ) ^ (N + 1))) :=
      tendsto_const_nhds.congr' (hevent.mono fun _ h ↦ h.symm)
    have heq : y.1 N = (1 / 2 : ℝ) ^ (N + 1) := tendsto_nhds_unique hlim_N hlim_pow
    rw [hN N le_rfl] at heq
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := by positivity
    linarith

end Lemma36

/-! ### Lemma 3.7: Condition $\alpha$ implies Condition $(*)$ -/

section Lemma37

/-- If a correspondence $T : E \to \mathcal{P}(X)$ on a subset $E \subseteq X$ of a pseudometric
space satisfies Condition $\alpha$, then $T$ satisfies Condition $(*)$ relative to every dense
subset $Z \subseteq E$. -/
theorem SatisfiesConditionAlpha.satisfiesConditionStar {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {Z : Set E} (hZ : Dense Z) {T : E → Set X}
    (hT : SatisfiesConditionAlpha T) :
    SatisfiesConditionStar Z T := by
  rw [satisfiesConditionStar_iff]
  intro C _ ⟨x₀, hx₀C, hx₀_fix⟩
  have hfx₀ : (x₀ : X) ∈ T x₀ := mem_fixedPointSet_iff.mp hx₀_fix
  have : Nonempty E := ⟨x₀⟩
  have hex : ∀ k : ℕ, ∃ w : E, w ∈ Z ∧
      (0 < k → Metric.infDist w C < 1 / (k : ℝ) ∧ distToImage T w < 1 / (k : ℝ)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨w, hwZ⟩ := hZ.nonempty
      exact ⟨w, hwZ, fun h ↦ absurd h (lt_irrefl 0)⟩
    · have hδ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
      obtain ⟨U, hU_open, hx₀U, hU⟩ :=
        (satisfiesConditionAlpha_iff.mp hT) x₀ hfx₀ (1 / (2 * (k : ℝ))) hδ
      obtain ⟨w, hw_mem, hwZ⟩ :=
        hZ.inter_open_nonempty (Metric.ball x₀ (1 / (2 * (k : ℝ))) ∩ U)
          (Metric.isOpen_ball.inter hU_open) ⟨x₀, Metric.mem_ball_self hδ, hx₀U⟩
      refine ⟨w, hwZ, fun _ ↦ ⟨?_, ?_⟩⟩
      · have hwx₀ : dist w x₀ < 1 / (2 * (k : ℝ)) := Metric.mem_ball.mp hw_mem.1
        have hC_le : Metric.infDist w C ≤ dist w x₀ := Metric.infDist_le_dist_of_mem hx₀C
        have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hhalf : 1 / (2 * (k : ℝ)) < 1 / (k : ℝ) :=
          one_div_lt_one_div_of_lt hk' (by linarith)
        exact hC_le.trans_lt (hwx₀.trans hhalf)
      · obtain ⟨y, hyT, hyx₀⟩ := Metric.mem_thickening_iff.mp (hU w hw_mem.2)
        have hwx₀ : dist (w : X) (x₀ : X) < 1 / (2 * (k : ℝ)) := Metric.mem_ball.mp hw_mem.1
        have hwy : dist (w : X) y < 1 / (k : ℝ) := by
          calc dist (w : X) y
            _ ≤ dist (w : X) (x₀ : X) + dist (x₀ : X) y := dist_triangle _ _ _
            _ < 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) := add_lt_add hwx₀ hyx₀
            _ = 1 / (k : ℝ) := by ring
        exact (distToImage_le_dist_of_mem hyT).trans_lt hwy
  choose w hwZ hw_bound using hex
  exact ⟨w, hwZ, hw_bound⟩

end Lemma37

end Papers.arxiv_1507_02950
